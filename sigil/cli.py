"""Command-line wallet for a real Sigil network.

    python -m sigil.cli --wallet DIR --directory directory.json <command> ...

Commands (all print JSON on stdout):

    init --home CID [--name N] [--deep-threshold X]   create a wallet
    address [--home CID]                 a fresh receiving address (give it to a payer)
    bond-address --witness PK --auditor PK ... -k K --unbond-days D
                                         an address locked as a witness bond (pay it, then receive)
    unbond --bond TID:I                  the operator takes its bond back (only after the unbond time)
    issue NAME SUPPLY [--home CID] [--mint-cap N]
                                         create an asset and optional predeclared mint right
    mint ASSET AMOUNT                    spend part of the issuer's mint right
    balance [ASSET]                      saved balances (of one asset, or all; offline)
    assets                               saved assets held, with names (offline)
    pending [--handoffs]                 list pending IDs or completed CLI payments awaiting handoff
    releases                             releases not finished yet, and coins a replay has left stuck
    complete-released TID --out FILE     sign a released payment again and PAY it (the way out of a stuck coin)
    pay ADDRESS_FILE ASSET AMOUNT --out PAYMENT_FILE
                                         seal a payment; writes the file the payee needs
    recover-payment TID --out NEW_FILE    retry a saved pay or write its completed handoff
    receive PAYMENT_FILE [--deep]        verify a payment file and take custody (a file
                                         holding a swap we authorised, completed by the
                                         other party, also completes it here)
    export-dossier                       the whole dossier
    encrypt-keys                         encrypt a plaintext keys.json with a passphrase
    change-passphrase                    re-encrypt keys.json under a new passphrase
    backup --out FILE [--allow-plaintext-keys]
                                         archive the wallet directory (keys as stored)
    restore FILE                         unpack a backup into a NEW wallet directory (--wallet)

Wallet keys are encrypted by ``init`` whenever a passphrase is available (--passphrase-file,
$SIGIL_WALLET_PASSPHRASE, or a terminal prompt); --no-encrypt opts out. Read-only commands
(balance, assets, pending, export-dossier) never need the passphrase. State-changing
commands hold an exclusive flock on the wallet directory (--lock-timeout to wait).

Payments are holder-to-holder file hand-offs: no server stores them. A
payment file is ``{"dossier": <ancestry dossier>, "refs": [ref, ...]}``.

Receiving is idempotent: receiving a payment whose parcels are already held
is a no-op (reported as ``"already": true``). A parcel that has since been
spent is rejected, because its sigil is bound at the witnesses.

The wallet directory holds money (see sigil/wallet_store.py): back it up.
"""

import argparse
import getpass
import hashlib
import io
import json
import os
import sys
import shutil
import tarfile
import tempfile
import time

from . import configfiles, locks, model, wallet_store
from .durability import fsync_parent
from .network import Network
from .protections import home_report
from .validate import Dossier, InvalidDossier
from .wallet import SealFailed, Wallet


class CliError(Exception):
    pass


def _network(path: str | None):
    if path is None:
        raise CliError("--directory is required unless this ID is a completed CLI handoff with saved wallet trust")
    from .server import RemoteNetwork
    with open(path) as f:
        d = json.load(f)
    # Both directory formats, plus the optional "ca" and "admin" entries (docs/WIRE.md "Files").
    return RemoteNetwork.from_directory(d, base=os.path.dirname(os.path.abspath(path)))


def _read_secret_file(path: str) -> str:
    try:
        with open(path, encoding="utf-8") as f:
            return f.read().removesuffix("\n").removesuffix("\r")
    except UnicodeDecodeError:  # its message names the offending byte and where it is: part of the secret
        raise CliError(f"{path} is not valid UTF-8") from None


def _can_prompt() -> bool:
    return sys.stdin is not None and sys.stdin.isatty() and not os.environ.get("SIGIL_WALLET_NO_PROMPT")


def _passphrase(args, *, new: bool = False, confirm: bool = False) -> str | None:
    """Passphrase from --passphrase-file, then $SIGIL_WALLET_PASSPHRASE, then a terminal prompt.

    ``new=True`` reads the new passphrase of change-passphrase (--new-passphrase-file,
    $SIGIL_WALLET_NEW_PASSPHRASE). Never taken from an argument value. None if no source."""
    f = getattr(args, "new_passphrase_file" if new else "passphrase_file", None)
    env = os.environ.get("SIGIL_WALLET_NEW_PASSPHRASE" if new else "SIGIL_WALLET_PASSPHRASE")
    if f is not None:
        pw = _read_secret_file(f)
    elif env is not None:
        pw = env
    elif _can_prompt():
        pw = getpass.getpass("New wallet passphrase: " if new else "Wallet passphrase: ")
        if confirm and getpass.getpass("Repeat passphrase: ") != pw:
            raise CliError("passphrases do not match")
    else:
        return None
    if not pw:
        raise CliError("the passphrase must not be empty")
    return pw


def _need_passphrase(args, **kw) -> str:
    pw = _passphrase(args, **kw)
    if pw is None:
        raise wallet_store.PassphraseError("a passphrase is required "
                                           "(--passphrase-file, SIGIL_WALLET_PASSPHRASE, or a terminal prompt)")
    return pw


_LOADED: list = []   # wallets loaded by the running command: ``main`` reports their stamp-pool alerts


def _load(args, *, recovery_tid: str | None = None, local: bool = False, keys: bool = True) -> Wallet:
    """Load the wallet. ``keys=False`` (read-only commands) never asks for the passphrase."""
    if not wallet_store.exists(args.wallet):
        raise CliError(f"no wallet at {args.wallet} (run init)")
    pw = _passphrase(args) if keys and wallet_store.keys_encrypted(args.wallet) else None
    if local:
        w = wallet_store.load(args.wallet, Network(), pw, keys=keys)
        _LOADED.append(w)
        return w
    if recovery_tid is None:
        w = wallet_store.load(args.wallet, _network(args.directory), pw, keys=keys)
    else:
        w = wallet_store.load_for_recovery(args.wallet, recovery_tid, lambda: _network(args.directory), pw)
    _LOADED.append(w)
    if not keys:
        return w
    # Every authorisation is saved before any witness sees it (also on retries).
    w.on_pledge = lambda w: wallet_store.save(w, args.wallet)
    return w


def _asset_name(w: Wallet, asset: str) -> str | None:
    base = asset.removeprefix(model.MINT_PREFIX)
    tx = w.dossier.transitions.get(base)
    g = tx and tx["body"].get("genesis")
    return g["name"] if g else None


def _balances(w: Wallet) -> dict:
    return {a: w.balance(a) for a in sorted({h["parcel"]["asset"] for h in w.holdings.values()})}


def cmd_init(args):
    if os.path.islink(args.wallet) or (os.path.lexists(args.wallet) and not os.path.isdir(args.wallet)):
        raise CliError(f"wallet path is not a directory: {args.wallet}")
    net = _network(args.directory)
    if args.home not in net.registry:
        raise CliError("home constellation not in the directory (or its charter could not be verified)")
    os.makedirs(args.wallet, mode=0o700, exist_ok=True)
    # Claim initialization before inspecting the directory. A second init must
    # not race us into replacing keys.json or dossier.json. A crash leaves the
    # lock and any partial files for the operator to inspect and recover.
    lock = os.path.join(args.wallet, ".init.lock")
    try:
        fd = os.open(lock, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
    except FileExistsError as e:
        raise CliError(f"wallet initialization already started at {args.wallet}") from e
    try:
        os.close(fd)
        with os.scandir(args.wallet) as entries:
            if any(entry.name != ".init.lock" for entry in entries):
                raise CliError(f"wallet directory is not empty: {args.wallet}")
        w = Wallet(args.name, net, args.home, deep_threshold=args.deep_threshold)
        pw = None if args.no_encrypt else _passphrase(args, confirm=True)
        out = {"wallet": args.wallet, "name": w.name, "home": w.home}
        if pw is not None:
            w._keystore = wallet_store.KeyStore.new(pw)
            out["encrypted"] = True
        else:
            if not args.no_encrypt and os.environ.get("SIGIL_REQUIRE_ENCRYPTION"):
                raise wallet_store.PassphraseError("SIGIL_REQUIRE_ENCRYPTION is set but no passphrase was given")
            out["encrypted"] = False
            if not args.no_encrypt:
                out["warning"] = ("no passphrase available (no terminal, --passphrase-file or "
                                  "SIGIL_WALLET_PASSPHRASE): the keys are stored UNENCRYPTED; "
                                  "run encrypt-keys")
        wallet_store.save(w, args.wallet)
    finally:
        os.unlink(lock)
    return out


def cmd_address(args):
    w = _load(args)
    if args.home and not w.policy.trusts(args.home):
        # A payment to a home we do not trust would be sealed and then refused by us.
        raise CliError("this wallet does not trust that constellation (see the trust command)")
    a = w.address(args.home)
    wallet_store.save(w, args.wallet)  # the key must be stored before the address leaves
    return a


def cmd_bond_address(args):
    """An address whose lock is a witness bond (``locks.bond``): the operator's key may unbond after the
    unbond time, ``k`` of the auditors plus an equivocation proof against the witness may claim it. Pay
    the bond asset to it with ``pay`` and ``receive`` the payment file in this wallet (BONDS.md 4)."""
    w = _load(args)
    home = args.home or w.home
    if not w.policy.trusts(home):
        raise CliError("this wallet does not trust that constellation (see the trust command)")
    if (args.unbond_time is None) == (args.unbond_days is None):
        raise CliError("give exactly one of --unbond-time and --unbond-days")
    t = args.unbond_time if args.unbond_time is not None else int(w.clock()) + int(args.unbond_days * 86400)
    try:
        lock = locks.bond(w.fresh_key().pk, t, args.witness, args.auditor, args.k)
    except ValueError as e:
        raise CliError(f"not a valid bond: {e}") from e
    a = w.address(home, lock)
    wallet_store.save(w, args.wallet)  # the operator key is stored before the address leaves
    return {**a, "unbond_time": t}


def cmd_unbond(args):
    """The operator takes a bond back: spend the bond parcel this wallet holds into an address of its own.

    The bond's home witnesses accept it only after the unbond time (``after(T)``) and while the bond is
    unspent; before that they refuse and nothing is spent (BONDS.md 2)."""
    from . import bonds
    w = _load(args)
    tx, _, i = args.bond.partition(":")
    try:
        ref = model.ref(tx, int(i))
    except ValueError as e:
        raise CliError("--bond must be TID:I") from e
    h = w.holdings.get(model.parcel_id(ref))
    if h is None:
        raise CliError("this wallet does not hold that bond (post it with bond-address, pay and receive)")
    parcel = h["parcel"]
    info = bonds.parse_bond_lock(parcel["lock"])
    if info is None:
        raise CliError("that parcel is not a witness bond")
    if info["operator"] not in w.keys:
        raise CliError("this wallet does not hold the bond's operator key")
    # A refused attempt leaves its pledge standing until it expires (the wallet never signs two spends of one
    # sigil), so a retry repeats the very same transition instead of making a new one.
    prior = w.pledged.get(h["sigil"])
    again = w.pending.get(prior[1]) if prior else None
    if again is not None and again["body"].get("inputs") == [ref] and again["body"].get("memo") == "unbond":
        header, body, tid = again["header"], again["body"], prior[1]
    else:
        if args.payout:
            with open(args.payout) as f:
                addr = json.load(f)
            if not isinstance(addr, dict) or not {"home", "lock", "salt"} <= set(addr):
                raise CliError("payout file must hold {home, lock, salt}")
        else:
            addr = w.address(parcel["home"])
        out = [model.parcel(addr["home"], parcel["asset"], parcel["amount"], addr["lock"], addr["salt"])]
        header, body, tid = w.prepare([ref], out, memo="unbond")
    wallet_store.save(w, args.wallet)  # the new address key is stored before anything is signed
    unlocks = w.authorise(header, body)  # the pledge is saved before any witness sees it (on_pledge)
    try:
        w.seal(header, body, unlocks)
    except SealFailed:
        for s, _g in header["inputs"]:
            w.unpledge_if_unbound(s)
        wallet_store.save(w, args.wallet)
        raise
    w.finalise(header, body, unlocks)
    wallet_store.save(w, args.wallet)
    return {"tid": tid, "bond": ref, "asset": parcel["asset"], "amount": parcel["amount"],
            "unbond_time": info["unbond_time"]}


def cmd_issue(args):
    w = _load(args)
    if args.supply <= 0:
        raise CliError("supply must be positive")
    if args.mint_cap < 0:
        raise CliError("mint cap must be nonnegative")
    _check_exposure_cap(w, args.home or w.home, None, args.supply + args.mint_cap)
    asset = w.issue(args.name, args.supply, args.home, mint_cap=args.mint_cap)
    wallet_store.save(w, args.wallet)
    return {"asset": asset, "name": args.name, "supply": args.supply, "mint_cap": args.mint_cap}


def cmd_mint(args):
    w = _load(args)
    if args.amount <= 0:
        raise CliError("amount must be positive")
    _check_exposure_cap(w, w.home, args.asset, args.amount)
    try:
        tid = w.mint(args.asset, args.amount)
    finally:
        # Mint selection can settle an older pledge even when this request fails.
        wallet_store.save(w, args.wallet)
    return {"tid": tid, "asset": args.asset, "amount": args.amount,
            "balance": w.balance(args.asset),
            "remaining_mint_cap": w.balance(model.MINT_PREFIX + args.asset)}


def cmd_balance(args):
    w = _load(args, local=True, keys=False)
    if args.asset:
        return {args.asset: w.balance(args.asset)}
    return _balances(w)


def cmd_pending(args):
    if args.handoffs:
        return {"handoffs": wallet_store.pending_ids(args.wallet, handoffs=True)}
    return {"pending": wallet_store.pending_ids(args.wallet)}


def cmd_assets(args):
    w = _load(args, local=True, keys=False)
    return [{"asset": a, "name": _asset_name(w, a), "balance": b} for a, b in _balances(w).items()]


def _write_payment(path: str, payment: dict, *, replace: bool = True) -> None:
    """Write a payment file atomically: a crash leaves the whole file or none."""
    wallet_store._atomic_write(path, json.dumps(payment, sort_keys=True), 0o600, replace=replace)


def _hand_out_completed(w: Wallet, args) -> list:
    """Write a payment file for every transition a retry completed (Wallet.completed)."""
    done = []
    # A payment to stamp desks stays in ``completed`` until every desk it pays has delivered
    # (``sigil/stampdesk_client.py``): they are shown its history, so it is not handed out as a file.
    desk_held = {o.get("payment_tid") for o in w.stamp_orders.values() if o.get("state") != "done" and "serials" in o}
    for tid in list(w.completed):
        if tid in desk_held:
            continue
        if tid in w.outgoing_payments:
            refs = [model.ref(tid, 0)]
        else:
            refs = [model.ref(tid, i) for i, o in enumerate(w.dossier.transitions[tid]["body"]["outputs"])
                    if model.sigil_of(o) not in w.issued]
        path = f"{args.out}.{tid[:16]}.json"
        _write_payment(path, {"dossier": json.loads(w.dossier.ancestry([tid]).to_json()), "refs": refs})
        done.append({"tid": tid, "out": path})
        w.completed.remove(tid)
    if done:
        wallet_store.save(w, args.wallet)
    return done


def cmd_trust(args):
    w = _load(args)
    if args.cid not in w.network.registry:
        raise CliError("constellation not in the directory (or its charter could not be verified)")
    w.trust(args.cid)
    wallet_store.save(w, args.wallet)
    return {"trusted": sorted(w.policy.trusted)}


def cmd_check_home(args):
    """Ask every member and standby member of a home which protections its build has (``sigil/protections.py``)."""
    net = _network(args.directory)
    if args.cid not in net.registry:
        raise CliError("constellation not in the directory (or its charter could not be verified)")
    result = home_report(net, args.cid)
    if args.admin_token is not None:
        token = configfiles.load(args.admin_token, configfiles.parse_token)
        result["handover"] = net.handover_report(args.cid, token)
        if result["handover"]["warning"]:
            print(f"warning: {result['handover']['warning']}", file=sys.stderr)
    return result


def cmd_evidence(args):
    """Set which homes the wallet requires STATUS evidence of (SPEC §4 rule 3b, ``Wallet.evidence_required``)."""
    w = _load(args, local=True)
    for cid in args.require:
        w.evidence_required.add(cid)
    for cid in args.allow_missing:
        w.evidence_required.discard(cid)
    if args.require or args.allow_missing:
        wallet_store.save(w, args.wallet)
    return {"evidence_required": sorted(w.evidence_required)}


# --- buy-stamps (stamp desks: docs/design/PAID_STAMPS.md) --------------------------------------
def _unsigned_desk(args) -> bool:
    """``--allow-unsigned-desk``, said out loud every time it is used."""
    if args.allow_unsigned_desk:
        print("WARNING: --allow-unsigned-desk: a desk advertisement nobody signed is being accepted. Over plain http, "
              "anyone on the network path can point this wallet at their own desk and keep what it pays. "
              "Use https, or a witness that signs its advertisement.", file=sys.stderr)
    return args.allow_unsigned_desk


def _desk_warnings(out: dict) -> dict:
    for message in out.get("desk_warnings", ()):
        print(f"warning: {message}", file=sys.stderr)
    return out


def cmd_buy_stamps(args):
    """Pay every stamp-selling witness's desk with one payment (``sigil/stampdesk_client.py`` has the logic)."""
    from .stampdesk_client import buy_stamps
    if args.count <= 0:
        raise CliError("count must be positive")
    w = _load(args)
    save = lambda: wallet_store.save(w, args.wallet)  # noqa: E731
    return _desk_warnings(buy_stamps(w, save, args.cid, args.count, max_price=args.max_price, starter=args.starter,
                      exact=args.exact, change_home=args.change_home, resume_only=args.resume,
                      top_up=args.top_up, allow_unsigned_desk=_unsigned_desk(args),
                      require_fresh_desk=args.require_fresh_desk, allow_stale_desk=args.allow_stale_desk,
                      allow_insecure_starter=args.allow_insecure_starter,
                      require_signed_desk=args.require_signed_desk))


def cmd_refund_stamps(args):
    """Ask the desks to give back the payment of every paid order that was not delivered (PAID_STAMPS section 15)."""
    from .stampdesk_client import refund_stamps
    w = _load(args)
    save = lambda: wallet_store.save(w, args.wallet)  # noqa: E731
    return _desk_warnings(refund_stamps(w, save, args.cid, purchase_id=args.purchase_id, allow_unsigned_desk=_unsigned_desk(args),
                         change_home=args.change_home, require_signed_desk=args.require_signed_desk))
def cmd_export_desk_evidence(args):
    """Write the evidence that desks were paid for orders still undelivered (``sigil/desk_evidence.py``)."""
    from .desk_evidence import export
    w = _load(args, local=True, keys=False)
    bundles = export(w, args.purchase_id)
    if not bundles:
        raise CliError("no paid, undelivered stamp order to export")
    with open(args.out, "x", encoding="utf-8") as f:
        json.dump({"evidence": bundles}, f)
    return {"out": args.out, "purchase_ids": [b["purchase_id"] for b in bundles]}


def cmd_verify_desk_evidence(args):
    """Check an evidence file against a charter registry you agree to (``{cid: chain}``); needs no wallet."""
    from .desk_evidence import verify
    from .encoding import load_unique_json
    from .validate import DEFAULT_LIMITS
    DEFAULT_LIMITS.check_size_of(os.path.getsize(args.file))
    with open(args.registry, "rb") as f:
        chains = load_unique_json(f.read())
    with open(args.file, "rb") as f:
        bundles = load_unique_json(f.read())
    answers = {}
    if args.signatures:
        with open(args.signatures, "rb") as f:
            answers = load_unique_json(f.read())
    if not (isinstance(bundles, dict) and isinstance(bundles.get("evidence"), list) and isinstance(answers, dict)):
        raise CliError("expected an export-desk-evidence file (and signatures as {purchase_id: [hex, ...]})")
    return {"evidence": [verify(chains, b, signatures=answers.get(b.get("purchase_id")) if isinstance(b, dict) else None)
                         for b in bundles["evidence"]]}
# --- end buy-stamps -----------------------------------------------------------------------------


def _deliver_payment(w: Wallet, args, tid: str, *, replace: bool) -> None:
    payment = {"dossier": json.loads(w.dossier.ancestry([tid]).to_json()), "refs": [model.ref(tid, 0)]}
    _write_payment(args.out, payment, replace=replace)
    w.completed.remove(tid)
    w.outgoing_payments.remove(tid)
    # Clear the handoff in durable state before pruning its ancestry from dossier.json.
    wallet_store.save(w, args.wallet)
    w.prune()
    wallet_store.save(w, args.wallet)


def cmd_pay(args):
    w = _load(args)
    with open(args.address) as f:
        addr = json.load(f)
    if not isinstance(addr, dict) or not {"home", "lock", "salt"} <= set(addr):
        raise CliError("address file must hold {home, lock, salt}")
    if args.amount <= 0:
        raise CliError("amount must be positive")
    w.refresh()  # coins close to the generation limit move to fresh addresses first
    wallet_store.save(w, args.wallet)
    try:
        refs, outputs = w.payment_outputs(args.asset, args.amount, addr)
    finally:
        # Selecting may complete an earlier payment that was left pending: hand it out.
        completed = _hand_out_completed(w, args)
    header, body, tid = w.prepare(refs, outputs)
    w.outgoing_payments.add(tid)  # persist CLI pay provenance with the first pledge
    unlocks = w.authorise(header, body)
    wallet_store.save(w, args.wallet)  # persist the pledge before any witness sees it
    try:
        w.seal(header, body, unlocks)
    except SealFailed:
        for s, _g in header["inputs"]:
            w.unpledge_if_unbound(s)
        wallet_store.save(w, args.wallet)
        raise
    tid = w.finalise(header, body, unlocks)
    # Until its payment file exists the payment is listed as completed-not-handed-out, so a
    # crash before (or while) the file is written hands it out on the next run instead of
    # losing it: the input is consumed either way.
    w.completed.append(tid)
    wallet_store.save(w, args.wallet)
    _deliver_payment(w, args, tid, replace=True)
    return {"tid": tid, "out": args.out, "asset": args.asset, "amount": args.amount,
            "balance": w.balance(args.asset), "completed": completed}


def cmd_recover_payment(args):
    tid = args.tid
    w = _load(args, recovery_tid=tid)
    if tid not in w.outgoing_payments or (tid not in w.pending and tid not in w.completed):
        raise CliError("no recoverable CLI payment with this transaction ID")
    if os.path.lexists(args.out):
        raise CliError("output already exists; choose a new payment file")

    if tid not in w.completed:
        p = w.pending[tid]
        header, body, unlocks = p["header"], p["body"], p.get("mine", {})
        if (model.transition_id(header) != tid or header["body"] != model.body_hash(body)
                or len(header["inputs"]) != len(body["inputs"]) or not header["inputs"]):
            raise CliError("saved payment does not match its transaction ID")
        for ref, (sigil, gen) in zip(body["inputs"], header["inputs"]):
            holding = w.holdings.get(model.parcel_id(ref))
            if (not holding or (holding["sigil"], holding["gen"]) != (sigil, gen)
                    or w.pledged.get(sigil, ())[:2] != (gen, tid)
                    or w.aborted.get(sigil, {}).get("tid") == tid):
                raise CliError("payment no longer has its original holdings and pledges")
            if not locks.evaluate(holding["parcel"]["lock"], unlocks.get(sigil), sigil, tid, None):
                raise CliError("payment lacks a valid saved unlock")
        try:
            w.seal(header, body, unlocks)
        except SealFailed:
            wallet_store.save(w, args.wallet)  # a rejected seal attempt can consume stamps
            raise
        w.finalise(header, body, unlocks)
        w.completed.append(tid)
        wallet_store.save(w, args.wallet)  # keep the handoff until its file exists

    if tid not in w.dossier.transitions:
        raise CliError("completed payment is missing from the wallet dossier")
    _deliver_payment(w, args, tid, replace=False)
    return {"tid": tid, "out": args.out}


def cmd_releases(args):
    """Releases that are not finished: what holds them up, and whether a coin is stuck."""
    w = _load(args, keys=False)
    return {"releases": w.release_report()}


def cmd_complete_released(args):
    w = _load(args)
    if os.path.lexists(args.out):
        raise CliError("output already exists; choose a new payment file")
    try:
        w.complete_released(args.tid)
    finally:
        wallet_store.save(w, args.wallet)  # the pledge (and a consumed stamp) outlive a failure
    _deliver_payment(w, args, args.tid, replace=False)
    return {"tid": args.tid, "out": args.out}


def cmd_receive(args):
    w = _load(args)
    limits = w.policy.limits
    try:
        # A payment file comes from a stranger: bound its size before reading or parsing it.
        limits.check_size_of(os.path.getsize(args.payment))
        with open(args.payment) as f:
            obj = json.load(f)
        dossier = Dossier.from_json(json.dumps(obj["dossier"]), limits)
        refs = list(obj["refs"])
        ids = [model.parcel_id(r) for r in refs]
    except InvalidDossier:
        raise
    except (ValueError, KeyError, TypeError, RecursionError) as e:
        raise CliError(f"malformed payment file: {e}") from e
    # A multi-party transition (a swap) we authorised and the other party completed: record it
    # from their dossier (our wallet may lack an unlock it needs, e.g. after a crash).
    done = []
    try:
        mine = [t for t in dossier.transitions if isinstance(t, str) and t in w.pending]
    except TypeError as e:
        raise InvalidDossier(f"malformed payment: {e}") from e
    for tid in mine:
        try:
            w.accept_completed(dossier, tid)
        except (KeyError, TypeError, AttributeError) as e:
            raise InvalidDossier(f"malformed payment: {e}") from e
        done.append(tid)
        wallet_store.save(w, args.wallet)
    new = [r for r, i in zip(refs, ids) if i not in w.holdings]
    if not new and done:
        return {"already": False, "completed": done, "received": []}
    if not new:
        return {"already": True, "received": []}
    try:
        got = w.receive(dossier, new, deep=True if args.deep else None)
    except (KeyError, TypeError, ValueError) as e:
        raise InvalidDossier(f"malformed payment: {e}") from e
    wallet_store.save(w, args.wallet)
    return {"already": False,
            "received": [{"asset": p["asset"], "amount": p["amount"], "home": p["home"]} for p in got]}


def cmd_export_dossier(args):
    return json.loads(_load(args, keys=False).dossier.to_json())


def cmd_encrypt_keys(args):
    if wallet_store.keys_encrypted(args.wallet):
        raise CliError("keys are already encrypted (use change-passphrase)")
    n = wallet_store.encrypt_keys(args.wallet, _need_passphrase(args, confirm=True))
    return {"wallet": args.wallet, "encrypted": True, "keys": n}


def cmd_change_passphrase(args):
    old = _need_passphrase(args)
    n = wallet_store.change_passphrase(args.wallet, old, _need_passphrase(args, new=True, confirm=True))
    return {"wallet": args.wallet, "encrypted": True, "keys": n}


MANIFEST = "manifest.json"
RESTORE_WARNING = (
    "A restored backup is a snapshot. Anything done with this wallet after the backup is unknown to it: "
    "(1) pledges (authorisations to spend, saved in state.json before witnesses see them) made later are "
    "forgotten, so the restored wallet may select the same parcels and sign a conflicting transition, "
    "which witnesses that already bound the first spend refuse and which can leave a parcel stuck; "
    "(2) parcels received after the backup are missing from the dossier and holdings; "
    "(3) keys created after the backup (addresses already given out) are missing, so money sent to them "
    "cannot be spent. Restore only to recover from loss, never run the old and new wallet together, "
    "and do not treat the restored balance as final until payers confirm what they sent.")


def _skip(name: str) -> bool:
    return name in (wallet_store.LOCK, ".init.lock") or name.startswith(".tmp-")


def cmd_backup(args):
    d = os.path.abspath(args.wallet)
    if os.path.commonpath([d, os.path.abspath(args.out)]) == d:
        raise CliError("write the backup outside the wallet directory")
    if not args.allow_plaintext_keys and not wallet_store.keys_encrypted(args.wallet):
        raise CliError("the wallet keys are not encrypted; run encrypt-keys first, or pass "
                       "--allow-plaintext-keys to write an archive that anyone can spend from")
    files = {}
    for name in sorted(os.listdir(d)):
        if _skip(name):
            continue
        path = os.path.join(d, name)
        if not os.path.isfile(path) or os.path.islink(path):
            raise CliError(f"unexpected entry in the wallet directory: {name}")
        with open(path, "rb") as f:
            files[name] = f.read()
    manifest = {"v": 1, "created": int(time.time()), "encrypted_keys": wallet_store.keys_encrypted(args.wallet),
                "files": {n: {"sha256": hashlib.sha256(b).hexdigest(), "blake2b": hashlib.blake2b(b).hexdigest(),
                              "size": len(b)} for n, b in files.items()}}
    buf = io.BytesIO()
    with tarfile.open(fileobj=buf, mode="w") as tar:
        for name, data in [(MANIFEST, json.dumps(manifest, sort_keys=True).encode()), *files.items()]:
            ti = tarfile.TarInfo(name)
            ti.size, ti.mode, ti.mtime = len(data), 0o600, 0
            tar.addfile(ti, io.BytesIO(data))
    wallet_store._atomic_write(args.out, buf.getvalue(), 0o600, replace=False)
    out = {"out": args.out, "files": sorted(files), "encrypted_keys": manifest["encrypted_keys"]}
    if not manifest["encrypted_keys"]:
        out["warning"] = "this archive contains PLAINTEXT secret keys: protect it like cash"
    return out


MAX_ARCHIVE_BYTES = 1 << 30   # a restored wallet is read into memory: no member, nor all of them, may claim more


def _read_archive(path: str) -> dict:
    """Parse and verify a backup; returns {name: bytes}. Rejects anything unexpected."""
    try:
        with tarfile.open(path, mode="r:") as tar:
            members = tar.getmembers()
            data = {}
            claimed = 0
            for m in members:
                name = m.name
                if (not m.isfile() or name != os.path.basename(name) or name in ("", ".", "..")
                        or "\\" in name or name in data or _skip(name)):
                    raise CliError(f"unsafe or unexpected archive entry: {name!r}")
                # A sparse member a few hundred bytes long expands to whatever its header says, and a
                # header can claim any size: judge the claim before reading anything (WAL-1).
                claimed += m.size
                if m.issparse() or m.size > MAX_ARCHIVE_BYTES or claimed > MAX_ARCHIVE_BYTES:
                    raise CliError(f"unsafe or unexpected archive entry: {name!r} (sparse or too large)")
                data[name] = tar.extractfile(m).read()
    except (tarfile.TarError, EOFError) as e:
        raise CliError(f"not a valid backup archive: {e}") from e
    try:
        manifest = json.loads(data.pop(MANIFEST))
        listed = manifest["files"]
        if manifest["v"] != 1 or set(listed) != set(data):
            raise CliError("archive contents do not match its manifest")
        for name, b in data.items():
            if (hashlib.sha256(b).hexdigest() != listed[name]["sha256"]
                    or hashlib.blake2b(b).hexdigest() != listed[name]["blake2b"]):
                raise CliError(f"digest mismatch for {name}: the archive is corrupted or tampered with")
    except (KeyError, TypeError, ValueError) as e:
        raise CliError(f"backup manifest is missing or malformed: {e}") from e
    if not {wallet_store.KEYS, wallet_store.STATE, wallet_store.DOSSIER} <= set(data):
        raise CliError("archive lacks keys.json, state.json or dossier.json")
    return data


def cmd_restore(args):
    target = os.path.abspath(args.wallet)
    if os.path.islink(args.wallet) or os.path.lexists(args.wallet) and (
            not os.path.isdir(args.wallet) or os.listdir(args.wallet)):
        raise CliError(f"refusing to restore over an existing wallet or non-empty path: {args.wallet}")
    data = _read_archive(args.archive)
    os.makedirs(os.path.dirname(target), exist_ok=True)
    tmp = tempfile.mkdtemp(dir=os.path.dirname(target), prefix=".restore-")
    try:
        os.chmod(tmp, 0o700)
        for name, b in data.items():
            wallet_store._atomic_write(os.path.join(tmp, name), b, 0o600)
        os.rename(tmp, target)  # fails if target became a non-empty directory meanwhile
        fsync_parent(target)
    except BaseException:
        shutil.rmtree(tmp, ignore_errors=True)
        raise
    return {"wallet": args.wallet, "files": sorted(data),
            "encrypted_keys": wallet_store.keys_encrypted(args.wallet), "warning": RESTORE_WARNING}


# ---------------------------------------------------------------------------------------------
# Witness bonds (docs/design/BONDS.md): gossip, bonds, claim-bond.

def _gossip(w: Wallet, scan: int = 0) -> dict:
    """One gossip round for the wallet: its proofs go out, what peers hold comes in (BONDS.md 5.1)."""
    from .gossip import GossipStore, gossip_round
    before = set(w.proofs)
    scanned = w.scan_votes(scan) if scan else 0
    store = GossipStore(w.network.registry)
    for p in w.proofs.values():
        store.add_proof(p)
    rounds = gossip_round(w.network, store)
    store.apply(w.policy)
    for p in store.proofs.values():
        w.add_proof(p)
    return {"learned": rounds["learned"], "pushed": rounds["pushed"], "peers": rounds["peers"],
            "scanned": scanned, "new_proofs": sorted(set(w.proofs) - before), "accused": sorted(w.proofs)}


def cmd_gossip(args):
    w = _load(args)
    out = _gossip(w, args.scan)
    wallet_store.save(w, args.wallet)
    if args.out:
        _write_payment(args.out, {"proofs": list(w.proofs.values())})
        out["out"] = args.out
    return out


def _clock(w: Wallet, args) -> int:
    return int(args.now) if getattr(args, "now", None) is not None else int(w.clock())


def cmd_bonds(args):
    from . import bonds
    w = _load(args)
    shared = []
    if args.shared_operators:
        with open(args.shared_operators) as f:
            shared = [tuple(p) for p in json.load(f)]
    docs = {}
    try:
        rep = bonds.constellation_bonds(w, args.cid, now=_clock(w, args), min_unbond=args.min_unbond_days * 86400,
                                        min_seq=w.bond_seqs, shared_operators=shared, deep=not args.no_deep,
                                        docs=docs)
    except bonds.BondError as e:
        raise CliError(str(e)) from e
    for pk, seq in rep.pop("seqs").items():
        w.bond_seqs[pk] = max(seq, w.bond_seqs.get(pk, 0))
    wallet_store.save(w, args.wallet)
    if args.export_dir:
        os.makedirs(args.export_dir, mode=0o700, exist_ok=True)
        for item in rep["witnesses"]:
            for i, b in enumerate(item["bonds"]):
                if b["ok"]:
                    d = bonds.manifest_dossier(docs[item["witness"]]).ancestry([b["ref"]["tx"]])
                    _write_payment(os.path.join(args.export_dir, f"{item['witness'][:12]}-{i}.json"),
                                   bonds.bond_entry_file(b["ref"], d))
    return rep


def _load_entry(path: str, limits=None) -> tuple[dict, Dossier]:
    """A bond file: its dossier came from a witness's published document, so it is a stranger's (DOS-1)."""
    try:
        if limits is not None:
            limits.check_size_of(os.path.getsize(path))
        with open(path) as f:
            obj = json.load(f)
        ref = obj["ref"]
        return ref, Dossier.from_json(json.dumps(obj["dossier"]), limits)
    except (OSError, ValueError, KeyError, TypeError, InvalidDossier) as e:
        raise CliError(f"malformed bond file: {e}") from e


def cmd_claim_bond(args):
    import secrets

    from . import bonds
    from .auditor import RemoteAuditor, payout
    from .charter import faults, quorum
    from .crypto import verify
    from .proofs import verify_equivocation
    from .witness import Rejected
    w = _load(args)
    ref, dossier = _load_entry(args.bond, w.policy.limits)
    # 1. the bond is a bond, and a real one history-wise.
    parcel = w.watch(dossier, ref)
    info = bonds.parse_bond_lock(parcel["lock"])
    if info is None:
        raise CliError("that parcel is not a witness bond")
    accused = info["witness"]
    # 2. a proof against the bond's witness.
    if args.proof:
        try:
            with open(args.proof) as f:
                proof = json.load(f)
        except (OSError, ValueError) as e:
            raise CliError(f"malformed proof file: {e}") from e
        if isinstance(proof, dict) and "proofs" in proof:  # a `gossip --out` file
            found = [p for p in proof["proofs"] if isinstance(p, dict) and isinstance(p.get("a"), dict)
                     and p["a"].get("witness") == accused]
            proof = found[0] if found else None
    else:
        out = _gossip(w, args.scan) if args.gossip else None
        if out is not None:
            wallet_store.save(w, args.wallet)
        proof = w.proofs.get(accused)
    if proof is None:
        raise CliError("no equivocation proof against the bond's witness (try --gossip)")
    if not verify_equivocation(proof):
        raise CliError("not a valid equivocation proof")
    if proof["a"]["witness"] != accused:
        raise CliError("the proof accuses a different witness than the bond's")
    # 3. the bond must still be there.
    answered, bound, keys = w.confirm_unspent(parcel)
    if not keys:
        raise CliError("the bond's home has no known charter")
    if len(bound) > faults(len(keys)):
        raise CliError("bond already spent")
    if len(answered) < quorum(len(keys)):
        raise CliError("too few of the bond home's witnesses answered to confirm it is unspent")
    # 4. the auditors, and what they will let a claim pay.
    auditors, infos = [], []
    for url in args.auditor:
        try:
            a = RemoteAuditor(url, cafile=getattr(w.network, "cafile", None))  # an https auditor is verified with the directory's CA
        except Rejected:
            continue
        if a.pk in info["auditors"] and all(a.pk != b.pk for b in auditors):
            auditors.append(a)
    if not auditors:
        raise CliError("no reachable auditor of this bond")
    infos = {(json.dumps(a.beneficiary, sort_keys=True), a.claimer_bps) for a in auditors}
    if len(infos) != 1:
        raise CliError("the auditors disagree on the payout")
    ben, bps = auditors[0].beneficiary, auditors[0].claimer_bps
    claimer_amt, rest = payout(parcel["amount"], bps)
    outputs = []
    if claimer_amt:
        if args.payout:
            with open(args.payout) as f:
                addr = json.load(f)
            if not isinstance(addr, dict) or not {"home", "lock", "salt"} <= set(addr):
                raise CliError("payout file must hold {home, lock, salt}")
        else:
            addr = w.address(w.home or parcel["home"])
        outputs.append(model.parcel(addr["home"], parcel["asset"], claimer_amt, addr["lock"], addr["salt"]))
    outputs.append(model.parcel(ben["home"], parcel["asset"], rest, ben["lock"], secrets.token_hex(16)))
    header, body, tid = w.prepare([ref], outputs, memo="bond claim")
    sigil = model.sigil_of(parcel)
    expires = int(w.clock()) + w.pledge_ttl  # the auditors' signatures bind this exact value
    wallet_store.save(w, args.wallet)  # the claimer address key is stored before anything is signed
    # 5. k auditor signatures over this exact transition.
    req = {"bond": {"ref": ref, "dossier": json.loads(w.dossier.ancestry([ref["tx"]]).to_json())},
           "proof": proof, "header": header, "body": body, "expires": expires}
    sigs, refusals = {}, {}
    for a in auditors:
        if len(sigs) >= info["k"]:
            break
        try:
            sig = a.sign(req)
        except Rejected as e:
            refusals[a.pk] = str(e)
            continue
        if verify(a.pk, "unlock", model.unlock_message(sigil, tid, expires), sig):
            sigs[a.pk] = sig
        else:
            refusals[a.pk] = "invalid signature"
    if len(sigs) < info["k"]:
        raise CliError(f"only {len(sigs)} of the {info['k']} auditor signatures needed; nothing was spent "
                       f"({json.dumps(refusals, sort_keys=True)})")
    # 6. spend the bond. The pledge is saved before any witness sees it (on_pledge).
    claim = {"equivocations": [proof], "expires": expires, "sigs": sigs}
    w.outgoing_payments.add(tid)
    unlocks = w.authorise(header, body, {sigil: claim}, expires=expires)
    try:
        w.seal(header, body, unlocks)
    except SealFailed:
        for s, _g in header["inputs"]:
            w.unpledge_if_unbound(s)
        wallet_store.save(w, args.wallet)
        raise
    w.finalise(header, body, unlocks)
    w.outgoing_payments.discard(tid)
    wallet_store.save(w, args.wallet)
    # 7. the receipt, and a payment file for the beneficiary's output (the CLI cannot deliver it).
    bi = len(outputs) - 1
    bfile = f"{args.out}.beneficiary.json"
    _write_payment(bfile, {"dossier": json.loads(w.dossier.ancestry([tid]).to_json()), "refs": [model.ref(tid, bi)]})
    receipt = {"tid": tid, "bond": ref, "accused": accused, "auditors": sorted(sigs),
               "claimer": {"ref": model.ref(tid, 0), "amount": claimer_amt} if claimer_amt else None,
               "beneficiary": {"ref": model.ref(tid, bi), "amount": rest, "payment": bfile}}
    _write_payment(args.out, receipt)
    return receipt


def _check_exposure_cap(w: Wallet, home: str, asset: str | None, amount: int) -> None:
    """Issuer side of the exposure cap (BONDS.md 6): refuse to put more supply at a home than the
    wallet's cap allows (``asset`` None: a new asset, only a ``*`` cap applies)."""
    from .exposure import cap_for, held_at
    cap = cap_for(w, home, asset or "*")
    if cap is not None and (held_at(w, home, asset) if asset else 0) + amount > cap:
        raise CliError(f"would exceed the exposure cap at {home[:12]}")


def cmd_exposure(args):
    from . import bonds, exposure
    w = _load(args)
    for spec in args.wallet_cap:
        try:
            home, asset, n = exposure.parse_cap(spec)
        except ValueError as e:
            raise CliError(str(e)) from e
        w.max_exposure.setdefault(home, {})[asset] = n
    for home in args.clear_cap:
        w.max_exposure.pop(home, None)
    values = None
    if args.values:
        with open(args.values) as f:
            values = json.load(f)
        if not isinstance(values, dict):
            raise CliError("values file must map asset ids to prices")
    caps = {}
    for spec in args.max_home_exposure:
        home, _, amount = spec.partition("=")
        try:
            caps[home] = int(amount)
        except ValueError as e:
            raise CliError(f"--max-home-exposure must be CID=AMOUNT, not {spec!r}") from e
    homes = sorted(set(exposure.held_by_home(w)) | set(caps) | set(args.cid))
    reports = {}
    for home in homes:
        try:
            reports[home] = bonds.constellation_bonds(w, home, now=_clock(w, args), min_unbond=args.min_unbond_days * 86400,
                                                      min_seq=w.bond_seqs, deep=not args.no_deep)
        except bonds.BondError:
            continue  # no known charter: the home stays unbacked
        for pk, seq in reports[home]["seqs"].items():
            w.bond_seqs[pk] = max(seq, w.bond_seqs.get(pk, 0))
    wallet_store.save(w, args.wallet)
    out = {"homes": exposure.exposure_report(w, reports, values, caps), "wallet_caps": w.max_exposure}
    if args.emit_scenario:
        if len(reports) != 1:
            raise CliError("--emit-scenario needs exactly one home (give --cid)")
        scenario = exposure.economics_scenario(next(iter(reports.values())), values,
                                               max_concurrent_loss=args.max_concurrent_loss)
        _write_payment(args.emit_scenario, scenario)
        out["scenario"] = args.emit_scenario
    return out


STATE_CHANGING = {"address", "bond-address", "unbond", "issue", "mint", "pay", "recover-payment", "complete-released", "receive", "trust", "buy-stamps", "refund-stamps",
                  "encrypt-keys", "change-passphrase", "backup", "gossip", "bonds", "claim-bond", "exposure", "evidence"}


def parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(prog="sigil", description="Sigil command-line wallet")
    p.add_argument("--wallet", required=True, help="wallet directory (BACK IT UP)")
    p.add_argument("--directory", help="network directory JSON (optional for balance, assets, pending, and completed payment handoffs)")
    p.add_argument("--passphrase-file", help="file holding the wallet passphrase (else $SIGIL_WALLET_PASSPHRASE, "
                   "else a terminal prompt); there is deliberately no way to pass it as an argument")
    p.add_argument("--lock-timeout", type=float, default=0.0,
                   help="seconds to wait for another state-changing command on this wallet (default: fail at once)")
    sub = p.add_subparsers(dest="cmd", required=True)
    s = sub.add_parser("init"); s.set_defaults(fn=cmd_init)
    s.add_argument("--no-encrypt", action="store_true", help="store keys.json in plaintext (tests, automation)")
    s.add_argument("--home", required=True); s.add_argument("--name", default="wallet")
    s.add_argument("--deep-threshold", type=int, default=None)
    s = sub.add_parser("address"); s.set_defaults(fn=cmd_address); s.add_argument("--home")
    s = sub.add_parser("bond-address", help="an address locked as a bond on a witness key (pay it, then receive)")
    s.set_defaults(fn=cmd_bond_address)
    s.add_argument("--witness", required=True, metavar="PK", help="the witness key the bond backs")
    s.add_argument("--auditor", action="append", required=True, metavar="PK", help="an auditor key (repeat; at least 3)")
    s.add_argument("-k", type=int, required=True, help="auditor signatures needed to claim (at least 2)")
    s.add_argument("--home", help="the bond home (default: the wallet's home)")
    s.add_argument("--unbond-days", type=float, metavar="D", help="the operator may unbond D days from now")
    s.add_argument("--unbond-time", type=int, metavar="T", help="the operator may unbond at this unix time")
    s = sub.add_parser("unbond", help="the operator takes a bond back (accepted only after its unbond time)")
    s.set_defaults(fn=cmd_unbond)
    s.add_argument("--bond", required=True, metavar="TID:I"); s.add_argument("--payout", metavar="ADDRESS_FILE")
    s = sub.add_parser("issue"); s.set_defaults(fn=cmd_issue)
    s.add_argument("name"); s.add_argument("supply", type=int); s.add_argument("--home")
    s.add_argument("--mint-cap", type=int, default=0, help="predeclare additional supply the issuer can mint later")
    s = sub.add_parser("mint"); s.set_defaults(fn=cmd_mint)
    s.add_argument("asset"); s.add_argument("amount", type=int)
    s = sub.add_parser("balance"); s.set_defaults(fn=cmd_balance); s.add_argument("asset", nargs="?")
    s = sub.add_parser("assets"); s.set_defaults(fn=cmd_assets)
    s = sub.add_parser("pending", help="list locally saved pending transaction IDs")
    s.set_defaults(fn=cmd_pending)
    s.add_argument("--handoffs", action="store_true", help="list completed CLI payments awaiting file output")
    s = sub.add_parser("pay"); s.set_defaults(fn=cmd_pay)
    s.add_argument("address"); s.add_argument("asset"); s.add_argument("amount", type=int)
    s.add_argument("--out", required=True)
    s = sub.add_parser("recover-payment", help="retry a pending CLI payment or export its completed handoff offline")
    s.set_defaults(fn=cmd_recover_payment)
    s.add_argument("tid"); s.add_argument("--out", required=True)
    s = sub.add_parser("releases", help="list pledges being released and released payments without a final certificate")
    s.set_defaults(fn=cmd_releases)
    s = sub.add_parser("complete-released", help="sign a released payment again and PAY it: the way out of a stuck coin")
    s.set_defaults(fn=cmd_complete_released)
    s.add_argument("tid"); s.add_argument("--out", required=True)
    s = sub.add_parser("receive"); s.set_defaults(fn=cmd_receive)
    s.add_argument("payment"); s.add_argument("--deep", action="store_true")
    s = sub.add_parser("export-dossier"); s.set_defaults(fn=cmd_export_dossier)
    s = sub.add_parser("trust"); s.set_defaults(fn=cmd_trust); s.add_argument("cid")
    s = sub.add_parser("check-home", help="ask every member of a home which protections its build lacks")
    s.set_defaults(fn=cmd_check_home); s.add_argument("cid")
    s.add_argument("--admin-token", metavar="FILE",
                   help="operator token: also say how large the next hand-over is, against the limit")
    s = sub.add_parser("evidence", help="require STATUS evidence of a constellation (SPEC 4 rule 3b): only once every one of its "
                       "members runs a build that returns it; with no option, print the constellations required")
    s.set_defaults(fn=cmd_evidence)
    s.add_argument("--require", action="append", default=[], metavar="CID",
                   help="set aside a report of a binding that carries no evidence, under rule 3a's count")
    s.add_argument("--allow-missing", action="append", default=[], metavar="CID",
                   help="stop requiring evidence of this constellation (an evidence-less report blocks again)")
    s = sub.add_parser("buy-stamps"); s.set_defaults(fn=cmd_buy_stamps)
    s.add_argument("cid"); s.add_argument("count", type=int)
    s.add_argument("--max-price", type=int, help="most to pay each desk in total (default: advertised price x count)")
    s.add_argument("--starter", action="store_true", help="take only the free starter allowance")
    s.add_argument("--allow-insecure-starter", action="store_true",
                   help="with --starter, ask a desk for it over plain http from a non-loopback address (anyone on the "
                        "path can then take the free stamps; refused otherwise)")
    s.add_argument("--exact", action="store_true", help="pay with a coin of exactly the price")
    s.add_argument("--change-home", help="constellation for the change output of the payment")
    s.add_argument("--resume", action="store_true", help="finish unfinished orders only; buy nothing new")
    s.add_argument("--allow-unsigned-desk", action="store_true",
                   help="accept a desk advertisement the witness did not sign even over plain http from a non-loopback "
                        "address (a witness from before signed adverts; anyone on the path can then swap the desk)")
    s.add_argument("--require-signed-desk", action="store_true",
                   help="ask nothing of a desk whose advertisement its witness did not sign, even over https or on "
                        "loopback (without this, such a desk is used there, with a warning)")
    g = s.add_mutually_exclusive_group()
    g.add_argument("--require-fresh-desk", action="store_true",
                   help="pay only on an advertisement the witness signs for a fresh nonce of ours (refuses a witness "
                        "from before the challenge)")
    g.add_argument("--allow-stale-desk", action="store_true",
                   help="accept the witness's short-lived signature alone when it says (or has shown before) that it "
                        "answers nonces and does not (rolled back, or a proxy dropping the query); a replay within "
                        "300 s is then possible")
    s.add_argument("--top-up", action="store_true",
                   help="COUNT is the number of stamps to hold per witness: buy only what is missing (e.g. after a desk was down)")
    s = sub.add_parser("refund-stamps", help="have the desks of CID return the payment of orders paid but not delivered")
    s.set_defaults(fn=cmd_refund_stamps); s.add_argument("cid")
    s.add_argument("--purchase-id", help="refund only this order (default: every paid, undelivered order)")
    s.add_argument("--change-home", help="constellation of the refund address (must be trusted by the desk and this wallet; "
                   "default: the wallet's home if the desk trusts it, else one the desk trusts)")
    s.add_argument("--allow-unsigned-desk", action="store_true", help="as for buy-stamps")
    s.add_argument("--require-signed-desk", action="store_true", help="as for buy-stamps")
    s = sub.add_parser("export-desk-evidence", help="write proof that desks were paid for stamp orders not delivered")
    s.set_defaults(fn=cmd_export_desk_evidence)
    s.add_argument("--out", required=True)
    s.add_argument("--purchase-id", help="only this order")
    s = sub.add_parser("verify-desk-evidence", help="check such a file against charter chains you agree to")
    s.set_defaults(fn=cmd_verify_desk_evidence)
    s.add_argument("file")
    s.add_argument("--registry", required=True, help="agreed charter registry JSON, {cid: chain}")
    s.add_argument("--signatures", help="the desk's answer, {purchase_id: [blind signatures]}")
    s = sub.add_parser("encrypt-keys", help="encrypt a plaintext keys.json"); s.set_defaults(fn=cmd_encrypt_keys)
    s = sub.add_parser("change-passphrase", help="re-encrypt keys.json under a new passphrase")
    s.set_defaults(fn=cmd_change_passphrase)
    s.add_argument("--new-passphrase-file", help="file with the new passphrase (else $SIGIL_WALLET_NEW_PASSPHRASE or prompt)")
    s = sub.add_parser("backup", help="archive the wallet directory"); s.set_defaults(fn=cmd_backup)
    s.add_argument("--out", required=True); s.add_argument("--allow-plaintext-keys", action="store_true")
    s = sub.add_parser("restore", help="unpack a backup into a new wallet directory (--wallet)")
    s.set_defaults(fn=cmd_restore); s.add_argument("archive")
    # Witness bonds (docs/design/BONDS.md).
    s = sub.add_parser("gossip", help="exchange charters and equivocation proofs with the witnesses")
    s.set_defaults(fn=cmd_gossip)
    s.add_argument("--scan", type=int, default=0, metavar="N",
                   help="first ask the witnesses about the sigils of the last N transitions we hold, for conflicting votes")
    s.add_argument("--out", help="write the proofs we hold to this file")
    s = sub.add_parser("bonds", help="verify the bonds a constellation's witnesses publish; print its bond cover")
    s.set_defaults(fn=cmd_bonds); s.add_argument("cid")
    s.add_argument("--min-unbond-days", type=int, default=90)
    s.add_argument("--shared-operators", metavar="FILE", help="JSON list of [cid, cid] pairs known to share operators")
    s.add_argument("--export-dir", metavar="DIR", help="write each verified bond as a file claim-bond reads")
    s.add_argument("--no-deep", action="store_true", help="skip deep confirmation of the bonds' history")
    s.add_argument("--now", type=int, help=argparse.SUPPRESS)
    s = sub.add_parser("claim-bond", help="spend a witness's bond with an equivocation proof and the auditors' signatures")
    s.set_defaults(fn=cmd_claim_bond)
    s.add_argument("--bond", required=True, metavar="FILE"); s.add_argument("--out", required=True, metavar="RECEIPT")
    g = s.add_mutually_exclusive_group(required=True)
    g.add_argument("--proof", metavar="FILE"); g.add_argument("--gossip", action="store_true")
    s.add_argument("--scan", type=int, default=0, metavar="N", help="with --gossip: ask about the last N transitions first")
    s.add_argument("--auditor", action="append", required=True, metavar="URL")
    s.add_argument("--payout", metavar="ADDRESS_FILE", help="where the claimer's share goes (default: a fresh address)")
    s = sub.add_parser("exposure", help="estimate exposure to each home against its verified bond cover (an estimate, not enforcement)")
    s.set_defaults(fn=cmd_exposure)
    s.add_argument("--cid", action="append", default=[], help="also report this constellation (repeatable)")
    s.add_argument("--values", metavar="FILE", help="JSON {asset: price} in one unit (default: every asset is worth 1)")
    s.add_argument("--max-home-exposure", action="append", default=[], metavar="CID=AMOUNT",
                   help="an explicit cap in the values' unit for this report (default: half the verified bond cover)")
    s.add_argument("--wallet-cap", action="append", default=[], metavar="CID:ASSET=AMOUNT",
                   help="set the wallet's own cap: `receive` and `issue` refuse beyond it (ASSET may be *)")
    s.add_argument("--clear-cap", action="append", default=[], metavar="CID", help="remove the wallet's caps at this home")
    s.add_argument("--emit-scenario", metavar="FILE", help="write a research/economics.py scenario with the verified bonds")
    s.add_argument("--max-concurrent-loss", type=int, default=0, help="with --emit-scenario: the operator's assumption")
    s.add_argument("--min-unbond-days", type=int, default=90)
    s.add_argument("--no-deep", action="store_true")
    s.add_argument("--now", type=int, help=argparse.SUPPRESS)
    return p


def _release_warnings() -> list:
    return sorted({m for w in _LOADED for m in w.release_warnings.values()})


def _stamp_alerts() -> dict:
    return {pk: a for w in _LOADED for pk, a in w.stamp_alerts.items()}


def main(argv=None, out=None) -> int:
    """Run one command. Returns 0 on success, 1 on error (message on stderr as JSON)."""
    out = out or sys.stdout
    _LOADED.clear()
    p = parser()
    args = p.parse_args(argv)
    if args.directory is None and args.cmd not in ("balance", "assets", "pending", "recover-payment",
                                                   "encrypt-keys", "change-passphrase", "backup", "restore",
                                                   "export-desk-evidence", "verify-desk-evidence"):
        p.error("--directory is required for this command")
    try:
        if args.cmd in STATE_CHANGING and wallet_store.exists(args.wallet):
            # Held for the whole command, released by the kernel if we die.
            with wallet_store.wallet_lock(args.wallet, args.lock_timeout):
                result = args.fn(args)
        else:
            result = args.fn(args)
    except (CliError, InvalidDossier, SealFailed, ValueError, OSError, wallet_store.WalletBusy) as e:
        for m in [a["message"] for a in _stamp_alerts().values()] + _release_warnings():
            print(f"warning: {m}", file=sys.stderr)
        print(json.dumps({"error": type(e).__name__, "message": str(e)}), file=sys.stderr)
        return 1
    alerts = _stamp_alerts()
    if alerts:
        # A pool that ran low or empty while sealing (recovery included) is told, not left to stall silently.
        if isinstance(result, dict):
            result = dict(result, stamp_warnings=sorted(alerts.values(), key=lambda a: a["witness"]))
        for a in alerts.values():
            print(f"warning: {a['message']}", file=sys.stderr)
    warnings = _release_warnings()
    if warnings:
        if isinstance(result, dict):
            result = dict(result, release_warnings=warnings)
        for m in warnings:
            print(f"warning: {m}", file=sys.stderr)
    print(json.dumps(result, sort_keys=True, indent=2), file=out)
    return 0


if __name__ == "__main__":
    sys.exit(main())
