"""Command-line wallet for a real Sigil network.

    python -m sigil.cli --wallet DIR --directory directory.json <command> ...

Commands (all print JSON on stdout):

    init --home CID [--name N] [--deep-threshold X]   create a wallet
    address [--home CID]                 a fresh receiving address (give it to a payer)
    issue NAME SUPPLY [--home CID] [--mint-cap N]
                                         create an asset and optional predeclared mint right
    mint ASSET AMOUNT                    spend part of the issuer's mint right
    balance [ASSET]                      saved balances (of one asset, or all; offline)
    assets                               saved assets held, with names (offline)
    pending [--handoffs]                 list pending IDs or completed CLI payments awaiting handoff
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

from . import locks, model, wallet_store
from .network import Network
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
    with open(path, encoding="utf-8") as f:
        return f.read().removesuffix("\n").removesuffix("\r")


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


def _load(args, *, recovery_tid: str | None = None, local: bool = False, keys: bool = True) -> Wallet:
    """Load the wallet. ``keys=False`` (read-only commands) never asks for the passphrase."""
    if not wallet_store.exists(args.wallet):
        raise CliError(f"no wallet at {args.wallet} (run init)")
    pw = _passphrase(args) if keys and wallet_store.keys_encrypted(args.wallet) else None
    if local:
        return wallet_store.load(args.wallet, Network(), pw, keys=keys)
    if recovery_tid is None:
        w = wallet_store.load(args.wallet, _network(args.directory), pw, keys=keys)
    else:
        w = wallet_store.load_for_recovery(args.wallet, recovery_tid, lambda: _network(args.directory), pw)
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


def cmd_issue(args):
    w = _load(args)
    if args.supply <= 0:
        raise CliError("supply must be positive")
    if args.mint_cap < 0:
        raise CliError("mint cap must be nonnegative")
    asset = w.issue(args.name, args.supply, args.home, mint_cap=args.mint_cap)
    wallet_store.save(w, args.wallet)
    return {"asset": asset, "name": args.name, "supply": args.supply, "mint_cap": args.mint_cap}


def cmd_mint(args):
    w = _load(args)
    if args.amount <= 0:
        raise CliError("amount must be positive")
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
    for tid in list(w.completed):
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


# --- buy-stamps (stamp desks: docs/design/PAID_STAMPS.md) --------------------------------------
def cmd_buy_stamps(args):
    """Pay each stamp-selling witness's desk (``sigil/stampdesk_client.py`` has the logic)."""
    from .stampdesk_client import buy_stamps
    if args.count <= 0:
        raise CliError("count must be positive")
    w = _load(args)
    save = lambda: wallet_store.save(w, args.wallet)  # noqa: E731
    return buy_stamps(w, save, args.cid, args.count, max_price=args.max_price, starter=args.starter,
                      exact=args.exact, change_home=args.change_home, resume_only=args.resume)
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


def cmd_receive(args):
    w = _load(args)
    try:
        with open(args.payment) as f:
            obj = json.load(f)
        dossier = Dossier.from_json(json.dumps(obj["dossier"]))
        refs = list(obj["refs"])
        ids = [model.parcel_id(r) for r in refs]
    except (ValueError, KeyError, TypeError) as e:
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


def _read_archive(path: str) -> dict:
    """Parse and verify a backup; returns {name: bytes}. Rejects anything unexpected."""
    try:
        with tarfile.open(path, mode="r:") as tar:
            members = tar.getmembers()
            data = {}
            for m in members:
                name = m.name
                if (not m.isfile() or name != os.path.basename(name) or name in ("", ".", "..")
                        or "\\" in name or name in data or _skip(name)):
                    raise CliError(f"unsafe or unexpected archive entry: {name!r}")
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
    except BaseException:
        shutil.rmtree(tmp, ignore_errors=True)
        raise
    return {"wallet": args.wallet, "files": sorted(data),
            "encrypted_keys": wallet_store.keys_encrypted(args.wallet), "warning": RESTORE_WARNING}


STATE_CHANGING = {"address", "issue", "mint", "pay", "recover-payment", "receive", "trust", "buy-stamps",
                  "encrypt-keys", "change-passphrase", "backup"}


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
    s = sub.add_parser("receive"); s.set_defaults(fn=cmd_receive)
    s.add_argument("payment"); s.add_argument("--deep", action="store_true")
    s = sub.add_parser("export-dossier"); s.set_defaults(fn=cmd_export_dossier)
    s = sub.add_parser("trust"); s.set_defaults(fn=cmd_trust); s.add_argument("cid")
    s = sub.add_parser("buy-stamps"); s.set_defaults(fn=cmd_buy_stamps)
    s.add_argument("cid"); s.add_argument("count", type=int)
    s.add_argument("--max-price", type=int, help="most to pay each desk in total (default: advertised price x count)")
    s.add_argument("--starter", action="store_true", help="take only the free starter allowance")
    s.add_argument("--exact", action="store_true", help="pay with a coin of exactly the price")
    s.add_argument("--change-home", help="constellation for the change output of the payment")
    s.add_argument("--resume", action="store_true", help="finish unfinished orders only; buy nothing new")
    s = sub.add_parser("encrypt-keys", help="encrypt a plaintext keys.json"); s.set_defaults(fn=cmd_encrypt_keys)
    s = sub.add_parser("change-passphrase", help="re-encrypt keys.json under a new passphrase")
    s.set_defaults(fn=cmd_change_passphrase)
    s.add_argument("--new-passphrase-file", help="file with the new passphrase (else $SIGIL_WALLET_NEW_PASSPHRASE or prompt)")
    s = sub.add_parser("backup", help="archive the wallet directory"); s.set_defaults(fn=cmd_backup)
    s.add_argument("--out", required=True); s.add_argument("--allow-plaintext-keys", action="store_true")
    s = sub.add_parser("restore", help="unpack a backup into a new wallet directory (--wallet)")
    s.set_defaults(fn=cmd_restore); s.add_argument("archive")
    return p


def main(argv=None, out=None) -> int:
    """Run one command. Returns 0 on success, 1 on error (message on stderr as JSON)."""
    out = out or sys.stdout
    p = parser()
    args = p.parse_args(argv)
    if args.directory is None and args.cmd not in ("balance", "assets", "pending", "recover-payment",
                                                   "encrypt-keys", "change-passphrase", "backup", "restore"):
        p.error("--directory is required for this command")
    try:
        if args.cmd in STATE_CHANGING and wallet_store.exists(args.wallet):
            # Held for the whole command, released by the kernel if we die.
            with wallet_store.wallet_lock(args.wallet, args.lock_timeout):
                result = args.fn(args)
        else:
            result = args.fn(args)
    except (CliError, InvalidDossier, SealFailed, ValueError, OSError, wallet_store.WalletBusy) as e:
        print(json.dumps({"error": type(e).__name__, "message": str(e)}), file=sys.stderr)
        return 1
    print(json.dumps(result, sort_keys=True, indent=2), file=out)
    return 0


if __name__ == "__main__":
    sys.exit(main())
