"""Save and load a Wallet's state to a directory.

Layout of a wallet directory::

    keys.json     secret key seeds (pk -> hex seed), mode 0600
    state.json    name, home, deep_threshold, pledge_ttl, max_skew, trust policy,
                  holdings, pledged, pending transitions, issued addresses,
                  death proofs of aborted transitions (of coins held, and
                  of coins spent: "retained"), stamps, confirmed
    dossier.json  the wallet's dossier (Dossier.to_json)

BACK UP THE WALLET DIRECTORY. In Sigil there is no ledger to restore from:
the dossier *is* the money (the proof that your parcels exist) and the seeds
are what unlock it. Lose either and the funds are gone. Keep the directory
private: anyone with keys.json and dossier.json can spend your parcels.

Every file is written atomically (temp file + fsync + ``os.replace``), keys
before state, so a crash leaves either the old or the new version of each
file. Save after *every* operation that changes state, and in particular
before handing a payment to anyone (a pledge must never be forgotten).
"""

import json
import os
import re
import tempfile
from collections import defaultdict

from .crypto import KeyPair
from .network import Network
from .validate import Dossier
from .wallet import Wallet

KEYS, STATE, DOSSIER = "keys.json", "state.json", "dossier.json"


def _atomic_write(path: str, data: str, mode: int = 0o600, *, replace: bool = True) -> None:
    d = os.path.dirname(os.path.abspath(path))
    fd, tmp = tempfile.mkstemp(dir=d, prefix=".tmp-")
    try:
        with os.fdopen(fd, "w") as f:
            os.fchmod(f.fileno(), mode)
            f.write(data)
            f.flush()
            os.fsync(f.fileno())
        if replace:
            os.replace(tmp, path)
        else:
            os.link(tmp, path)  # publish the whole file only if the destination is still free
            os.unlink(tmp)
    except BaseException:
        try:
            os.unlink(tmp)
        except FileNotFoundError:
            pass
        raise


def exists(wallet_dir: str) -> bool:
    return os.path.exists(os.path.join(wallet_dir, STATE))


def _transaction_ids(state: dict, field: str) -> list[str]:
    tids = state.get(field, [])
    if (not isinstance(tids, list)
            or any(not isinstance(t, str) or not re.fullmatch(r"[0-9a-f]{64}", t) for t in tids)):
        raise ValueError(f"invalid {field} transaction IDs in wallet state")
    return tids


def _read_state(wallet_dir: str) -> dict:
    with open(os.path.join(wallet_dir, STATE)) as f:
        state = json.load(f)
    if not isinstance(state, dict):
        raise ValueError("invalid wallet state")
    return state


def pending_ids(wallet_dir: str, *, handoffs: bool = False) -> list[str]:
    """Read the IDs in the atomic state snapshot, including pre-pending wallets."""
    state = _read_state(wallet_dir)
    pending = state.get("pending", {})
    if not isinstance(pending, dict) or any(not re.fullmatch(r"[0-9a-f]{64}", tid) for tid in pending):
        raise ValueError("invalid pending transaction IDs in wallet state")
    if handoffs:
        return sorted(set(_transaction_ids(state, "completed")) & set(_transaction_ids(state, "outgoing_payments")))
    return sorted(pending)


def save(wallet: Wallet, wallet_dir: str) -> None:
    os.makedirs(wallet_dir, mode=0o700, exist_ok=True)
    missing = set(wallet.keys) - set(wallet.seeds)
    if missing:
        raise ValueError("wallet holds keys without stored seeds; they cannot be persisted")
    _atomic_write(os.path.join(wallet_dir, KEYS), json.dumps(wallet.seeds, sort_keys=True), 0o600)
    _atomic_write(os.path.join(wallet_dir, DOSSIER), wallet.dossier.to_json(), 0o600)
    state = {
        "version": 1,
        "name": wallet.name,
        "home": wallet.home,
        "deep_threshold": wallet.deep_threshold,
        "deep_after_succession": wallet.deep_after_succession,
        "pledge_ttl": wallet.pledge_ttl,
        "max_skew": wallet.max_skew,
        # The trust policy is a security decision: losing it on reload would
        # make the wallet accept money from any constellation a payer names.
        "trusted": sorted(wallet.policy.trusted) if wallet.policy.trusted is not None else None,
        "convicted": sorted(wallet.policy.convicted),
        "holdings": wallet.holdings,
        "pledged": {s: list(v) for s, v in wallet.pledged.items()},
        "pending": wallet.pending,
        "completed": wallet.completed,
        "outgoing_payments": sorted(wallet.outgoing_payments & (wallet.pending.keys() | set(wallet.completed))),
        "issued": sorted(wallet.issued),
        "kill_switches": sorted(wallet.kill_switches),
        "legacy_keys": sorted(wallet.legacy_keys),
        "spent": sorted(wallet.spent),
        "aborted": wallet.aborted,
        "retained": wallet.retained,
        "stamps": {pk: list(v) for pk, v in wallet.stamps.items() if v},
        "confirmed": sorted(list(c) for c in wallet._confirmed),
    }
    _atomic_write(os.path.join(wallet_dir, STATE), json.dumps(state, sort_keys=True), 0o600)


def load_for_recovery(wallet_dir: str, tid: str, connect) -> Wallet:
    """Load a completed CLI handoff locally; pending recovery needs the directory."""
    state = _read_state(wallet_dir)
    if (tid in _transaction_ids(state, "completed") and tid in _transaction_ids(state, "outgoing_payments")
            and "trusted" in state):
        # The explicit trust policy survives save/prune. A legacy wallet without it
        # derives its defaults from the configured directory and must still load that.
        return _restore(wallet_dir, Network(), state)
    return _restore(wallet_dir, connect(), state)


def load(wallet_dir: str, network) -> Wallet:
    return _restore(wallet_dir, network, _read_state(wallet_dir))


def _restore(wallet_dir: str, network, state: dict) -> Wallet:
    with open(os.path.join(wallet_dir, KEYS)) as f:
        seeds = json.load(f)
    with open(os.path.join(wallet_dir, DOSSIER)) as f:
        dossier = Dossier.from_json(f.read())
    if "trusted" not in state:
        # Wallets saved before the trust policy was persisted: fall back to
        # the default (home plus the configured constellations), never to "any".
        trusted = None
    elif state["trusted"] is None:
        raise ValueError("state.json has no trust policy; refusing to trust every constellation")
    else:
        trusted = set(state["trusted"])
    w = Wallet(state["name"], network, state["home"], deep_threshold=state["deep_threshold"],
               trusted=trusted, pledge_ttl=state.get("pledge_ttl", 600), max_skew=state.get("max_skew", 120),
               deep_after_succession=state.get("deep_after_succession", True))
    w.policy.convicted = set(state.get("convicted", []))
    for pk, seed in seeds.items():
        kp = KeyPair.from_seed(bytes.fromhex(seed))
        if kp.pk != pk:
            raise ValueError("keys.json is corrupt: seed does not match its public key")
        w.keys[pk], w.seeds[pk] = kp, seed
    w.dossier = dossier
    w.holdings = state["holdings"]
    # Pledges are (gen, tid, expires). Older wallets stored (gen, tid): those
    # authorisations carry no expiry, which current witnesses refuse to newly
    # bind, so expires=0 is safe (release still needs every witness's status).
    w.pledged = {s: tuple(v) if len(v) == 3 else (v[0], v[1], 0)
                 for s, v in state["pledged"].items()}
    w.pending = state.get("pending", {})
    w.completed = _transaction_ids(state, "completed")
    w.outgoing_payments = set(_transaction_ids(state, "outgoing_payments"))
    if "issued" in state:
        w.issued = set(state["issued"])
        w.legacy_keys = set(state.get("legacy_keys", []))
    else:
        # Older wallets did not record issued addresses: accept the ones we hold, and any
        # address given out before (one fresh key each): sig(pk) for a key no parcel uses yet.
        w.issued = {h["sigil"] for h in w.holdings.values()}
        used = set()

        def walk(x):
            if isinstance(x, str):
                used.add(x)
            elif isinstance(x, dict):
                for v in x.values():
                    walk(v)
            elif isinstance(x, list):
                for v in x:
                    walk(v)

        for tx in dossier.transitions.values():
            walk([o.get("lock") for o in tx["body"]["outputs"]])
        w.legacy_keys = set(w.keys) - used
    w.spent = set(state.get("spent", []))
    # Wallets saved before finalise pruned pledges still list those of consumed inputs.
    for s in w.spent:
        w.pledged.pop(s, None)
    w.kill_switches = set(state.get("kill_switches", []))
    w.aborted = state.get("aborted", {})
    # Absent before spent coins kept their death proofs: those proofs are gone.
    w.retained = state.get("retained", {})
    w.stamps = defaultdict(list, {pk: list(v) for pk, v in state["stamps"].items()})
    w._confirmed = {tuple(c) for c in state["confirmed"]}
    return w
