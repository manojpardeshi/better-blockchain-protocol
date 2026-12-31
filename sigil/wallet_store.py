"""Save and load a Wallet's state to a directory.

Layout of a wallet directory::

    keys.json     secret key seeds (pk -> hex seed), mode 0600; either plaintext or an
                  encrypted envelope (see KDF_LOG_N below)
    .lock         flock target serialising state-changing CLI commands (contents unused)
    state.json    name, home, deep_threshold, pledge_ttl, max_skew, trust policy,
                  holdings, pledged, pending transitions, issued addresses,
                  stamps, stamp_orders (purchases from a stamp desk, in flight or done), confirmed
    dossier.json  the wallet's dossier (Dossier.to_json)

BACK UP THE WALLET DIRECTORY. In Sigil there is no ledger to restore from:
the dossier *is* the money (the proof that your parcels exist) and the seeds
are what unlock it. Lose either and the funds are gone. Keep the directory
private: anyone with keys.json and dossier.json can spend your parcels.

Every file is written atomically (temp file + fsync + ``os.replace`` + a flush of the directory), keys
before state, so a crash leaves either the old or the new version of each
file. Save after *every* operation that changes state, and in particular
before handing a payment to anyone (a pledge must never be forgotten).
"""

import fcntl
import json
import os
import re
import tempfile
import time
from collections import OrderedDict, defaultdict

from cryptography.exceptions import InvalidTag
from cryptography.hazmat.primitives.ciphers.aead import ChaCha20Poly1305
from cryptography.hazmat.primitives.kdf.scrypt import Scrypt

from .crypto import KeyPair
from .durability import fsync_dir, fsync_fd
from .locks import keys_in
from .network import Network
from .validate import Dossier
from .wallet import Wallet

KEYS, STATE, DOSSIER = "keys.json", "state.json", "dossier.json"
LOCK = ".lock"

# Encrypted keys file (keys.json), envelope version 1::
#
#   {"v": 1, "kdf": "scrypt", "n": 131072, "r": 8, "p": 1, "salt": hex16,
#    "cipher": "chacha20poly1305", "pks": [public keys], "nonce": hex12, "ct": hex}
#
# The key is scrypt(passphrase, salt). ``ct`` is the ChaCha20-Poly1305 encryption of the
# JSON seeds ({pk: hex seed}); every other field except ``nonce`` (which the AEAD takes as
# its own input) is bound as associated data, so editing the KDF parameters, the salt or the
# public-key list makes decryption fail. ``pks`` is public and lets read-only commands
# know which keys the wallet holds without the passphrase.
KDF_LOG_N, KDF_R, KDF_P = 17, 8, 1   # 128 MiB, ~0.3 s; tests may lower KDF_LOG_N
_HEADER_FIELDS = ("v", "kdf", "n", "r", "p", "salt", "cipher", "pks")
_MAX_KDF_MEMORY = 1 << 30


class PassphraseError(ValueError):
    """Missing or wrong passphrase, or a keys file that fails authentication."""


class WalletBusy(RuntimeError):
    """Another state-changing command holds the wallet lock."""


class KeyStore:
    """Passphrase-derived key for one wallet's keys file (the passphrase itself is not kept)."""

    def __init__(self, salt: bytes, n: int, r: int, p: int, key: bytes):
        self.salt, self.n, self.r, self.p, self.key = salt, n, r, p, key
        self.written: dict | None = None   # seeds as last written/read, to skip identical rewrites

    @classmethod
    def new(cls, passphrase: str) -> "KeyStore":
        salt, n = os.urandom(16), 1 << KDF_LOG_N
        return cls(salt, n, KDF_R, KDF_P, _derive(passphrase, salt, n, KDF_R, KDF_P))


class _LockedKey:
    """Stands in for a key of an encrypted wallet opened without its passphrase (public key only)."""

    def __getattr__(self, name):
        raise PassphraseError("the wallet was opened without its passphrase and cannot sign")


def _derive(passphrase: str, salt: bytes, n: int, r: int, p: int) -> bytes:
    return Scrypt(salt=salt, length=32, n=n, r=r, p=p).derive(passphrase.encode())


def _aad(header: dict) -> bytes:
    return json.dumps({k: header[k] for k in _HEADER_FIELDS}, sort_keys=True, separators=(",", ":")).encode()


def seal_seeds(seeds: dict, ks: KeyStore) -> str:
    header = {"v": 1, "kdf": "scrypt", "n": ks.n, "r": ks.r, "p": ks.p, "salt": ks.salt.hex(),
              "cipher": "chacha20poly1305", "pks": sorted(seeds)}
    nonce = os.urandom(12)
    ct = ChaCha20Poly1305(ks.key).encrypt(nonce, json.dumps(seeds, sort_keys=True).encode(), _aad(header))
    return json.dumps({**header, "nonce": nonce.hex(), "ct": ct.hex()}, sort_keys=True)


def is_envelope(obj) -> bool:
    return isinstance(obj, dict) and "ct" in obj and "v" in obj


def open_seeds(obj: dict, passphrase: str | None) -> tuple[dict, KeyStore]:
    """Decrypt an envelope; raises PassphraseError on a wrong passphrase or any tampering."""
    try:
        if obj["v"] != 1 or obj["kdf"] != "scrypt" or obj["cipher"] != "chacha20poly1305":
            raise PassphraseError("unsupported keys file format")
        n, r, p = obj["n"], obj["r"], obj["p"]
        if (not all(type(x) is int for x in (n, r, p)) or n < 16 or n & (n - 1) or not 1 <= r <= 32
                or not 1 <= p <= 16 or 128 * n * r * p > _MAX_KDF_MEMORY or not isinstance(obj["pks"], list)):
            raise PassphraseError("keys file has invalid KDF parameters")
        salt, nonce, ct = bytes.fromhex(obj["salt"]), bytes.fromhex(obj["nonce"]), bytes.fromhex(obj["ct"])
        header = {k: obj[k] for k in _HEADER_FIELDS}
    except (KeyError, TypeError, ValueError) as e:
        if isinstance(e, PassphraseError):
            raise
        raise PassphraseError("keys file is malformed") from e
    if passphrase is None:
        raise PassphraseError("this wallet's keys are encrypted: a passphrase is required "
                              "(--passphrase-file, SIGIL_WALLET_PASSPHRASE, or a terminal prompt)")
    key = _derive(passphrase, salt, n, r, p)
    try:
        seeds = json.loads(ChaCha20Poly1305(key).decrypt(nonce, ct, _aad(header)))
    except InvalidTag as e:
        raise PassphraseError("wrong passphrase, or the keys file is corrupted or tampered with") from e
    if not isinstance(seeds, dict) or sorted(seeds) != header["pks"]:
        raise PassphraseError("keys file is inconsistent")
    ks = KeyStore(salt, n, r, p, key)
    ks.written = dict(seeds)
    return seeds, ks


def _read_keys(wallet_dir: str):
    with open(os.path.join(wallet_dir, KEYS)) as f:
        return json.load(f)


def keys_encrypted(wallet_dir: str) -> bool:
    return is_envelope(_read_keys(wallet_dir))


def encrypt_keys(wallet_dir: str, passphrase: str) -> int:
    """Migrate a plaintext keys file to an encrypted one; returns the number of keys.

    The new file is decrypted and compared before it replaces the old one."""
    obj = _read_keys(wallet_dir)
    if is_envelope(obj):
        raise ValueError("keys are already encrypted")
    for pk, seed in obj.items():
        if KeyPair.from_seed(bytes.fromhex(seed)).pk != pk:
            raise ValueError("keys.json is corrupt: seed does not match its public key")
    data = seal_seeds(obj, KeyStore.new(passphrase))
    if open_seeds(json.loads(data), passphrase)[0] != obj:
        raise ValueError("verification of the encrypted keys failed; wallet left unchanged")
    _atomic_write(os.path.join(wallet_dir, KEYS), data, 0o600)
    return len(obj)


def change_passphrase(wallet_dir: str, old: str | None, new: str) -> int:
    obj = _read_keys(wallet_dir)
    if not is_envelope(obj):
        raise ValueError("keys are not encrypted (use encrypt-keys)")
    seeds, _ = open_seeds(obj, old)
    data = seal_seeds(seeds, KeyStore.new(new))
    if open_seeds(json.loads(data), new)[0] != seeds:
        raise ValueError("verification of the re-encrypted keys failed; wallet left unchanged")
    _atomic_write(os.path.join(wallet_dir, KEYS), data, 0o600)
    return len(seeds)


class wallet_lock:
    """Exclusive advisory lock on a wallet directory, held as a context manager.

    ``flock`` on ``.lock``: the kernel drops it when the holder dies (even by SIGKILL), so a
    crash never leaves a stale lock. The file's existence means nothing. ``timeout`` seconds
    to wait for another holder (0 = fail at once)."""

    def __init__(self, wallet_dir: str, timeout: float = 0.0):
        self.path, self.timeout, self.fd = os.path.join(wallet_dir, LOCK), timeout, None

    def __enter__(self):
        fd = os.open(self.path, os.O_RDWR | os.O_CREAT, 0o600)
        deadline = time.monotonic() + self.timeout
        while True:
            try:
                fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
                break
            except OSError:
                if time.monotonic() >= deadline:
                    os.close(fd)
                    raise WalletBusy("another state-changing command is using this wallet "
                                     "(retry later or pass --lock-timeout SECONDS)") from None
                time.sleep(0.05)
        self.fd = fd
        return self

    def __exit__(self, *exc):
        os.close(self.fd)  # closing releases the flock
        self.fd = None


def _atomic_write(path: str, data, mode: int = 0o600, *, replace: bool = True) -> None:
    d = os.path.dirname(os.path.abspath(path))
    fd, tmp = tempfile.mkstemp(dir=d, prefix=".tmp-")
    try:
        with os.fdopen(fd, "wb" if isinstance(data, bytes) else "w") as f:
            os.fchmod(f.fileno(), mode)
            f.write(data)
            f.flush()
            fsync_fd(f.fileno())
        if replace:
            os.replace(tmp, path)
        else:
            os.link(tmp, path)  # publish the whole file only if the destination is still free
            os.unlink(tmp)
        fsync_dir(d)  # the new name (and the old one's removal) must survive a crash too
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
    if getattr(wallet, "_keys_unloaded", False):
        raise ValueError("wallet was loaded without its keys and cannot be saved")
    missing = set(wallet.keys) - set(wallet.seeds)
    if missing:
        raise ValueError("wallet holds keys without stored seeds; they cannot be persisted")
    ks = getattr(wallet, "_keystore", None)
    if ks is None:
        _atomic_write(os.path.join(wallet_dir, KEYS), json.dumps(wallet.seeds, sort_keys=True), 0o600)
    elif ks.written != wallet.seeds or not os.path.exists(os.path.join(wallet_dir, KEYS)):
        # Encrypted wallet: same salt and key, fresh nonce; seeds never reach disk in the clear.
        _atomic_write(os.path.join(wallet_dir, KEYS), seal_seeds(wallet.seeds, ks), 0o600)
        ks.written = dict(wallet.seeds)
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
        "released": wallet.released,
        "releasing": wallet.releasing,
        "unfinished": wallet.unfinished,
        "evidence_required": sorted(wallet.evidence_required),
        "stamps": {pk: list(v) for pk, v in wallet.stamps.items() if v},
        "stamp_orders": wallet.stamp_orders,
        "desk_fresh_seen": sorted(wallet.desk_fresh_seen),
        # What keys.json must hold (public keys only), and whether it was encrypted: a keys.json that
        # was swapped for a plaintext or a stale one is refused at load instead of trusted (WAL-5).
        "key_ids": sorted(wallet.keys),
        "keys_encrypted": getattr(wallet, "_keystore", None) is not None,
        "confirmed": sorted(list(c) for c in wallet._confirmed),
        # Equivocation proofs found (docs/design/BONDS.md 5.1) and the local exposure cap (6).
        "proofs": wallet.proofs,
        "max_exposure": wallet.max_exposure,
        "bond_seqs": wallet.bond_seqs,
    }
    _atomic_write(os.path.join(wallet_dir, STATE), json.dumps(state, sort_keys=True), 0o600)


def load_for_recovery(wallet_dir: str, tid: str, connect, passphrase: str | None = None) -> Wallet:
    """Load a completed CLI handoff locally; pending recovery needs the directory."""
    state = _read_state(wallet_dir)
    if (tid in _transaction_ids(state, "completed") and tid in _transaction_ids(state, "outgoing_payments")
            and "trusted" in state):
        # The explicit trust policy survives save/prune. A legacy wallet without it
        # derives its defaults from the configured directory and must still load that.
        return _restore(wallet_dir, Network(), state, passphrase)
    return _restore(wallet_dir, connect(), state, passphrase)


def load(wallet_dir: str, network, passphrase: str | None = None, *, keys: bool = True) -> Wallet:
    """Load a wallet. ``keys=False`` skips the seeds of an encrypted wallet (no passphrase
    needed): the result can be read but never saved."""
    return _restore(wallet_dir, network, _read_state(wallet_dir), passphrase, keys)


def _restore_released(raw) -> OrderedDict:
    """The released-authorisation record (``Wallet.released``); anything malformed is forgotten,
    which only means a lone report blocks again (the safe direction). JSON turns generations into strings."""
    out: OrderedDict = OrderedDict()
    if not isinstance(raw, dict):
        return out
    for s, gens in raw.items():
        if not isinstance(gens, dict):
            continue
        for g, tids in gens.items():
            if not isinstance(tids, dict) or not str(g).isdigit():
                continue
            for t, ch in tids.items():
                if isinstance(t, str) and isinstance(ch, str):
                    out.setdefault(s, {}).setdefault(int(g), {})[t] = ch
    return out


_PROGRESS = {"pledge": list, "version": int, "cert": dict, "receipts": dict, "standby_receipts": dict,
             "attempts": int, "next_try": int, "waiting": bool, "error": str, "since": (int, type(None))}


def _is_progress(p) -> bool:
    return isinstance(p, dict) and all(k in p and isinstance(p[k], t) for k, t in _PROGRESS.items())


def _restore(wallet_dir: str, network, state: dict, passphrase: str | None = None, keys: bool = True) -> Wallet:
    seeds = _read_keys(wallet_dir)
    if state.get("keys_encrypted") is True and not is_envelope(seeds):
        raise ValueError("keys.json is not encrypted, but this wallet's keys were: refusing to load it "
                         "(restore the encrypted keys.json from a backup)")
    keystore, unloaded, public_only = None, False, []
    if is_envelope(seeds):
        if keys:
            seeds, keystore = open_seeds(seeds, passphrase)
        else:
            public_only = [pk for pk in seeds.get("pks", []) if isinstance(pk, str)]
            seeds, unloaded = {}, True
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
    w._keystore, w._keys_unloaded = keystore, unloaded
    for pk in public_only:
        w.keys[pk] = _LockedKey()   # enough to count balances; any signing attempt fails
    w.dossier = dossier
    w.holdings = state["holdings"]
    key_ids = state.get("key_ids")
    if isinstance(key_ids, list):
        # A key the wallet recorded and no longer finds is only fatal if a parcel it holds is locked to it.
        needed = set()
        for h in w.holdings.values():
            needed |= keys_in(h["parcel"]["lock"])
        lost = (set(key_ids) & needed) - set(w.keys)
        if lost:
            raise ValueError(f"keys.json lacks {len(lost)} key(s) that parcels in this wallet are locked to "
                             f"(e.g. {sorted(lost)[0][:12]}): it is not this wallet's keys file, or a stale copy")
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
    w.released = _restore_released(state.get("released", {}))
    # Wallets saved before release progress have neither; anything malformed is forgotten, which only means
    # a release starts over.
    progress = state.get("releasing", {})
    w.releasing = {s: p for s, p in progress.items() if _is_progress(p)} if isinstance(progress, dict) else {}
    unfinished = state.get("unfinished", {})
    w.unfinished = OrderedDict(
        (t, r) for t, r in unfinished.items() if isinstance(r, dict) and {"header", "body"} <= set(r)
    ) if isinstance(unfinished, dict) else OrderedDict()
    er = state.get("evidence_required", [])   # a wallet saved before STATUS evidence has none
    w.evidence_required = {c for c in er if isinstance(c, str)} if isinstance(er, list) else set()
    w.stamps = defaultdict(list, {pk: list(v) for pk, v in state["stamps"].items()})
    orders = state.get("stamp_orders", {})   # wallets saved before the stamp desk have none
    if not isinstance(orders, dict):
        raise ValueError("invalid stamp_orders in wallet state")
    w.stamp_orders = orders
    seen = state.get("desk_fresh_seen", [])   # a wallet saved before desk challenges has none
    w.desk_fresh_seen = {k for k in seen if isinstance(k, str)} if isinstance(seen, list) else set()
    w._confirmed = {tuple(c) for c in state["confirmed"]}
    w.proofs = dict(state.get("proofs", {}))
    w.max_exposure = {h: dict(a) for h, a in state.get("max_exposure", {}).items()}
    w.bond_seqs = dict(state.get("bond_seqs", {}))
    return w
