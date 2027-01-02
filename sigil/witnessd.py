"""The witness daemon: one witness, one durable store, served over HTTP.

    python -m sigil.witnessd keygen  --out key.json
    python -m sigil.witnessd genesis --name orion --keys k1.pub k2.pub k3.pub k4.pub --out registry.json \\
                                     [--committee m1.pub m2.pub m3.pub m4.pub --dead-man SECONDS]
    python -m sigil.witnessd init-store --key key.json --registry registry.json --constellation <cid> \\
                                     --store data.db [--adopt] [--stamps]
    python -m sigil.witnessd init-store --standby --key key.json --registry registry.json --constellation <cid> \\
                                     --store standby.db [--wait]
    python -m sigil.witnessd run     --key key.json --registry registry.json --constellation <cid> \\
                                     --store data.db [--host 127.0.0.1] [--port 7000] [--stamps] \\
                                     [--init-stamps] [--admin-token FILE] [--stamp-token FILE] [--desk-config FILE] \\
                                     [--adopt] [--rate-limit R] [--rate-burst B]
                                     [--tls-cert FILE --tls-key FILE | --insecure-http]
                                     [--admin-host H --admin-port P] [--trusted-proxy CIDR ...]
    python -m sigil.witnessd standby --key key.json --registry registry.json --constellation <cid> \\
                                     --store standby.db [--host 127.0.0.1] [--port 7100] [--wait] \\
                                     [--admin-token FILE] [--members URL ...] [--probe-every S] \\
                                     [--rate-limit R] [--rate-burst B] [--ca-file FILE]
                                     [--tls-cert FILE --tls-key FILE | --insecure-http]
                                     [--admin-host H --admin-port P]

``init-store`` is the ONE-TIME step before a witness's (or standby's) first start: it creates its
store, writes the key, the join of charter version 0 and finally a marker binding the store to the key,
the constellation and the role. ``run`` and ``standby`` start only from a store carrying that marker
(or, for stores written before it existed, a joined identity) and refuse a missing, empty or foreign
store, because a witness that rejoins with no memory of its votes can equivocate. A key whose store is
lost must never be started again; recovery is rotation (docs/OPERATOR_TESTNET.md "Lost store").
``init-store`` is idempotent: it completes an interrupted run and does nothing on an initialised store.
``--require-existing-store`` is a deprecated no-op (that is now the default). A witness that joins by
ADOPT is initialised with ``init-store --adopt``; a standby that waits for a later version with
``init-store --standby --wait``.

``keygen`` writes the private key (mode 0600) and its public key next to it
(``key.pub``). ``genesis`` builds charter version 0 from public keys and
writes a charter registry (docs/WIRE.md). ``run`` verifies the registry,
restores the witness from its store and serves it until SIGTERM or SIGINT.

``init-store`` joins charter version 0 directly. A later version is only ever
entered by ADOPT (SPEC §5.4), with the evidence of its predecessors: initialise a
new member with ``init-store --adopt`` and it waits, voting on nothing, until an operator
sends ``/v0/adopt`` (``RemoteNetwork.rotate`` does). The rotation calls
(``/v0/freeze``, ``/v0/adopt``) need the token in ``--admin-token FILE``;
without it they are disabled.

Stamps are sold only through a payment gate (docs/design/PAID_STAMPS.md): ``/v0/sell_stamp``
is an operator call. ``--stamp-token FILE`` holds a second token that authorises it and nothing
else (the stamp desk's, ``python -m sigil.deskd``); ``--stamps`` needs it or ``--admin-token``.
``--desk-config FILE`` (JSON ``{url, pk, asset, amount, max_batch}``) is what ``/v0/info`` then
advertises as ``desk``.

A witness listening on a non-loopback ``--host`` limits each client to
``--rate-limit`` requests per second (default 20, bursts of ``--rate-burst``,
default 100; docs/WIRE.md "Admission control"); ``--rate-limit 0`` disables it.
On loopback there is no limit unless ``--rate-limit`` asks for one.

``standby`` serves a member of a successor committee (SPEC §5.5): it mirrors
bindings for clients, probes the version's members for heartbeats
(``--members``, every ``--probe-every`` seconds) and signs a successor when
asked cooperatively or once the dead-man period has passed (``/v0/standby``,
``/v0/succeed`` and ``/v0/probe`` need ``--admin-token``). A fresh store stands
by for version 0 at once; with ``--wait`` it waits for the handover of a later
version (docs/WIRE.md "Succession").

Transport security (docs/WIRE.md "Transport security"): ``--tls-cert`` and ``--tls-key`` make
the listener speak HTTPS (TLS 1.2 minimum). A non-loopback ``--host`` (or ``--admin-host``)
without TLS is refused unless ``--insecure-http`` says TLS terminates in front of the daemon.
``--admin-port`` opens a second listener, at ``--admin-host`` (default 127.0.0.1), that serves
the operator calls only; the main listener then refuses them even with a valid token (it needs
``--admin-token``). A standby probes ``https://`` members verifying them against ``--ca-file``
(default: system trust).

Every vote is made durable before it is sent (SPEC §5), so the daemon may be
killed at any moment, even with SIGKILL, and restarted on the same store.
"""

import argparse
import json
import math
import os
import signal
import sqlite3
import sys
import time

from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey

from . import configfiles
from .charter import Registry, charter_body, constellation_id, successor_clause
from .crypto import KeyPair
from .durability import fsync_fd, fsync_parent
from .encoding import decode_hex
from .ratelimit import DEFAULT_BURST, DEFAULT_RATE
from .server import StandbyServer, WitnessServer, _desk_advert, require_secure_exposure, tls_client_context
from .stamps import StampMint
from .store import WitnessStore
from .succession import Standby, StandbyStore
from .witness import Witness


# ------------------------------------------------------------------- files

def _write_private(path: str, obj: dict) -> None:
    """Write JSON readable only by its owner, never briefly world-readable (and durably)."""
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
    with os.fdopen(fd, "w") as f:
        json.dump(obj, f)
        f.flush()
        fsync_fd(f.fileno())
    os.chmod(path, 0o600)  # the file may have existed with looser permissions
    fsync_parent(path)


def _write_new_private(path: str, obj: dict) -> None:
    """Create a key file exclusively and atomically, so keygen cannot replace an identity.

    The bytes are flushed under a temporary name and linked to ``path`` only when complete (a crash
    leaves no file or the whole one, never an empty identity that blocks a retry); the directory is
    flushed afterwards. ``FileExistsError`` if ``path`` exists.
    """
    tmp = f"{path}.tmp-{os.getpid()}"
    if os.path.lexists(tmp):
        os.unlink(tmp)
    fd = os.open(tmp, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
    try:
        with os.fdopen(fd, "w") as f:
            json.dump(obj, f)
            f.flush()
            fsync_fd(f.fileno())
        os.link(tmp, path)  # fails if path exists: never replaces
    finally:
        os.unlink(tmp)
    fsync_parent(path)


def _write_json(path: str, obj) -> None:
    tmp = path + ".tmp"
    with open(tmp, "w") as f:
        json.dump(obj, f, indent=1)
        f.flush()
        fsync_fd(f.fileno())
    os.replace(tmp, path)
    fsync_parent(path)


def pub_path(key_path: str) -> str:
    return os.path.splitext(key_path)[0] + ".pub"


def generate_key(out: str) -> KeyPair:
    """Write a fresh Ed25519 key to ``out`` (0600) and its public key to ``*.pub``."""
    pub = pub_path(out)
    # Check the companion first, then use exclusive creation for both files.
    # A collision after writing the private file leaves it intact for recovery.
    if os.path.lexists(pub):
        raise FileExistsError(f"{pub}: already exists; refusing to replace a witness key")
    seed = os.urandom(32)
    kp = KeyPair(Ed25519PrivateKey.from_private_bytes(seed))
    _write_new_private(out, {"seed": seed.hex(), "pk": kp.pk})
    with open(pub, "x") as f:
        f.write(kp.pk + "\n")
        f.flush()
        fsync_fd(f.fileno())
    fsync_parent(pub)
    return kp


def load_key(path: str) -> KeyPair:
    seed, pk = configfiles.load(path, configfiles.parse_key)
    kp = KeyPair(Ed25519PrivateKey.from_private_bytes(seed))
    if pk is not None and pk != kp.pk:
        raise ValueError(f"{path}: public key does not match seed")
    return kp


def read_pk(arg: str) -> str:
    """A public key given as hex, a ``.pub`` file or a key file."""
    if not os.path.exists(arg):
        decode_hex(arg.lower(), 32)
        return arg.lower()
    return configfiles.load(arg, configfiles.parse_public_key)


def genesis(name: str, pks: list, committee: list | None = None, dead_man: int | None = None,
            evidence: bool = False) -> tuple[str, dict]:
    """Charter version 0 of a new constellation: returns ``(cid, registry entry)``.

    ``committee`` (public keys) and ``dead_man`` (seconds) give it a successor
    committee (SPEC §5.5). ``evidence`` declares that every member serves STATUS evidence
    (SPEC §3.7): only for members that all run a build that does.
    """
    succ = successor_clause(committee, dead_man) if committee else None
    body = charter_body(name, 0, pks, None, succ, None, True if evidence else None)
    return constellation_id(body), [{"body": body, "sigs": {}}]


def load_registry(path: str) -> Registry:
    """Load a charter registry file, verifying every chain (invalid ones are fatal)."""
    chains = configfiles.load(path, configfiles.parse_registry, cap=None)
    reg = Registry()
    for cid, chain in chains.items():
        reg.add_chain(cid, chain)
    return reg


def load_mint(path: str, bits: int = 2048, *, create: bool = True) -> StampMint:
    """The stamp-signing key, created by ``init-store --stamps`` and kept across restarts.

    ``create=False`` requires the existing file. A new key after a restart
    would invalidate every stamp sold before it.
    """
    if not os.path.exists(path) and create:
        mint = StampMint(bits)
        _write_new_private(path, {k: format(v, "x") for k, v in mint.numbers().items()})
        return mint
    # Redeemed serials come back from the witness store.
    mint = StampMint.from_numbers(*configfiles.load(path, configfiles.parse_stamp_key))
    if any(pow(pow(x, mint._d, mint.n), mint.e, mint.n) != x for x in (2, 3)):
        raise ValueError(f"{path}: stamp private exponent does not match public key")
    return mint


# --------------------------------------------------------------------- run

def load_admin_token(path: str | None) -> str | None:
    """The operator token for the rotation calls (``None``: rotation calls disabled)."""
    if path is None:
        return None
    try:
        return configfiles.load(path, configfiles.parse_token)
    except ValueError as e:
        raise SystemExit(str(e)) from None


def load_desk_config(path: str | None) -> dict | None:
    """The stamp-desk advertisement of ``--desk-config`` (``None`` without the flag).

    Exactly ``{url, pk, asset, amount, max_batch}`` in the shape clients accept
    (``server._desk_advert``): anything else would be ignored by every client, so it is refused here.
    """
    if path is None:
        return None
    try:
        cfg = configfiles.load(path, configfiles.strict_json)
    except ValueError as e:
        raise SystemExit(str(e)) from None
    if not isinstance(cfg, dict) or set(cfg) != {"url", "pk", "asset", "amount", "max_batch"} \
            or _desk_advert(cfg) != cfg:
        raise SystemExit(f"{path}: a desk config is {{url, pk, asset, amount, max_batch}}: an http(s) url, "
                         "string pk and asset, positive integer amount, max_batch in 1..1024")
    return cfg


NO_STORE_ADVICE = (
    "A witness that restarts with no memory of its votes can sign a second vote for a sigil it has "
    "already voted on, and f such witnesses double-spend. Start a witness for the FIRST time with "
    "`init-store` (once, never from a unit file's ExecStartPre or a container's start command). If this "
    "witness has served before, its store was lost or replaced: never start this key again; rotate it "
    "out (docs/OPERATOR_TESTNET.md \"Lost store\")")


def _refuse_store(store: str, why: str, advice: bool = False) -> SystemExit:
    return SystemExit(f"{store}: {why}" + (f". {NO_STORE_ADVICE}" if advice else ""))


def check_marker(store: str, state: dict, role: str, pk: str, cid: str) -> dict:
    """The ``init-store`` binding of ``store`` (``state`` is its loaded content), or a refusal.

    The marker names the role, the witness key and the constellation. A store written before
    markers existed counts as initialised when it holds a joined identity (``pk`` and a member
    or standby row): that is state a witness only has after it started. Anything else (no
    marker, no joined identity) never served, or lost what it held, and is refused.
    """
    marker = state.get("init")
    joined = state["member"] if role == "witness" else state["standby"]
    if marker is None:
        if state["pk"] != pk or joined is None:
            raise _refuse_store(store, f"not an initialised {role} store (no init marker, no joined identity)", True)
        return {"role": role, "pk": pk, "constellation": cid, "join": "legacy"}
    if not isinstance(marker, dict) or marker.get("role") != role:
        raise _refuse_store(store, f"store was initialised as a {marker.get('role') if isinstance(marker, dict) else '?'}, not a {role}")
    if marker.get("pk") != pk:
        raise _refuse_store(store, f"store belongs to witness key {str(marker.get('pk'))[:12]}, not {pk[:12]}")
    if marker.get("constellation") != cid:
        raise _refuse_store(store, f"store belongs to constellation {marker.get('constellation')}, not {cid}")
    return marker


def _open_state(store_cls, store: str, role: str):
    """Open an existing store and load it (never creates the file: a missing store is refused)."""
    if not os.path.lexists(store):
        raise _refuse_store(store, f"no {role} store exists here", True)
    s = store_cls(store)
    return s, s.load()


def init_store(key: str, registry: str, cid: str, store: str, *, role: str = "witness", adopt: bool = False,
               wait: bool = False, stamps: bool = False) -> dict:
    """Create the durable store of a witness or standby for its first start; idempotent.

    Everything the first start does is written here: the witness key, the join of charter version 0
    (a witness started for ADOPT, or a standby that waits, joins nothing) and, last, the ``init``
    marker. A crash anywhere before the marker leaves a store that ``run`` still refuses and that
    ``init-store`` completes when run again; once the marker is there ``init-store`` changes
    nothing. A store that belongs to another key, constellation or role, or whose marker says it
    joined differently, is refused: this command never repurposes a store.
    """
    kp = load_key(key)
    reg = load_registry(registry)
    if cid not in reg:
        raise SystemExit(f"constellation {cid} is not in {registry}")
    if role == "witness" and wait or role == "standby" and (adopt or stamps):
        raise SystemExit("--adopt and --stamps are for a witness store, --wait for a standby store")
    join = ("adopt" if adopt else "genesis") if role == "witness" else ("wait" if wait else "genesis")
    existed = os.path.lexists(store)
    # A new store is built under ``<store>.init-tmp`` and renamed into place once complete, so the store
    # path either does not exist or holds a finished store (a crash cannot leave a half-created file). A
    # leftover ``.init-tmp`` is an unfinished init and is discarded. An existing store path (older stores,
    # an interrupted older init) is completed in place.
    work = store if existed else store + ".init-tmp"
    if not existed:
        for suffix in ("", "-wal", "-shm"):
            if os.path.lexists(work + suffix):
                os.unlink(work + suffix)
    try:
        _init_store_at(kp, reg, cid, store, work, role, join, adopt, wait, stamps)
        if not existed:
            os.replace(work, store)
            fsync_parent(store)  # make the rename durable
    except BaseException:
        if not existed:
            for suffix in ("", "-wal", "-shm"):
                if os.path.lexists(work + suffix):
                    os.unlink(work + suffix)
        raise
    return {"store": store, "role": role, "pk": kp.pk, "constellation": cid, "join": join, "created": not existed}


def _init_store_at(kp, reg, cid: str, store: str, work: str, role: str, join: str, adopt: bool, wait: bool,
                   stamps: bool) -> None:
    """Initialise (or verify) the store file at ``work`` (named ``store`` in messages); the marker is last."""
    ws = (WitnessStore if role == "witness" else StandbyStore)(work)
    try:
        state = ws.load()
        marker = state.get("init")
        if marker is not None:
            check_marker(store, state, role, kp.pk, cid)
            if marker.get("join") != join:
                raise _refuse_store(store, f"store was initialised to join by {marker.get('join')!r}, not {join!r}")
            return
        joined = state["member"] if role == "witness" else (state["standby"] and
                                                            (state["standby"]["constellation"], 0))
        if state["pk"] not in (None, kp.pk):
            raise _refuse_store(store, f"store belongs to witness key {state['pk'][:12]}, not {kp.pk[:12]}")
        if role == "witness" and joined is not None and joined[0] != cid:
            raise _refuse_store(store, f"store belongs to constellation {joined[0]}, not {cid}")
        if role == "standby" and joined is not None and joined[0] != cid:
            raise _refuse_store(store, f"store belongs to constellation {joined[0]}, not {cid}")
        chain = reg.chain(cid)
        mint = None
        if role == "witness":
            if not adopt and joined is None:
                if not any(kp.pk in c["body"]["witnesses"] for c in chain):
                    raise SystemExit(f"{kp.pk[:12]} is not a member of {cid[:12]}")
                if len(chain) > 1:
                    raise SystemExit(f"{cid[:12]} has rotated past version 0: a fresh store joins a later "
                                     "version only by ADOPT (init-store --adopt)")
            if stamps:
                key_path = store + ".stamps.json"
                mint = load_mint(key_path, create=not os.path.exists(key_path))
            w = Witness(kp, reg, lambda: int(time.time()), stamp_mint=mint, store=ws)
            if w.cid is None and not adopt:
                w.join(cid, 0)
            if mint is not None and state["stamp_key"] is None:
                ws.append([("stamp_key", "", {k: format(v, "x") for k, v in mint.public.items()}), ("format", "", 3)])
        else:
            succ = chain[0]["body"].get("successor")
            m = Standby(kp, reg, lambda: int(time.time()), store=ws)
            if m.cid is None and not wait:
                if succ is None or kp.pk not in succ["committee"]:
                    raise SystemExit(f"{kp.pk[:12]} is not in the successor committee of {cid[:12]} version 0")
                if len(chain) > 1:
                    raise SystemExit(f"{cid[:12]} has rotated past version 0: init-store --wait, then /v0/standby")
                m.enter(cid, 0, [])
        ws.append([("init", "", {"role": role, "pk": kp.pk, "constellation": cid, "join": join})])
    finally:
        ws.close()


def build_witness(key: str, registry: str, cid: str, store: str, stamps: bool = False,
                  adopt: bool = False, init_stamps: bool = False,
                  require_existing_store: bool = False) -> Witness:
    """A witness restored from its initialised store; a missing or uninitialised store is refused.

    ``adopt`` and ``require_existing_store`` are accepted and ignored: whether a witness waits for
    ADOPT is decided by ``init-store --adopt`` (recorded in the store), and an existing store is
    now always required.
    """
    kp = load_key(key)
    reg = load_registry(registry)
    if cid not in reg:
        raise SystemExit(f"constellation {cid} is not in {registry}")
    witness_store, state = _open_state(WitnessStore, store, "witness")
    try:
        marker = check_marker(store, state, "witness", kp.pk, cid)
        if state["member"] is None and marker["join"] != "adopt":
            raise _refuse_store(store, "the store has no joined membership although it was not initialised for ADOPT", True)
        if state["member"] is not None and state["member"][0] != cid:
            raise SystemExit(f"store {store} belongs to constellation {state['member'][0]}, not {cid}")
    except BaseException:
        witness_store.close()
        raise
    mint = None
    if stamps:
        key_path = store + ".stamps.json"
        pinned = state["stamp_key"]
        exists = os.path.exists(key_path)
        if not exists and pinned is None and state["stamps"]:
            raise SystemExit(f"{key_path}: redeemed stamps exist in {store}; restore the original stamp key")
        if not exists and (pinned is not None or not init_stamps):
            raise SystemExit(f"{key_path}: missing stamp key for an existing store; restore the original key "
                             "(use --init-stamps only to enable stamps for the first time, or "
                             "`init-store --stamps` for a new witness)")
        mint = load_mint(key_path, create=not exists and pinned is None)
        public = {k: format(v, "x") for k, v in mint.public.items()}
        if pinned is not None and pinned != public:
            raise SystemExit(f"{key_path}: stamp key differs from the key pinned in {store}")
    w = Witness(kp, reg, lambda: int(time.time()), stamp_mint=mint, store=witness_store)
    if stamps and pinned is None:
        witness_store.append([("stamp_key", "", public), ("format", "", 3)])
        w._store_format = 3
    return w


def build_standby(key: str, registry: str, cid: str, store: str, wait: bool = False,
                  require_existing_store: bool = False) -> Standby:
    """A successor-committee member (SPEC §5.5), restored from its initialised store (a missing
    or uninitialised one is refused; ``init-store --standby`` creates it). ``wait`` and
    ``require_existing_store`` are accepted and ignored, as for ``build_witness``."""
    kp = load_key(key)
    reg = load_registry(registry)
    if cid not in reg:
        raise SystemExit(f"constellation {cid} is not in {registry}")
    standby_store, state = _open_state(StandbyStore, store, "standby")
    try:
        check_marker(store, state, "standby", kp.pk, cid)
        if state["standby"] is not None and state["standby"]["constellation"] != cid:
            raise SystemExit(f"store {store} belongs to constellation {state['standby']['constellation']}, not {cid}")
    except BaseException:
        standby_store.close()
        raise
    return Standby(kp, reg, lambda: int(time.time()), store=standby_store)


class _StopRequest:
    """A signal handler must not acquire the lock used by the waiting thread."""

    def __init__(self) -> None:
        self.requested = False

    def __call__(self, *_args) -> None:
        self.requested = True


def _install_stop_handler() -> _StopRequest:
    stop = _StopRequest()
    for sig in (signal.SIGTERM, signal.SIGINT):
        signal.signal(sig, stop)
    return stop


def _wait_for_stop(stop: _StopRequest) -> None:
    # A short poll lets the signal handler do only a plain assignment. Calling
    # Event.set() from a signal handler can deadlock if the signal interrupts
    # Event.wait() while it owns the same non-reentrant condition lock.
    while not stop.requested:
        time.sleep(0.1)


def check_transport(args) -> None:
    """Validate the TLS and admin-listener flags before anything else is opened."""
    if bool(args.tls_cert) != bool(args.tls_key):
        raise SystemExit("sigil.witnessd: --tls-cert and --tls-key go together")
    if args.admin_port is None and args.admin_host is not None:
        raise SystemExit("sigil.witnessd: --admin-host needs --admin-port")
    if args.admin_port is not None and args.admin_token is None:
        raise SystemExit("sigil.witnessd: --admin-port needs --admin-token (the operator calls are authorised by it)")
    listeners = [("--host", args.host)]
    if args.admin_port is not None:
        listeners.append(("--admin-host", args.admin_host or "127.0.0.1"))
    try:
        require_secure_exposure(listeners, bool(args.tls_cert), args.insecure_http)
    except ValueError as e:
        raise SystemExit(f"sigil.witnessd: {e}") from None


def _transport(args) -> dict:
    return {"tls_cert": args.tls_cert, "tls_key": args.tls_key,
            "admin_host": args.admin_host or "127.0.0.1", "admin_port": args.admin_port,
            "trusted_proxies": args.trusted_proxy}


def _admin_note(server) -> str:
    return f" (operator calls on {server.admin_url})" if server.admin_url else ""


def standby(args) -> None:
    check_transport(args)
    if args.ca_file is not None:
        tls_client_context(args.ca_file)  # read once, now: a bad bundle stops the start, not the first probe
    token = load_admin_token(args.admin_token)
    m = build_standby(args.key, args.registry, args.constellation, args.store, args.wait,
                      args.require_existing_store)
    server = StandbyServer(m, args.host, args.port, admin_token=token, members=args.members,
                           probe_every=args.probe_every, rate_limit=args.rate_limit,
                           rate_burst=args.rate_burst, cafile=args.ca_file, **_transport(args))
    stop = _install_stop_handler()
    server.start()
    where = f"{m.cid[:12]} v{m.version}" if m.cid else f"(awaiting STANDBY into {args.constellation[:12]})"
    print(f"standby {m.pk[:12]} for {where} listening on {server.url}{_admin_note(server)}", flush=True)
    _wait_for_stop(stop)
    server.stop()
    with server._lock:
        m.store.close()
    print("stopped", flush=True)


def run(args) -> None:
    check_transport(args)
    token = load_admin_token(args.admin_token)
    stamp_token = load_admin_token(args.stamp_token)
    desk = load_desk_config(args.desk_config)
    if args.stamps and token is None and stamp_token is None:
        raise SystemExit("--stamps needs an admin or stamp token: stamps are sold only through the desk")
    w = build_witness(args.key, args.registry, args.constellation, args.store, args.stamps, args.adopt,
                      args.init_stamps, args.require_existing_store)
    server = WitnessServer(w, args.host, args.port, admin_token=token, rate_limit=args.rate_limit,
                           rate_burst=args.rate_burst, stamp_token=stamp_token, desk=desk, bonds_file=args.bonds,
                           **_transport(args))
    stop = _install_stop_handler()
    server.start()
    if w.cid is None:
        print(f"witness {w.pk[:12]} awaiting ADOPT into {args.constellation[:12]} listening on {server.url}{_admin_note(server)}",
              flush=True)
    else:
        print(f"witness {w.pk[:12]} of {w.cid[:12]} v{w.version} listening on {server.url}{_admin_note(server)}", flush=True)
    _wait_for_stop(stop)
    print("stopping", flush=True)
    server.stop()
    print("http stopped", flush=True)
    with server._lock:  # wait for an in-flight call to finish its write
        w.store.close()
    print("stopped", flush=True)


def bonds_sign(args) -> dict:
    """``bonds-sign``: write the signed bonds document; its ``seq`` is one more than the file's."""
    import time

    from .bonds import build_document
    from .validate import Dossier
    kp = load_key(args.key)
    with open(args.dossier) as f:
        raw = json.load(f)
    dossier = Dossier.from_json(json.dumps(raw["dossier"] if "dossier" in raw else raw))
    refs = []
    for b in args.bond:
        tid, _, i = b.partition(":")
        refs.append({"tx": tid, "i": int(i)})
    seq = 1
    if os.path.exists(args.out):
        with open(args.out) as f:
            seq = int(json.load(f)["manifest"]["seq"]) + 1
    doc = build_document(kp, args.constellation, dossier, refs, seq=seq, issued=int(time.time()))
    _write_json(args.out, doc)
    return {"witness": kp.pk, "seq": seq, "bonds": len(refs), "out": args.out}


# --------------------------------------------------------------------- cli

def _rate(v: str) -> float:
    """A ``--rate-limit``: finite and at least 0 (0 disables the limit). A negative or non-finite
    value is refused, so a typo cannot silently turn admission control off."""
    try:
        r = float(v)
    except ValueError:
        r = math.nan
    if not math.isfinite(r) or r < 0:
        raise argparse.ArgumentTypeError(f"must be a finite number >= 0 (0 disables the limit), not {v!r}")
    return r


def _proxy_cidr(v: str) -> str:
    """A ``--trusted-proxy``: an IP network that is not every address."""
    from .ratelimit import TrustedProxies
    try:
        TrustedProxies([v])
    except ValueError as e:
        raise argparse.ArgumentTypeError(str(e)) from None
    return v


def _add_transport(p, standby: bool = False) -> None:
    p.add_argument("--tls-cert", metavar="FILE", help="PEM certificate chain: serve HTTPS (TLS 1.2 minimum)")
    p.add_argument("--tls-key", metavar="FILE", help="PEM private key of --tls-cert")
    p.add_argument("--insecure-http", action="store_true",
                   help="allow plain HTTP on a non-loopback address (only where TLS terminates in front of "
                        "this daemon); without it such a start is refused")
    p.add_argument("--trusted-proxy", metavar="CIDR", action="append", default=[], type=_proxy_cidr,
                   help="a reverse proxy (an IP network, repeatable) whose X-Forwarded-For names the client for "
                        "the rate limit; ignored from any other peer (docs/WIRE.md \"Admission control\")")
    p.add_argument("--admin-host", metavar="H", default=None,
                   help="address of the operator-only listener (default 127.0.0.1; with --admin-port)")
    p.add_argument("--admin-port", type=int, metavar="P", default=None,
                   help="serve the operator calls only on this second listener (0: any free port); the main "
                        "listener then refuses them")
    if standby:
        p.add_argument("--ca-file", metavar="FILE", help="CA bundle for probing https:// members (default: system trust)")


def main(argv=None) -> None:
    p = argparse.ArgumentParser(prog="python -m sigil.witnessd", description="Sigil witness daemon")
    sub = p.add_subparsers(dest="cmd", required=True)

    k = sub.add_parser("keygen", help="generate a witness key")
    k.add_argument("--out", required=True)

    g = sub.add_parser("genesis", help="create a constellation from witness public keys")
    g.add_argument("--name", required=True)
    g.add_argument("--keys", nargs="+", required=True, help="public keys: .pub files, key files or hex")
    g.add_argument("--out", required=True, help="registry file (merged into if it exists)")
    g.add_argument("--committee", nargs="+", help="successor committee public keys (SPEC 5.5)")
    g.add_argument("--dead-man", type=int, help="dead-man period in seconds (with --committee)")
    g.add_argument("--evidence", action="store_true",
                   help="declare that every member serves STATUS evidence (SPEC 3.7, 4 rule 3b); only if all do")

    sb = sub.add_parser("standby", help="serve a successor-committee member (SPEC 5.5)")
    sb.add_argument("--key", required=True)
    sb.add_argument("--registry", required=True)
    sb.add_argument("--constellation", required=True)
    sb.add_argument("--store", required=True)
    sb.add_argument("--require-existing-store", action="store_true",
                    help="deprecated no-op: an initialised store is now always required (see init-store)")
    sb.add_argument("--host", default="127.0.0.1")
    sb.add_argument("--port", type=int, default=7100)
    sb.add_argument("--admin-token", metavar="FILE",
                    help="file holding the operator token that authorises /v0/standby, /v0/succeed, /v0/probe")
    sb.add_argument("--wait", action="store_true",
                    help="deprecated no-op: whether a standby waits for /v0/standby is chosen by "
                         "`init-store --standby --wait` and kept in the store")
    sb.add_argument("--members", nargs="*", default=[], help="member URLs to probe for heartbeats")
    sb.add_argument("--probe-every", type=float, help="probe the members every this many seconds")
    sb.add_argument("--rate-limit", type=_rate, metavar="R", default=None,
                    help=f"requests per second per client (0: no limit; default {DEFAULT_RATE:g} on a "
                         "non-loopback host, none on loopback)")
    sb.add_argument("--rate-burst", type=int, metavar="B", default=DEFAULT_BURST,
                    help=f"requests a client may burst above the rate (default {DEFAULT_BURST})")
    _add_transport(sb, standby=True)

    r = sub.add_parser("run", help="serve a witness")
    r.add_argument("--key", required=True)
    r.add_argument("--registry", required=True)
    r.add_argument("--constellation", required=True)
    r.add_argument("--store", required=True)
    r.add_argument("--require-existing-store", action="store_true",
                   help="deprecated no-op: an initialised store is now always required (see init-store)")
    r.add_argument("--host", default="127.0.0.1")
    r.add_argument("--port", type=int, default=7000)
    r.add_argument("--stamps", action="store_true",
                   help="require a stamp with every spend (stamps are sold only through the desk: needs "
                        "--admin-token or --stamp-token)")
    r.add_argument("--init-stamps", action="store_true", help="enable stamps on an existing store for the first time")
    r.add_argument("--admin-token", metavar="FILE",
                   help="file holding the operator token that authorises /v0/freeze and /v0/adopt")
    r.add_argument("--stamp-token", metavar="FILE",
                   help="file holding a token that authorises /v0/sell_stamp and nothing else (the stamp desk's)")
    r.add_argument("--desk-config", metavar="FILE",
                   help="JSON {url, pk, asset, amount, max_batch}: the stamp desk /v0/info advertises (needs --stamps)")
    r.add_argument("--adopt", action="store_true",
                   help="deprecated no-op: whether a witness waits for /v0/adopt is chosen by "
                        "`init-store --adopt` and kept in the store")
    r.add_argument("--rate-limit", type=_rate, metavar="R", default=None,
                   help=f"requests per second per client (0: no limit; default {DEFAULT_RATE:g} on a "
                        "non-loopback host, none on loopback)")
    r.add_argument("--rate-burst", type=int, metavar="B", default=DEFAULT_BURST,
                   help=f"requests a client may burst above the rate (default {DEFAULT_BURST})")
    r.add_argument("--bonds", metavar="FILE",
                   help="signed bonds document served at GET /v0/bonds (re-read on every request; see bonds-sign)")
    _add_transport(r)

    it = sub.add_parser("init-store", help="create the store of a witness or standby for its first start (once)",
                        description="Create the durable store a witness (or, with --standby, a standby member) "
                                    "serves from, binding it to the key and constellation. Run it ONCE, by "
                                    "hand or by provisioning, before the first `run`/`standby`; never from a "
                                    "unit file or container start command. It refuses a store of another "
                                    "key, constellation or role, and does nothing on a store it already "
                                    "initialised, so a crash during it is retried by running it again.")
    it.add_argument("--key", required=True)
    it.add_argument("--registry", required=True)
    it.add_argument("--constellation", required=True)
    it.add_argument("--store", required=True)
    it.add_argument("--standby", action="store_true", help="a standby member's store (default: a witness's)")
    it.add_argument("--adopt", action="store_true",
                    help="witness joining a LATER charter version by rotation: join nothing now, wait for /v0/adopt")
    it.add_argument("--wait", action="store_true",
                    help="standby: stand by for nothing yet, wait for /v0/standby into a later charter version")
    it.add_argument("--stamps", action="store_true",
                    help="witness: also create and pin the stamp key (<store>.stamps.json) for `run --stamps`")

    bs = sub.add_parser("bonds-sign", help="sign the bonds document a witness serves (docs/design/BONDS.md 3)")
    bs.add_argument("--key", required=True)
    bs.add_argument("--constellation", required=True, help="the constellation this witness serves")
    bs.add_argument("--bond", action="append", required=True, metavar="TID:I", help="a bond parcel (repeatable)")
    bs.add_argument("--dossier", required=True, metavar="FILE", help="a dossier (or claim-bond bond file) holding their history")
    bs.add_argument("--out", required=True, help="bonds document (its seq is raised if it already exists)")

    args = p.parse_args(argv)
    if args.cmd == "run" and args.init_stamps and not args.stamps:
        p.error("--init-stamps requires --stamps")
    if args.cmd == "run" and args.desk_config and not args.stamps:
        p.error("--desk-config requires --stamps")
    if args.cmd == "keygen":
        try:
            print(generate_key(args.out).pk)
        except OSError as e:
            raise SystemExit(f"sigil.witnessd: {e}") from None
    elif args.cmd == "genesis":
        if bool(args.committee) != (args.dead_man is not None):
            raise SystemExit("--committee and --dead-man go together")
        try:
            cid, chain = genesis(args.name, [read_pk(a) for a in args.keys],
                                 [read_pk(a) for a in args.committee] if args.committee else None, args.dead_man,
                                 args.evidence)
        except (OSError, ValueError) as e:
            raise SystemExit(f"sigil.witnessd: {e}") from None
        reg = {}
        if os.path.exists(args.out):
            reg = configfiles.load(args.out, configfiles.parse_registry, cap=None)
        reg[cid] = chain
        _write_json(args.out, reg)
        print(cid)
    elif args.cmd == "init-store":
        try:
            print(json.dumps(init_store(args.key, args.registry, args.constellation, args.store,
                                        role="standby" if args.standby else "witness", adopt=args.adopt,
                                        wait=args.wait, stamps=args.stamps), sort_keys=True, separators=(",", ":")))
        except (OSError, ValueError, KeyError, TypeError, sqlite3.Error) as e:
            raise SystemExit(f"sigil.witnessd: {type(e).__name__}: {e}") from None
    elif args.cmd == "bonds-sign":
        try:
            print(json.dumps(bonds_sign(args)))
        except (OSError, ValueError, KeyError, TypeError) as e:
            raise SystemExit(f"sigil.witnessd: {type(e).__name__}: {e}") from None
    else:
        try:
            standby(args) if args.cmd == "standby" else run(args)
        except (OSError, ValueError, KeyError, TypeError, sqlite3.Error) as e:
            # One line naming the problem, as the Rust daemon prints, not a traceback.
            what = f"store {args.store}: " if isinstance(e, sqlite3.Error) else ""
            raise SystemExit(f"sigil.witnessd: {what}{type(e).__name__}: {e}") from None


if __name__ == "__main__":
    main(sys.argv[1:])
