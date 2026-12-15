"""The witness daemon: one witness, one durable store, served over HTTP.

    python -m sigil.witnessd keygen  --out key.json
    python -m sigil.witnessd genesis --name orion --keys k1.pub k2.pub k3.pub k4.pub --out registry.json \\
                                     [--committee m1.pub m2.pub m3.pub m4.pub --dead-man SECONDS]
    python -m sigil.witnessd run     --key key.json --registry registry.json --constellation <cid> \\
                                     --store data.db [--require-existing-store] [--host 127.0.0.1] [--port 7000] [--stamps] \\
                                     [--init-stamps] [--admin-token FILE] [--stamp-token FILE] [--desk-config FILE] \\
                                     [--adopt] [--rate-limit R] [--rate-burst B]
                                     [--tls-cert FILE --tls-key FILE | --insecure-http]
                                     [--admin-host H --admin-port P]
    python -m sigil.witnessd standby --key key.json --registry registry.json --constellation <cid> \\
                                     --store standby.db [--require-existing-store] [--host 127.0.0.1] [--port 7100] [--wait] \\
                                     [--admin-token FILE] [--members URL ...] [--probe-every S] \\
                                     [--rate-limit R] [--rate-burst B] [--ca-file FILE]
                                     [--tls-cert FILE --tls-key FILE | --insecure-http]
                                     [--admin-host H --admin-port P]

``keygen`` writes the private key (mode 0600) and its public key next to it
(``key.pub``). ``genesis`` builds charter version 0 from public keys and
writes a charter registry (docs/WIRE.md). ``run`` verifies the registry,
restores the witness from its store (or joins the constellation on first
start) and serves it until SIGTERM or SIGINT.

A fresh store joins charter version 0 directly. A later version is only ever
entered by ADOPT (SPEC §5.4), with the evidence of its predecessors: start a
new member with ``--adopt`` and it waits, voting on nothing, until an operator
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

from .charter import Registry, charter_body, constellation_id, successor_clause
from .crypto import KeyPair
from .ratelimit import DEFAULT_BURST, DEFAULT_RATE
from .server import StandbyServer, WitnessServer, _desk_advert, require_secure_exposure
from .stamps import StampMint
from .store import WitnessStore
from .succession import Standby, StandbyStore
from .witness import Witness


# ------------------------------------------------------------------- files

def _write_private(path: str, obj: dict) -> None:
    """Write JSON readable only by its owner, never briefly world-readable."""
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
    with os.fdopen(fd, "w") as f:
        json.dump(obj, f)
    os.chmod(path, 0o600)  # the file may have existed with looser permissions


def _write_new_private(path: str, obj: dict) -> None:
    """Create a key file exclusively so keygen cannot replace an identity."""
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
    with os.fdopen(fd, "w") as f:
        json.dump(obj, f)
        f.flush()
        os.fsync(f.fileno())


def _write_json(path: str, obj) -> None:
    tmp = path + ".tmp"
    with open(tmp, "w") as f:
        json.dump(obj, f, indent=1)
    os.replace(tmp, path)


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
        os.fsync(f.fileno())
    return kp


def load_key(path: str) -> KeyPair:
    with open(path) as f:
        data = json.load(f)
    kp = KeyPair(Ed25519PrivateKey.from_private_bytes(bytes.fromhex(data["seed"])))
    if data.get("pk", kp.pk) != kp.pk:
        raise ValueError(f"{path}: public key does not match seed")
    return kp


def read_pk(arg: str) -> str:
    """A public key given as hex, a ``.pub`` file or a key file."""
    if not os.path.exists(arg):
        bytes.fromhex(arg)
        return arg.lower()
    with open(arg) as f:
        text = f.read().strip()
    return json.loads(text)["pk"] if text.startswith("{") else text


def genesis(name: str, pks: list, committee: list | None = None, dead_man: int | None = None) -> tuple[str, dict]:
    """Charter version 0 of a new constellation: returns ``(cid, registry entry)``.

    ``committee`` (public keys) and ``dead_man`` (seconds) give it a successor
    committee (SPEC §5.5).
    """
    succ = successor_clause(committee, dead_man) if committee else None
    body = charter_body(name, 0, pks, None, succ)
    return constellation_id(body), [{"body": body, "sigs": {}}]


def load_registry(path: str) -> Registry:
    """Load a charter registry file, verifying every chain (invalid ones are fatal)."""
    with open(path) as f:
        chains = json.load(f)
    reg = Registry()
    for cid, chain in chains.items():
        reg.add_chain(cid, chain)
    return reg


def load_mint(path: str, bits: int = 2048, *, create: bool = True) -> StampMint:
    """The stamp-signing key, created on first use and kept across restarts.

    ``create=False`` requires the existing file. A new key after a restart
    would invalidate every stamp sold before it.
    """
    if not os.path.exists(path) and create:
        mint = StampMint(bits)
        _write_new_private(path, {k: format(v, "x") for k, v in mint.numbers().items()})
        return mint
    with open(path) as f:
        k = json.load(f)
    # Redeemed serials come back from the witness store.
    mint = StampMint.from_numbers(int(k["n"], 16), int(k["e"], 16), int(k["d"], 16))
    if min(mint.n, mint.e, mint._d) <= 1 or any(pow(pow(x, mint._d, mint.n), mint.e, mint.n) != x
                                                for x in (2, 3)):
        raise ValueError(f"{path}: stamp private exponent does not match public key")
    return mint


# --------------------------------------------------------------------- run

def load_admin_token(path: str | None) -> str | None:
    """The operator token for the rotation calls (``None``: rotation calls disabled)."""
    if path is None:
        return None
    with open(path) as f:
        token = f.read().strip()
    if not token:
        raise SystemExit(f"{path}: empty admin token")
    return token


def load_desk_config(path: str | None) -> dict | None:
    """The stamp-desk advertisement of ``--desk-config`` (``None`` without the flag).

    Exactly ``{url, pk, asset, amount, max_batch}`` in the shape clients accept
    (``server._desk_advert``): anything else would be ignored by every client, so it is refused here.
    """
    if path is None:
        return None
    with open(path) as f:
        cfg = json.load(f)
    if not isinstance(cfg, dict) or set(cfg) != {"url", "pk", "asset", "amount", "max_batch"} \
            or _desk_advert(cfg) != cfg:
        raise SystemExit(f"{path}: a desk config is {{url, pk, asset, amount, max_batch}}: an http(s) url, "
                         "string pk and asset, positive integer amount, max_batch in 1..1024")
    return cfg


def build_witness(key: str, registry: str, cid: str, store: str, stamps: bool = False,
                  adopt: bool = False, init_stamps: bool = False,
                  require_existing_store: bool = False) -> Witness:
    kp = load_key(key)
    reg = load_registry(registry)
    if cid not in reg:
        raise SystemExit(f"constellation {cid} is not in {registry}")
    store_existed = os.path.lexists(store)
    if require_existing_store and not os.path.exists(store):
        raise ValueError(f"{store}: --require-existing-store needs the original initialized witness store")
    witness_store = WitnessStore(store)
    state = witness_store.load()
    if require_existing_store and (state["pk"] is None or state["member"] is None):
        witness_store.close()
        raise ValueError(f"{store}: --require-existing-store needs a store with a joined witness identity")
    mint = None
    if stamps:
        key_path = store + ".stamps.json"
        pinned = state["stamp_key"]
        exists = os.path.exists(key_path)
        if not exists and pinned is None and state["stamps"]:
            raise SystemExit(f"{key_path}: redeemed stamps exist in {store}; restore the original stamp key")
        if not exists and (pinned is not None or ((store_existed or state["pk"] is not None) and not init_stamps)):
            raise SystemExit(f"{key_path}: missing stamp key for an existing store; restore the original key "
                             "(use --init-stamps only to enable stamps for the first time)")
        mint = load_mint(key_path, create=not exists and pinned is None)
        public = {k: format(v, "x") for k, v in mint.public.items()}
        if pinned is not None and pinned != public:
            raise SystemExit(f"{key_path}: stamp key differs from the key pinned in {store}")
    w = Witness(kp, reg, lambda: int(time.time()), stamp_mint=mint, store=witness_store)
    if w.cid is None and not adopt:
        # First start: join version 0. A later version must be entered by ADOPT,
        # which brings the predecessors' bindings; joining it bare could vote a
        # second transition for a sigil the constellation already consumed.
        chain = reg.chain(cid)
        if not any(kp.pk in c["body"]["witnesses"] for c in chain):
            raise SystemExit(f"{kp.pk[:12]} is not a member of {cid[:12]}")
        if len(chain) > 1:
            raise SystemExit(f"{cid[:12]} has rotated past version 0: a fresh store joins a later "
                             "version only by ADOPT (start with --adopt)")
        w.join(cid, 0)
    elif w.cid is not None and w.cid != cid:
        raise SystemExit(f"store {store} belongs to constellation {w.cid}, not {cid}")
    if stamps and pinned is None:
        witness_store.append([("stamp_key", "", public), ("format", "", 3)])
        w._store_format = 3
    return w


def build_standby(key: str, registry: str, cid: str, store: str, wait: bool = False,
                  require_existing_store: bool = False) -> Standby:
    """A successor-committee member (SPEC §5.5), restored from its store.

    A fresh store stands by for version 0 at once if the key is in version 0's
    committee and the constellation has not rotated; otherwise (or with ``wait``)
    it waits for ``/v0/standby`` with the handover of a later version.
    """
    kp = load_key(key)
    reg = load_registry(registry)
    if cid not in reg:
        raise SystemExit(f"constellation {cid} is not in {registry}")
    if require_existing_store and not os.path.exists(store):
        raise ValueError(f"{store}: --require-existing-store needs the original initialized standby store")
    standby_store = StandbyStore(store)
    if require_existing_store:
        state = standby_store.load()
        if state["pk"] is None or state["standby"] is None:
            standby_store.close()
            raise ValueError(f"{store}: --require-existing-store needs a store with a joined standby identity")
    m = Standby(kp, reg, lambda: int(time.time()), store=standby_store)
    if m.cid is None and not wait:
        chain = reg.chain(cid)
        succ = chain[0]["body"].get("successor")
        if succ is None or kp.pk not in succ["committee"]:
            raise SystemExit(f"{kp.pk[:12]} is not in the successor committee of {cid[:12]} version 0")
        if len(chain) > 1:
            raise SystemExit(f"{cid[:12]} has rotated past version 0: start with --wait for /v0/standby")
        m.enter(cid, 0, [])
    elif m.cid is not None and m.cid != cid:
        raise SystemExit(f"store {store} belongs to constellation {m.cid}, not {cid}")
    return m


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
            "admin_host": args.admin_host or "127.0.0.1", "admin_port": args.admin_port}


def _admin_note(server) -> str:
    return f" (operator calls on {server.admin_url})" if server.admin_url else ""


def standby(args) -> None:
    check_transport(args)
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


def _add_transport(p, standby: bool = False) -> None:
    p.add_argument("--tls-cert", metavar="FILE", help="PEM certificate chain: serve HTTPS (TLS 1.2 minimum)")
    p.add_argument("--tls-key", metavar="FILE", help="PEM private key of --tls-cert")
    p.add_argument("--insecure-http", action="store_true",
                   help="allow plain HTTP on a non-loopback address (only where TLS terminates in front of "
                        "this daemon); without it such a start is refused")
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

    sb = sub.add_parser("standby", help="serve a successor-committee member (SPEC 5.5)")
    sb.add_argument("--key", required=True)
    sb.add_argument("--registry", required=True)
    sb.add_argument("--constellation", required=True)
    sb.add_argument("--store", required=True)
    sb.add_argument("--require-existing-store", action="store_true",
                    help="restart only from an initialized standby store; refuse missing or unjoined state")
    sb.add_argument("--host", default="127.0.0.1")
    sb.add_argument("--port", type=int, default=7100)
    sb.add_argument("--admin-token", metavar="FILE",
                    help="file holding the operator token that authorises /v0/standby, /v0/succeed, /v0/probe")
    sb.add_argument("--wait", action="store_true",
                    help="on a fresh store, wait for /v0/standby into a later charter version")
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
                   help="restart only from an initialized witness store; refuse missing or empty state")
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
                   help="on a fresh store, do not join: wait for /v0/adopt into a later charter version")
    r.add_argument("--rate-limit", type=_rate, metavar="R", default=None,
                   help=f"requests per second per client (0: no limit; default {DEFAULT_RATE:g} on a "
                        "non-loopback host, none on loopback)")
    r.add_argument("--rate-burst", type=int, metavar="B", default=DEFAULT_BURST,
                   help=f"requests a client may burst above the rate (default {DEFAULT_BURST})")
    r.add_argument("--bonds", metavar="FILE",
                   help="signed bonds document served at GET /v0/bonds (re-read on every request; see bonds-sign)")
    _add_transport(r)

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
        cid, chain = genesis(args.name, [read_pk(a) for a in args.keys],
                             [read_pk(a) for a in args.committee] if args.committee else None, args.dead_man)
        reg = {}
        if os.path.exists(args.out):
            with open(args.out) as f:
                reg = json.load(f)
        reg[cid] = chain
        _write_json(args.out, reg)
        print(cid)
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
