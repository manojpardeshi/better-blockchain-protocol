"""Wire protocol v0: witnesses over HTTP, and the clients that talk to them.

Every call is ``POST /v0/<method>`` with a JSON object body; every reply is
``{"ok": result}`` or ``{"error": "rejected" | "conflict" | "bad_request",
"message": str, "vote": vote | null}``. Big integers (blinded stamp values)
travel as hex strings so any JSON implementation can carry them. See
docs/WIRE.md.

``RemoteWitness`` has the same interface as ``Witness`` and ``RemoteNetwork``
the same as ``Network``, so wallets work unchanged against a real network.
Nothing a remote witness says is trusted: votes, seals and proofs are
verified exactly as they are in-process.

Rotation (SPEC §5.4) is exposed as ``POST /v0/freeze`` and ``POST /v0/adopt``.
Freezing is irreversible, so both are operator calls: they need
``Authorization: Bearer <admin token>`` and are disabled on a witness
started without one. ``RemoteNetwork.rotate`` drives a rotation over them.

Transport security (docs/WIRE.md "Transport security"): the servers take a TLS
certificate and key (HTTPS, TLS 1.2 minimum) and an optional second, operator-only
listener; the clients verify server certificates (system trust, or ``cafile``) and
have no option to skip that.
"""

import copy
import ipaddress
import hmac
import http.client
import json
import logging
import os
import secrets
import socket
import ssl
import threading
import urllib.parse
from http.server import ThreadingHTTPServer

from .advert import (FRESH_ADVERT_TTL, NONCE, check_advert, check_fresh, declares_fresh, sign_advert,
                     sign_fresh)
from . import configfiles, paging
from .charter import (Registry, charter_body, charter_hash, checkpoint_hash, quorum, serves_evidence,
                      successor_clause)
from .crypto import verify
from .encoding import ADMIN_DEPTH, MAX_DEPTH, is_hash, load_wire_json, portable
from .gossip import GossipStore
from .charter import faults
from .handover import preflight, report
from .httpframe import BodyError, StrictHandler
from .ratelimit import (DEFAULT_BURST, DEFAULT_RATE, IDLE_TIMEOUT, MAX_CLIENT_CONNECTIONS, MAX_CONNECTIONS,
                        STAMPLESS_CLIENT_BURST, STAMPLESS_CLIENT_RATE,
                        ConnectionLimiter, FORWARDED_HEADER, RateLimiter, TrustedProxies, client_key, is_loopback)
from .network import plan_checkpoint, settled_answers
from .stamps import parse_hex
from .witness import FEATURES, MAX_STATUS_AUTHS, Conflict, Rejected, Unsupported, Witness, cited_homes

MAX_BODY = 1 << 20
MAX_ADMIN_BODY = 256 << 20  # ADOPT carries every predecessor's evidence; read only once authorised
MAX_RESPONSE = 16 << 20   # largest gossip snapshot a client reads from one witness
# ``sell_stamp`` is an operator call too (docs/WIRE.md "Stamps are sold through a desk"): it is
# the only one a scoped ``stamp_token`` authorises, so the stamp desk never holds a token that
# can also freeze or adopt.
ADMIN_METHODS = ("freeze", "adopt", "settled", "handover_size", "sell_stamp", *paging.METHODS)
SCOPED_METHODS = ("sell_stamp",)
logger = logging.getLogger(__name__)
MAX_BONDS_FILE = 4 << 20  # GET /v0/bonds: the largest bonds document served or read (docs/design/BONDS.md 3.2)


# --------------------------------------------------------------------- TLS

def tls_server_context(cert: str, key: str) -> ssl.SSLContext:
    """A server-side context for ``cert`` (PEM chain) and ``key``: TLS 1.2 at the least.

    As the Rust witness (WIRE.md "Files", ``tests/tls_file_cases.json``): the chain's first
    certificate is the server's and has not expired; the key file holds exactly one unencrypted key.
    ``ValueError``, naming the file."""
    ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
    ctx.minimum_version = ssl.TLSVersion.TLSv1_2
    for path, check in ((cert, configfiles.check_server_certificates), (key, configfiles.check_server_key)):
        data = configfiles.read_file(path, configfiles.MAX_TLS_FILE)
        try:
            check(data)
        except ValueError as e:
            raise ValueError(f"{path}: {e}") from None

    def no_passphrase():   # unreachable after the check: never ask on the terminal
        raise ValueError(f"{key}: an encrypted private key is not supported")

    try:
        ctx.load_cert_chain(cert, key, password=no_passphrase)
    except ssl.SSLError as e:
        raise ValueError(f"{cert}, {key}: {e.reason or e}") from None
    return ctx


_client_contexts: dict = {}


def tls_client_context(cafile: str | None = None) -> ssl.SSLContext:
    """The context a client verifies servers with: certificate chain and hostname both checked.

    ``cafile`` is the path of a CA bundle or PEM text itself (it then replaces the system
    trust roots); ``None`` is system trust. There is no way to turn verification off. A bundle is
    read once per process, and its certificates that are not in date are left out (WIRE.md "Files");
    ``ValueError`` (naming the file) if it cannot be taken.
    """
    ctx = _client_contexts.get(cafile)
    if ctx is None:
        if cafile is None:
            ctx = ssl.create_default_context()
        else:
            path = None if "-----BEGIN" in cafile else cafile
            data = cafile.encode() if path is None else configfiles.read_file(path, configfiles.MAX_TLS_FILE)
            try:
                roots = configfiles.ca_certificates(data)
            except ValueError as e:
                raise ValueError(f"{path or 'CA bundle'}: {e}") from None
            ctx = ssl.create_default_context(cadata=roots)
        ctx.minimum_version = ssl.TLSVersion.TLSv1_2
        # The host name must be in a subjectAltName: the legacy fallback to the subject's common
        # name (a certificate with no SAN) is off, as it is in the Rust prober (rustls/webpki).
        ctx.hostname_checks_common_name = False
        # Python 3.13 changed two defaults of ssl.create_default_context(); fix both so that every
        # supported Python behaves alike (and like rustls): X.509 strict checks on, and a certificate
        # in the CA file is an anchor only if it is a root, never a lone leaf (no partial chains).
        ctx.verify_flags |= getattr(ssl, "VERIFY_X509_STRICT", 0)
        ctx.verify_flags &= ~getattr(ssl, "VERIFY_X509_PARTIAL_CHAIN", 0)
        _client_contexts[cafile] = ctx
    return ctx


def tls_server_name(host: str) -> str:
    """The name a client's TLS handshake verifies for URL host ``host`` (text, no brackets).

    One rule, the same in the Rust prober (``client::tls_server_name``), pinned by
    ``tests/tls_name_cases.json``:

    * **A-labels only.** A host with a non-ASCII character is refused. RFC 6125 / 9525 compare
      A-labels; mapping a U-label to one is IDNA, and the two stacks' tables differ (Python's built-in
      codec is IDNA 2003, which turns ``stra\u00dfe`` into ``strasse``), so a mapping would let one stack
      accept a name the other refuses. A Sigil URL is machine configuration: write ``xn--...``.
    * **One trailing dot is the root label** (RFC 1034 3.1) and is dropped, so ``good.example.`` is
      verified as ``good.example`` (what browsers do). Two dots, or a dot alone, are refused; a
      dotted-quad IPv4 with a trailing dot is refused rather than read as an address.
    * A certificate name with a trailing dot never matches (unchanged).

    Raises ``ValueError``."""
    if not host.isascii():
        raise ValueError(f"host is not ASCII (write internationalised names as xn-- A-labels): {host!r}")
    if host.endswith("."):
        host = host[:-1]
        if not host or host.endswith(".") or _is_ipv4(host):
            raise ValueError(f"malformed absolute host name: {host + '.'!r}")
    return host


def _is_ipv4(host: str) -> bool:
    try:
        ipaddress.IPv4Address(host)
        return True
    except ValueError:
        return False


def split_member_url(url: str):
    """``urlsplit`` of a witness, standby or desk URL, refusing every spelling on which parsers differ.

    The host a client connects to, the name its certificate must carry and the host a human reads in a
    directory file must be the same thing. So: ``http`` or ``https`` only; no user information (the
    ``http://good.example@evil.example`` family), no backslash, whitespace, control character, query or
    fragment; a bracketed IPv6 host without a zone id (``%``); a numeric port from 1 to 65535 or none.
    Raises ``ValueError``."""
    if not isinstance(url, str) or any(c <= " " or c == "\x7f" or c == "\\" for c in url):
        raise ValueError(f"not a plain http(s) URL: {url!r}")
    u = urllib.parse.urlsplit(url)
    if u.scheme not in ("http", "https") or not u.hostname or u.query or u.fragment or "?" in url or "#" in url:
        raise ValueError(f"not an http(s) URL: {url!r}")
    if "@" in u.netloc or "%" in u.netloc or u.netloc.endswith(":"):
        raise ValueError(f"URL with user information, a zone id or an empty port: {url!r}")
    tls_server_name(u.hostname)   # raises ValueError for a non-ASCII or malformed absolute host
    if u.port == 0:
        raise ValueError(f"URL with port 0: {url!r}")   # ``.port`` itself raises for 65536 and non-numbers
    return u


def require_secure_exposure(listeners: list, tls: bool, insecure_http: bool = False) -> None:
    """Refuse (``ValueError``) a non-loopback listener without TLS unless ``insecure_http``.

    ``listeners`` are ``(name, host)`` pairs, e.g. ``("--host", "0.0.0.0")``.
    """
    if tls or insecure_http:
        return
    for name, host in listeners:
        if not is_loopback(host):
            raise ValueError(f"{name} {host} is not a loopback address and TLS is not configured: refusing to "
                             "serve plain HTTP (give --tls-cert and --tls-key, or --insecure-http if TLS "
                             "terminates in front of this daemon)")


# ------------------------------------------------------------------ server

class _HTTPServer(ThreadingHTTPServer):
    """A threading HTTP server that refuses connections over its caps (closed unread).

    With ``tls`` (an ``ssl.SSLContext``) accepted connections are wrapped without handshaking;
    the handshake runs in the connection's own thread, under its idle timeout, so a client that
    stalls it holds neither the accept loop nor more than its share of the connection caps.
    """

    daemon_threads = True
    request_queue_size = 128  # the default of 5 drops bursts of connects (clients retry after 1 s)

    def __init__(self, addr, handler, conns: ConnectionLimiter, tls: ssl.SSLContext | None = None,
                 admin: bool = False, proxies: TrustedProxies | None = None):
        self._answered: set = set()
        self.conns = conns
        self.proxies = proxies or TrustedProxies()
        self.tls = tls
        self.is_admin = admin  # the operator-only listener
        super().__init__(addr, handler)

    def get_request(self):
        sock, addr = super().get_request()
        if self.tls is not None:
            sock = self.tls.wrap_socket(sock, server_side=True, do_handshake_on_connect=False)
        return sock, addr

    def process_request(self, request, client_address):
        key = client_key(client_address[0])
        if not self.conns.acquire(key, capped=not self.proxies.is_proxy(client_address[0])):
            self.shutdown_request(request)
            return
        try:
            super().process_request(request, client_address)
        except BaseException:
            self.conns.release(key)
            raise

    def process_request_thread(self, request, client_address):
        try:
            super().process_request_thread(request, client_address)
        finally:
            self.conns.release(client_key(client_address[0]), answered=request in self._answered)
            self._answered.discard(request)

    def answered(self, request, client_address) -> None:
        """A reply is about to be written on this connection (``ConnectionLimiter.answered``)."""
        if request not in self._answered and self.conns.answered(client_key(client_address[0])):
            self._answered.add(request)


class WitnessServer:
    """Serves one ``Witness`` over HTTP. Calls are serialised per witness.

    ``admin_token`` enables the operator calls (``freeze``, ``adopt``, ``settled``,
    ``sell_stamp``) for requests carrying ``Authorization: Bearer <admin_token>``.
    ``stamp_token`` authorises ``sell_stamp`` alone (the stamp desk's token, PAID_STAMPS.md); it
    never opens ``freeze`` or ``adopt``. ``desk`` is the advertisement ``/v0/info`` carries.

    ``rate_limit`` is the admission control of docs/WIRE.md: requests per
    second per client (``sigil.ratelimit``), with bursts of ``rate_burst``.
    ``None`` (the default) means ``DEFAULT_RATE`` on a non-loopback ``host``
    and no limit on loopback; ``0`` means no limit. Rotation calls are never
    limited (they are refused before their body is read without the token).

    ``tls_cert`` and ``tls_key`` (PEM files) make the listener speak HTTPS. ``admin_port``
    (with ``admin_host``) opens a second listener, with the same TLS settings, that serves the
    operator calls and ``GET /v0/info`` only; the main listener then refuses the operator calls
    even with a valid token (docs/WIRE.md "Transport security"). ``admin_port=0`` picks a free
    port; ``None`` keeps the operator calls on the main listener.
    """

    admin_methods = ADMIN_METHODS
    serves_bonds = True

    def __init__(self, witness: Witness, host: str = "127.0.0.1", port: int = 0, *,
                 admin_token: str | None = None, rate_limit: float | None = None,
                 rate_burst: int = DEFAULT_BURST, tls_cert: str | None = None, tls_key: str | None = None,
                 admin_host: str = "127.0.0.1", admin_port: int | None = None, bonds_file: str | None = None,
                 trusted_proxies=(),
                 stamp_token: str | None = None, desk: dict | None = None):
        if (tls_cert is None) != (tls_key is None):
            raise ValueError("tls_cert and tls_key go together")
        if admin_port is not None and admin_token is None:
            raise ValueError("an admin listener needs an admin token")
        self.bonds_file = bonds_file  # the signed bonds document served at GET /v0/bonds (re-read per request)
        self.witness = witness
        self.admin_token = admin_token
        self.stamp_token = stamp_token
        self.desk = desk
        tls = tls_server_context(tls_cert, tls_key) if tls_cert is not None else None
        if rate_limit is None:
            rate_limit = 0 if is_loopback(host) else DEFAULT_RATE
        self.limiter = RateLimiter(rate_limit, rate_burst) if rate_limit > 0 else None
        self.stampless_limiter = (RateLimiter(STAMPLESS_CLIENT_RATE, STAMPLESS_CLIENT_BURST)
                                  if self.limiter is not None else None)
        self.proxies = TrustedProxies(trusted_proxies)  # --trusted-proxy: whose X-Forwarded-For is believed
        self._caller = threading.local()   # the client of the unstamped seal request this thread serves
        self.staging = paging.Staging()    # the hand-over in pages being received (docs/WIRE.md)
        self.paged = paging.Slot()         # the FREEZE or SUCCEED snapshot being fetched in pages
        self._lock = threading.Lock()
        self._closing = threading.Event()
        # Gossip shares the witness's registry: a verified rotation learned
        # by gossip is immediately what the witness serves and checks against.
        self.gossip = GossipStore(witness.registry)
        server = self

        class Handler(StrictHandler):
            timeout = IDLE_TIMEOUT  # a silent or slow client is dropped, never waited on forever

            def log_message(self, *args):  # quiet
                pass

            def _admitted(self, method: str, body: bool) -> bool:
                """Charge the client one token; answer 429 if it has none left."""
                if server.limiter is None or method in server.admin_methods:
                    return True
                wait = server.limiter.admit(client_key(server.proxies.client(
                    self.client_address[0], self.headers.get_all(FORWARDED_HEADER, []))))
                if not wait:
                    return True
                if body:  # read (and drop) what was sent, so the client reliably gets the answer
                    try:
                        self.read_body(min(self.declared_length(), MAX_BODY))
                    except BodyError:
                        pass
                self._reply(429, {"error": "rejected", "message": "rate limited", "vote": None},
                            {"Retry-After": str(wait)})
                return False

            def _admitted_unstamped(self, req) -> bool:
                """A SPEND without a stamp that asks a stamped witness to verify a seal (SPEC §5.1 step 4b) is
                also charged to its client's much smaller budget for those, and the witness is told who asks
                (it charges the client again for work that ends in a refusal)."""
                server._caller.client = None
                if (server.stampless_limiter is None or getattr(server.witness, "stamps", None) is None
                        or not isinstance(req, dict) or req.get("stamp") is not None or req.get("seal") is None):
                    return True
                key = client_key(server.proxies.client(
                    self.client_address[0], self.headers.get_all(FORWARDED_HEADER, [])))
                wait = server.stampless_limiter.admit(key)
                if not wait:
                    server._caller.client = key
                    return True
                self._reply(429, {"error": "rejected", "message": "rate limited", "vote": None},
                            {"Retry-After": str(wait)})
                return False

            def handle(self):
                if isinstance(self.connection, ssl.SSLSocket):
                    try:  # under the idle timeout set by setup()
                        self.connection.do_handshake()
                    except (OSError, ssl.SSLError):  # includes timeouts and non-TLS clients
                        return
                super().handle()

            def do_GET(self):
                path = self.path.split("?", 1)[0]  # a query is ignored, as by the Rust witness
                if not self._admitted(path.removeprefix("/v0/"), False):
                    return
                if self.server.is_admin and path != "/v0/info":
                    return self._reply(404, {"error": "bad_request", "message": "unknown path", "vote": None})
                if path == "/v0/info":
                    query = self.path.partition("?")[2].split("&")      # taken as sent: no percent-decoding
                    nonce = next((q[6:] for q in query if q.startswith("nonce=")), None)
                    return self._reply(200, {"ok": server.info(nonce) if nonce is not None else server.info()})
                if path == "/v0/charters":
                    reg = server.witness.registry
                    return self._reply(200, {"ok": {cid: reg.chain(cid) for cid in reg.ids()}})
                cid = path.removeprefix("/v0/charters/")
                if path.startswith("/v0/charters/") and cid and "/" not in cid:
                    # One constellation's chain ([] if unknown): what a client needs, however
                    # many other chains gossip has handed this witness. One path segment.
                    return self._reply(200, {"ok": server.witness.registry.chain(urllib.parse.unquote(cid))})
                if path == "/v0/bonds" and server.serves_bonds:
                    return self._reply_bytes(200, server.bonds_reply())
                if path == "/v0/proofs":
                    with server._lock:
                        snap = {"proofs": list(server.gossip.proofs.values()),
                                "forks": list(server.gossip.forks.values())}
                    return self._reply(200, {"ok": snap})
                self._reply(404, {"error": "bad_request", "message": "unknown path", "vote": None})

            def do_POST(self):
                if not self._admitted(self.path.removeprefix("/v0/"), True):
                    return
                try:
                    method = self.path.removeprefix("/v0/")
                    admin = method in server.admin_methods
                    if server.admin_listener is not None and admin != self.server.is_admin:
                        if admin:  # an operator call on the public listener, token or not
                            raise Rejected("operator calls are served on the admin listener only")
                        return self._reply(404, {"error": "bad_request", "message": "unknown path",
                                                 "vote": None})
                    if not self.path.startswith("/v0/") or not method or (not admin and "/" in method):
                        if not server.get_resource(self.path):
                            return self._reply(404, {"error": "bad_request", "message": "unknown path",
                                                     "vote": None})
                    if server.get_resource(self.path):
                        return self._reply(405, {"error": "bad_request", "message": "method not allowed",
                                                 "vote": None}, {"Allow": "GET"})
                    if admin:  # before reading the (large) body
                        server.check_admin(self.headers.get("Authorization"), method)
                    # sell_stamp carries one number: even authorised, it is never read at admin size.
                    big = admin and method not in SCOPED_METHODS
                    n = self.declared_length()
                    if n > (paging.BODY_LIMITS.get(method, MAX_ADMIN_BODY) if big else MAX_BODY):
                        raise ValueError("body too large")
                    try:
                        body = load_wire_json(self.read_body(n, patient=big) or b"{}")
                    except RecursionError:
                        raise ValueError("invalid JSON: nesting too deep") from None
                    if not isinstance(body, dict):
                        raise ValueError("body must be an object")
                    # Only what the Rust witness can represent too (WIRE.md "Portable JSON"):
                    # neither kind ever stores what the other could not read in a handover.
                    if not portable(body, ADMIN_DEPTH if big else MAX_DEPTH):
                        raise ValueError("invalid JSON: not portable (WIRE.md)")
                    if method == "spend" and not self._admitted_unstamped(body.get("request")):
                        return
                    result = server.dispatch(method, body)
                    self._reply(200, {"ok": result})
                except Conflict as e:
                    self._reply(409, {"error": "conflict", "message": str(e), "vote": e.vote})
                except Rejected as e:
                    self._reply(403, {"error": "rejected", "message": str(e), "vote": None})
                except (ValueError, KeyError, TypeError, AttributeError) as e:
                    self._reply(400, {"error": "bad_request", "message": str(e), "vote": None})
                except Exception:  # never drop a connection without an answer
                    self._reply(500, {"error": "internal", "message": "internal error", "vote": None})

            def _reply(self, code, obj, headers=None):
                self._reply_bytes(code, json.dumps(obj).encode(), headers)

            def _reply_bytes(self, code, data, headers=None):
                self.send_response(code)
                self.send_header("Content-Type", "application/json")
                self.send_header("Content-Length", str(len(data)))
                for k, v in (headers or {}).items():
                    self.send_header(k, v)
                self.end_headers()
                try:
                    self.wfile.write(data)
                except OSError:  # the client hung up (e.g. it stopped reading at its reply cap)
                    pass

        conns = ConnectionLimiter(MAX_CONNECTIONS, MAX_CLIENT_CONNECTIONS if self.limiter is not None else None)
        self.httpd = _HTTPServer((host, port), Handler, conns, tls, proxies=self.proxies)
        self.admin_listener = None
        if admin_port is not None:
            try:
                self.admin_listener = _HTTPServer((admin_host, admin_port), Handler,
                                                  ConnectionLimiter(MAX_CONNECTIONS, None), tls, admin=True)
            except BaseException:
                self.httpd.server_close()
                raise
        self._thread = None
        self._admin_thread = None

    @property
    def url(self) -> str:
        host, port = self.httpd.server_address[:2]
        return f"{'https' if self.httpd.tls is not None else 'http'}://{host}:{port}"

    @property
    def admin_url(self) -> str | None:
        if self.admin_listener is None:
            return None
        host, port = self.admin_listener.server_address[:2]
        return f"{'https' if self.admin_listener.tls is not None else 'http'}://{host}:{port}"

    def get_resource(self, path: str) -> bool:
        """Is ``path`` one this server answers to GET only (so a POST to it is a 405)?"""
        if path in ("/v0/info", "/v0/charters", "/v0/proofs") or (path == "/v0/bonds" and self.serves_bonds):
            return True
        cid = path.removeprefix("/v0/charters/")
        return path.startswith("/v0/charters/") and bool(cid) and "/" not in cid

    def info(self, nonce: str | None = None) -> dict:
        w = self.witness
        stamps = _pub_out(w.stamps.public) if w.stamps is not None else None
        # The advertisement is signed afresh on every call (docs/WIRE.md "Stamp desk", sigil/advert.py).
        # (the normalised form a client reads: ``_desk_advert``).
        desk = _desk_advert(self.desk)
        auth = (sign_advert(w.kp, w.cid, w.version, stamps, desk, int(w.clock()), FRESH_ADVERT_TTL)
                if desk is not None else None)
        out = {"pk": w.pk, "constellation": w.cid, "version": w.version, "frozen": w.frozen,
               "stamps": stamps, "features": FEATURES, "desk": self.desk, "desk_auth": auth}
        if auth is not None and nonce is not None and NONCE.fullmatch(nonce):   # a buyer's challenge
            out["desk_fresh"] = sign_fresh(w.kp, w.cid, w.version, stamps, desk, auth, nonce)
        return out

    def bonds_reply(self) -> bytes:
        """The body of ``GET /v0/bonds``: ``{"ok": <the bonds file>}``, byte for byte as the file
        holds it (surrounding whitespace trimmed), or ``{"ok": null}`` if there is no usable file
        (none set, missing, over ``MAX_BONDS_FILE``, or not JSON). The witness neither parses nor
        trusts the document: whoever reads it verifies it (docs/design/BONDS.md 3.2)."""
        try:
            with open(self.bonds_file, "rb") as f:
                raw = f.read(MAX_BONDS_FILE + 1).strip(b" \t\n\r\x0c")
            # UTF-8, portable JSON at most 64 deep: what the Rust witness serves, byte for byte.
            doc = load_wire_json(raw) if len(raw) <= MAX_BONDS_FILE else None
            if isinstance(doc, dict) and portable(doc, 64):
                return b'{"ok":' + raw + b"}"
        except (OSError, TypeError, ValueError, RecursionError):
            pass
        return b'{"ok":null}'

    def check_admin(self, header, method: str = "") -> None:
        """Refuse an operator call unless it carries a token that authorises ``method``.

        The admin token authorises every operator call; the stamp token only ``sell_stamp``.
        """
        tokens = [self.admin_token]
        if method in SCOPED_METHODS:
            tokens.append(self.stamp_token)
        tokens = [t for t in tokens if t is not None]
        if not tokens:
            raise Rejected("admin calls are disabled on this witness (no admin token)")
        got = header.encode() if isinstance(header, str) else b""
        ok = False
        for t in tokens:  # every token is compared, whatever the first said
            ok |= hmac.compare_digest(got, f"Bearer {t}".encode())
        if not ok:
            raise Rejected("bad admin token")

    def dispatch(self, method: str, body: dict):
        w = self.witness
        with self._lock:
            # SIGTERM may leave handlers queued on this lock. Only the call that
            # already owns it may finish; later calls must not delay store close
            # or reach the store after it has closed.
            if self._closing.is_set():
                raise Rejected("server stopping")
            if method in ADMIN_METHODS:
                return self._admin(method, body)
            if method == "spend":
                client = getattr(self._caller, "client", None)
                if client is None:
                    return w.spend(body["request"])
                w.stampless_client = client
                try:
                    return w.spend(body["request"])
                finally:
                    w.stampless_client = None
            if method == "release":
                return w.release(body["sigil"], body["proof"])
            if method == "unheld":
                return w.unheld(body["request"])
            if method == "expire":
                return w.expire(body["sigil"], body["certificate"])
            if method == "receipt":
                return w.receipt(body["sigil"], body["certificate"])
            if method == "status":
                # Without ``gen`` exactly the call of before (a witness object that takes none still serves).
                if body.get("gen") is None:
                    return w.status(body["sigil"])
                return w.status(body["sigil"], body["gen"])
            if method == "settle":
                return w.settle(body["settlement"])
            if method == "heartbeat":
                return w.heartbeat(body["challenge"])
            if method == "gossip":
                out = self.gossip.merge(body)
                w.remember_charters()  # a restart must not forget a version learned here
                return out
        raise ValueError(f"unknown method '{method}'")

    def _admin(self, method: str, body: dict):
        """Operator calls (the caller holds the lock and has checked the token)."""
        w = self.witness
        if method == "sell_stamp":
            return format(w.sell_stamp(parse_hex(body["blinded"])), "x")
        if method == "freeze":
            target = _page_bytes(body)
            sig, snapshot = w.freeze(body["charter"], body.get("checkpoint"))
            return self._snapshot_reply(w, body["charter"], sig, snapshot, target)
        if method in paging.METHODS:
            return self._paged(w, method, body)
        if method == "settled":
            return w.settled_records()
        if method == "handover_size":
            return w.handover_size(body.get("checkpoint"))
        # adopt: once, on a witness that has not joined any charter version.
        cid, version, snapshots = body["constellation"], body["version"], body["snapshots"]
        if not isinstance(snapshots, list):
            raise ValueError("snapshots must be a list")
        if w.cid is not None:
            if _is_int(version) and (w.cid, w.version) == (cid, version):
                return {"constellation": w.cid, "version": w.version}  # a retried ADOPT
            raise Rejected("already a member of a charter version: ADOPT runs once, on a fresh witness")
        w.adopt(cid, version, snapshots, body.get("checkpoint"))
        return {"constellation": w.cid, "version": w.version}

    # ------------------------------------------------------- hand-over in pages (docs/WIRE.md)

    def _snapshot_reply(self, member, charter, sig: str, snapshot: dict, target: int | None) -> dict:
        """The answer of FREEZE or SUCCEED: ``{sig, snapshot}``, or, if the caller takes pages and the
        snapshot is larger than one, ``{sig, capture, pages}``. The pages are cut now and held; they are
        given out only while the member's state is what it was when they were cut."""
        cut = None if target is None else paging.capture(charter_hash(charter), snapshot, target)
        if cut is None:
            return {"sig": sig, "snapshot": snapshot}
        name, pages = cut
        self.paged.put({"id": name, "rev": member.rev, "pages": pages}, sum(map(len, pages)))
        return {"sig": sig, "capture": name, "pages": len(pages)}

    def _paged(self, member, method: str, body: dict):
        """``snapshot_page`` and ``handover_begin``/``_page``/``_commit`` (the caller holds the lock and has
        checked the token)."""
        if method == "snapshot_page":
            name, index = body["capture"], body["index"]
            held = self.paged.get()
            if held is not None and held["rev"] != member.rev:
                self.paged.clear()      # something was stored since: a page would not show it
                held = None
            if held is None or held["id"] != name:
                raise Rejected("that snapshot is not held any more: ask for it again")
            if not (_is_int(index) and 0 <= index < len(held["pages"])):
                raise ValueError("index must be the number of a page of the snapshot")
            return {"capture": name, "index": index, "page": json.loads(held["pages"][index])}
        if method == "handover_page":
            return self.staging.page(body)
        if method == "handover_begin":
            cid, version = body["constellation"], body["version"]
            if not (is_hash(cid) and _is_int(version)):
                raise ValueError("constellation or version malformed")
            if self._joined(member, cid, version):
                return {"adopted": True, "constellation": cid, "version": version}
            self._check_named(member, cid, version, body["charter"])
            return dict(self.staging.begin(body), adopted=False)
        cid, version, pages = self.staging.complete(body["handover"])
        if not self._joined(member, cid, version):
            self._join(member, cid, version, pages, body.get("checkpoint"))
        self.staging.clear()
        return {"constellation": cid, "version": version}

    def _joined(self, w, cid: str, version: int) -> bool:
        """Is the witness already of this version (a retried ADOPT)? Of any other, it refuses."""
        if w.cid is None:
            return False
        if (w.cid, w.version) == (cid, version):
            return True
        raise Rejected("already a member of a charter version: ADOPT runs once, on a fresh witness")

    def _check_named(self, w, cid: str, version: int, charter: str) -> None:
        body = w.registry.charter(cid, version)
        if body is None or w.pk not in body["witnesses"]:
            raise ValueError("not a member of this charter")
        if charter_hash(body) != charter:
            raise Rejected("the hand-over is for another charter of this version")

    def _join(self, w, cid: str, version: int, snapshots, checkpoint) -> None:
        w.adopt(cid, version, snapshots, checkpoint)

    def start(self) -> "WitnessServer":
        self._thread = threading.Thread(target=self.httpd.serve_forever, daemon=True)
        self._thread.start()
        if self.admin_listener is not None:
            self._admin_thread = threading.Thread(target=self.admin_listener.serve_forever, daemon=True)
            self._admin_thread.start()
        return self

    def serve_forever(self) -> None:
        if self.admin_listener is not None and self._admin_thread is None:
            self._admin_thread = threading.Thread(target=self.admin_listener.serve_forever, daemon=True)
            self._admin_thread.start()
        self.httpd.serve_forever()

    def stop(self) -> None:
        self._closing.set()
        if self.admin_listener is not None:
            if self._admin_thread is not None:
                self.admin_listener.shutdown()
            self.admin_listener.server_close()
        self.httpd.shutdown()
        self.httpd.server_close()
        self.staging.clear()
        self.paged.clear()


STANDBY_ADMIN_METHODS = ("standby", "succeed", "probe", "settled", "handover_size", *paging.METHODS)


class StandbyServer(WitnessServer):
    """Serves one ``Standby`` (a successor-committee member, SPEC §5.5) over HTTP.

    Calls: ``mirror`` (a client's binding, answered with a mirror ack),
    ``note_release``, ``gossip`` (to learn charter versions), and the operator
    calls ``standby`` (enter standby with a handover), ``succeed`` (sign a successor
    and fence) and ``probe`` (challenge members for heartbeats now). ``members``
    are witness URLs probed every ``probe_every`` seconds in the background.
    Admission control is the witness server's (``rate_limit``, ``rate_burst``);
    the operator calls are never limited.
    """

    admin_methods = STANDBY_ADMIN_METHODS
    serves_bonds = False  # a standby member publishes no bonds document (as the Rust standby router)

    def __init__(self, standby, host: str = "127.0.0.1", port: int = 0, *, admin_token: str | None = None,
                 members: list | None = None, probe_every: float | None = None,
                 rate_limit: float | None = None, rate_burst: int = DEFAULT_BURST,
                 tls_cert: str | None = None, tls_key: str | None = None,
                 admin_host: str = "127.0.0.1", admin_port: int | None = None,
                 cafile: str | None = None, trusted_proxies=()):
        super().__init__(standby, host, port, admin_token=admin_token, rate_limit=rate_limit,
                         rate_burst=rate_burst, tls_cert=tls_cert, tls_key=tls_key,
                         admin_host=admin_host, admin_port=admin_port, trusted_proxies=trusted_proxies)
        self.cafile = cafile  # trust roots for probing ``https://`` members
        self.standby = standby
        self.members = list(members or [])
        self.probe_every = probe_every
        self._stopping = threading.Event()

    def _joined(self, s, cid: str, version: int) -> bool:
        """Does the member already stand by for this version (a retried STANDBY)? It only moves forward."""
        if s.cid is None:
            return False
        if (s.cid, s.version) == (cid, version):
            return True
        if s.cid != cid or version <= s.version:
            raise Rejected("already standing by for another version")
        return False

    def _check_named(self, s, cid: str, version: int, charter: str) -> None:
        body = s.registry.charter(cid, version)
        if body is None or s.pk not in (body.get("successor") or {}).get("committee", ()):
            raise ValueError("not a member of this version's successor committee")
        if charter_hash(body) != charter:
            raise Rejected("the hand-over is for another charter of this version")

    def _join(self, s, cid: str, version: int, snapshots, checkpoint) -> None:
        s.enter(cid, version, snapshots, checkpoint)

    def info(self, nonce: str | None = None) -> dict:    # no desk, so nothing to sign for a nonce
        return dict(self.standby.info(), frozen=False, stamps=None, features=FEATURES)

    def probe(self, urls: list) -> int:
        """Challenge each member at ``urls``; network calls happen outside the lock.

        Members are asked at once and each answer is recorded as it arrives, so a member
        that stalls its replies (up to the client deadline) never delays hearing the others.
        """
        import secrets
        counted = []

        def ask(url):
            if self._closing.is_set():
                return
            challenge = secrets.token_hex(16)
            try:
                hb = RemoteWitness(url, 5.0, cafile=self.cafile).heartbeat(challenge)
            except Rejected:
                return
            with self._lock:
                if self._closing.is_set():
                    return
                counted.append(self.standby.observe(hb, challenge))

        threads = [threading.Thread(target=ask, args=(u,), daemon=True) for u in dict.fromkeys(urls)]
        for t in threads:
            t.start()
        for t in threads:
            t.join()
        return sum(counted)

    def dispatch(self, method: str, body: dict):
        s = self.standby
        if method == "probe":
            if self._closing.is_set():
                raise Rejected("server stopping")
            urls = body.get("urls", self.members)
            if not isinstance(urls, list) or not all(isinstance(u, str) for u in urls):
                raise ValueError("urls must be a list of strings")
            return {"answered": self.probe(urls)}
        with self._lock:
            if self._closing.is_set():
                raise Rejected("server stopping")
            if method == "mirror":
                return s.mirror_bind(body["request"])
            if method == "note_release":
                return s.note_release(body["sigil"], body["entry"])
            if method == "unheld":
                return s.unheld(body["request"])
            if method == "expire":
                return s.expire(body["sigil"], body["certificate"])
            if method == "receipt":
                return s.receipt(body["sigil"], body["certificate"])
            if method == "status":
                if body.get("gen") is None:
                    return s.status(body["sigil"])
                return s.status(body["sigil"], body["gen"])
            if method == "gossip":
                out = self.gossip.merge(body)
                s.remember_charters()
                return out
            if method == "standby":
                if not isinstance(body["snapshots"], list):
                    raise ValueError("snapshots must be a list")
                s.enter(body["constellation"], body["version"], body["snapshots"], body.get("checkpoint"))
                return {"constellation": s.cid, "version": s.version}
            if method == "succeed":
                target = _page_bytes(body)
                sig, snapshot = s.succeed(body["charter"], body.get("sigs"), body.get("checkpoint"))
                return self._snapshot_reply(s, body["charter"], sig, snapshot, target)
            if method in paging.METHODS:
                return self._paged(s, method, body)
            if method == "settled":
                return s.settled_records()
            if method == "handover_size":
                return s.handover_size(body.get("checkpoint"))
        raise ValueError(f"unknown method '{method}'")

    def start(self) -> "StandbyServer":
        super().start()
        if self.probe_every and self.members:
            def loop():
                while not self._stopping.wait(self.probe_every):
                    try:
                        self.probe(self.members)
                    except Exception:  # noqa: BLE001 - a prober never takes the server down
                        pass
            threading.Thread(target=loop, daemon=True).start()
        return self

    def stop(self) -> None:
        self._stopping.set()
        super().stop()


def _page_bytes(body: dict) -> int | None:
    """The ``page_bytes`` of a FREEZE or SUCCEED: the size of page the caller takes a larger snapshot in."""
    n = body.get("page_bytes")
    if n is None:
        return None
    if not (_is_int(n) and n >= 1):
        raise ValueError("page_bytes must be a positive integer")
    return min(n, paging.PAGE_BYTES)


def _pub_out(pub: dict) -> dict:
    return {"n": format(pub["n"], "x"), "e": format(pub["e"], "x")}


# ------------------------------------------------------------------ client

class Unreachable(Rejected):
    """The witness did not answer (network error or timeout)."""


class RotationIncomplete(RuntimeError):
    """The new charter version is in force, but some new members have not adopted.

    ``pending`` lists their URLs. A re-used key that did not sign cannot bring
    its own votes (SPEC §5.4), so it is left waiting; adopt it once its old
    process can be frozen (freezing again for the same successor returns the
    evidence again).
    """

    def __init__(self, version: int, pending: list):
        super().__init__(f"version {version} is signed; not adopted yet: {', '.join(pending)}")
        self.version, self.pending = version, pending


class _RemoteStamps:
    def __init__(self, public: dict):
        self.public = public


def _is_int(x) -> bool:
    return isinstance(x, int) and not isinstance(x, bool)


def _vote_shaped(v) -> bool:
    """A vote object with the fields of the right types (its signature is checked elsewhere)."""
    return (isinstance(v, dict) and _is_int(v.get("gen")) and _is_int(v.get("version")) and _is_int(v.get("time"))
            and all(isinstance(v.get(k), str) for k in ("constellation", "witness", "sigil", "tid", "sig")))


def _auth_shaped(a) -> bool:
    """One entry of a STATUS ``auths``: ``{gen, tid, auth}`` with an object ``auth``. Whether the
    authorisation is any good is the wallet's to check (``verify_status_auth``)."""
    return (isinstance(a, dict) and _is_int(a.get("gen")) and isinstance(a.get("tid"), str)
            and isinstance(a.get("auth"), dict))


def _info_shaped(i) -> bool:
    """An INFO reply: ``pk`` a string, ``constellation`` a string or null, ``version`` an int or null."""
    return (isinstance(i, dict) and isinstance(i.get("pk"), str)
            and (i.get("constellation") is None or isinstance(i["constellation"], str))
            and (i.get("version") is None or _is_int(i["version"])))


MAX_STAMP_BITS = 8192  # a larger stamp key is junk: every blinding costs a modexp by it


def _stamp_key(pub) -> dict | None:
    """A witness's stamp public key ``{n, e}`` from hex, or None if it is not a usable RSA key."""
    try:
        n, e = parse_hex(pub["n"]), parse_hex(pub["e"])
    except (KeyError, TypeError, ValueError):
        return None
    if not (3 <= n and n.bit_length() <= MAX_STAMP_BITS and 3 <= e < n):
        return None
    return {"n": n, "e": e}


def _desk_advert(d) -> dict | None:
    """The stamp desk a witness advertises in ``/v0/info``, or None if it is not a well-formed
    advertisement (``url`` an http(s) URL, ``pk`` 64 lowercase hex characters, ``asset`` a string, ``amount`` a positive int,
    ``max_batch`` an int in 1..1024). A malformed one counts as no desk, never as an error."""
    if not isinstance(d, dict):
        return None
    url, pk, asset = d.get("url"), d.get("pk"), d.get("asset")
    amount, batch = d.get("amount"), d.get("max_batch")
    if not (isinstance(url, str) and url.startswith(("http://", "https://")) and isinstance(pk, str)
            and is_hash(pk) and isinstance(asset, str) and asset and _is_int(amount) and amount > 0
            and _is_int(batch) and 1 <= batch <= 1024):
        return None
    return {"url": url.rstrip("/"), "pk": pk, "asset": asset, "amount": amount, "max_batch": batch}


# Limits on what a client reads from one witness (docs/WIRE.md "Nothing a witness sends is
# trusted"). An ordinary reply (a vote, a STATUS: at most one vote per generation it holds, so a
# few KiB) is read up to MAX_REPLY; charter chains and gossip pulls up to MAX_RESPONSE; the
# operator calls up to MAX_ADMIN_BODY (a FREEZE snapshot is every binding the member holds).
MAX_REPLY = 256 << 10
MAX_STATUS_VOTES = 256        # a STATUS holds our own votes, one per generation (MAX_GEN): junk beyond
# The whole exchange (connect, request, status line, headers, body) must finish within
# ``REPLY_DEADLINE`` socket timeouts: the socket timeout bounds each read, not the reply, so
# without it a witness trickling bytes (or endless "100 Continue" lines) could hold a client.
REPLY_DEADLINE = 4
ADMIN_DEADLINE = 60           # operator calls move snapshots of up to MAX_ADMIN_BODY
_MALFORMED_JSON = (ValueError, RecursionError)  # json.loads: not JSON, or nested beyond the stack


def _parse(data: bytes):
    """``json.loads`` (linear). Memory is bounded by the reply caps, never by a heuristic on the
    content: snapshots, mirror logs, proofs and charters carry what clients sent."""
    return json.loads(data)


class _TooLarge(ValueError):
    """A reply over its cap."""


class _Error(Exception):
    """An HTTP reply other than 200: its status and (capped) body."""

    def __init__(self, status: int, body: bytes):
        super().__init__(f"HTTP {status}")
        self.status, self.body = status, body


def portable_snapshot(snap) -> dict:
    """A FREEZE or SUCCEED snapshot from an untrusted predecessor, reduced to what a handover
    may carry (WIRE.md "Portable JSON"): only object entries that are portable where they will
    sit in an ``/v0/adopt`` or ``/v0/standby`` body (``body.snapshots[i][sigil][j]``, four levels
    down). An entry that is not could never verify at a witness of either kind, while relaying it
    would make every Rust adopter refuse the whole handover: one Byzantine predecessor could keep
    a rotation from ever completing."""
    if not isinstance(snap, dict):
        return {}
    out = {}
    for sigil, log in snap.items():
        if not isinstance(sigil, str) or not isinstance(log, list) or not portable(sigil):
            continue
        kept = [e for e in log if isinstance(e, dict) and portable(e, ADMIN_DEPTH, 4)]
        if kept:
            out[sigil] = kept
    return out


def _cited_homes(snapshots) -> set:
    """The constellations whose charters the release entries of ``snapshots`` cite."""
    out = set()
    for snap in snapshots:
        for log in (snap.values() if isinstance(snap, dict) else ()):
            for e in (log if isinstance(log, list) else ()):
                out |= cited_homes(e)
    return out


def _accepts(pk: str, members: list, have: dict, charter: dict):
    """Does ``sig`` count as the signature on ``charter`` of the member ``pk``, not yet counted? Evidence is
    taken only from members whose signature does."""
    def accept(sig) -> bool:
        return pk in members and pk not in have and isinstance(sig, str) and verify(pk, "charter", charter, sig)
    return accept


class _Collected(paging.Merged):
    """The predecessors' snapshots as the rotation driver collects them: their union, the constellations
    their release entries cite, and (for the soak test's measurements) those that came whole."""

    def __init__(self):
        super().__init__()
        self.homes: set = set()
        self.whole: list = []

    def add(self, snapshot) -> None:
        self.homes |= _cited_homes([snapshot])
        super().add(snapshot)

    def take(self, snapshot: dict) -> None:
        """A snapshot that came whole (``{}`` for one that went here page by page)."""
        if snapshot:
            self.add(snapshot)
            self.whole.append(snapshot)


class RemoteWitness:
    """A witness reached over HTTP, with the same interface as ``Witness``.

    Nothing a witness sends is trusted (docs/WIRE.md): a reply larger than ``max_response``
    (``MAX_ADMIN_BODY`` for the operator calls), slower than ``REPLY_DEADLINE`` timeouts, not
    JSON, or not of the shape the call returns counts as no answer (``Unreachable``), and so
    does a malformed error reply. Votes, seals and proofs in well-formed replies are still
    verified by whoever uses them.
    """

    admin_methods = ADMIN_METHODS
    max_response = MAX_RESPONSE  # the largest reply read (operator calls: MAX_ADMIN_BODY)
    concurrent = True            # a wallet asks such members at once (every call is its own connection)

    def __init__(self, url: str, timeout: float = 5.0, *, admin_token: str | None = None,
                 cafile: str | None = None, admin_url: str | None = None):
        self.url = url.rstrip("/")
        self.timeout = timeout
        self.admin_token = admin_token  # sent with the rotation calls only
        self.cafile = cafile  # CA bundle (path or PEM) for ``https://``; None: system trust
        self.admin_url = admin_url.rstrip("/") if admin_url else None  # where the operator calls go
        info = self._info()
        self.pk, self.cid, self.version = info["pk"], info.get("constellation"), info.get("version")
        stamps = info.get("stamps")
        self.stamps = None
        if stamps is not None:
            key = _stamp_key(stamps)
            if key is None:
                raise self._malformed("info")
            self.stamps = _RemoteStamps(key)
        self._read_desk(info)
        self.features = info.get("features") if isinstance(info.get("features"), list) else []

    def _read_desk(self, info: dict) -> None:
        self.desk = _desk_advert(info.get("desk"))  # the stamp desk it advertises (None: none)
        auth = info.get("desk_auth")
        # Anything but null is "signed" and must verify: a malformed value is never read as "unsigned".
        self.desk_auth = auth if self.desk is not None and auth is not None else None
        self.info_cid, self.info_version = info.get("constellation"), info.get("version")

    def challenge_desk(self) -> str | None:
        """Ask ``/v0/info`` for the advertisement with a fresh nonce (``sigil.advert``). ``None``: the reply
        answers it and is now held. ``"unanswered"``: the reply (now held) carries no answer (an older witness, or
        somebody removed it). Anything else says what is wrong with the answer, and the reply is discarded."""
        nonce = secrets.token_hex(32)
        info = self._info(f"info?nonce={nonce}")
        if info.get("pk") != self.pk:
            raise Unreachable(f"{self.url}: the witness key changed")
        fresh = info.get("desk_fresh")
        if fresh is not None:
            desk, pub = _desk_advert(info.get("desk")), _stamp_key(info.get("stamps"))
            why = check_fresh(self.pk, info.get("constellation"), info.get("version"),
                              _pub_out(pub) if pub is not None else None, desk, info.get("desk_auth"), fresh, nonce)
            if why is not None:
                return why
        self._take_info(info)
        return "unanswered" if fresh is None else None

    def declares_fresh(self) -> bool:
        """Does the advertisement held say its witness answers nonces (``sigil.advert``)?"""
        return self.desk_auth is not None and declares_fresh(self.desk_auth)

    def refresh_desk(self) -> None:
        """Ask ``/v0/info`` afresh for the desk advertisement and its signature (a client kept for a
        long time would otherwise show a signature past its expiry). The witness key must not change."""
        info = self._info()
        if info.get("pk") != self.pk:
            raise Unreachable(f"{self.url}: the witness key changed")
        self._take_info(info)

    def _take_info(self, info: dict) -> None:
        stamps = info.get("stamps")
        if stamps is not None:
            key = _stamp_key(stamps)
            if key is None:
                raise self._malformed("info")
            self.stamps = _RemoteStamps(key)
        self._read_desk(info)

    def advert_needs_refresh(self, now: int, margin: int = 60) -> bool:
        """Does the signature held expire within ``margin`` seconds (or is it unusable)? An unsigned
        advertisement never expires, so it is never read again: a buyer must not depend on this endpoint
        answering more often than it has to (an order already paid must stay resumable)."""
        a = self.desk_auth
        if self.desk is None or a is None:
            return False
        return not (isinstance(a, dict) and _is_int(a.get("expires")) and a["expires"] - now > margin)

    def advert_record(self) -> dict | None:
        """The signed advertisement held, as one object (kept with a stamp order as evidence), or None."""
        if self.desk is None or not isinstance(self.desk_auth, dict):
            return None
        return {"witness": self.pk, "constellation": self.info_cid, "version": self.info_version,
                "stamps": _pub_out(self.stamps.public) if self.stamps is not None else None,
                "desk": self.desk, **self.desk_auth}

    def desk_problem(self, now: int) -> str | None:
        """Why the advertisement this client holds cannot be trusted, or ``None``. See
        ``sigil.advert``: a signature must verify under the witness key (a bad one is never excused),
        and an unsigned advertisement is taken only over https or on loopback, or if the operator says so
        through ``allow_unsigned_desk`` of the buyer (checked by the caller via ``unsigned_ok``)."""
        if self.desk is None:
            return None
        if self.desk_auth is None:
            return "unsigned"
        stamps = _pub_out(self.stamps.public) if self.stamps is not None else None
        return check_advert(self.pk, self.info_cid, self.info_version, stamps, self.desk, self.desk_auth, now)

    @property
    def unsigned_ok(self) -> bool:
        """Is an unsigned advertisement as authentic as the connection that carried it (https with a
        verified certificate, or a loopback address no network attacker is on the path of)?"""
        u = split_member_url(self.url)
        return u.scheme == "https" or is_loopback(u.hostname)

    def __repr__(self):
        return f"RemoteWitness({self.url}, {self.pk[:8]})"

    def _malformed(self, what: str) -> "Unreachable":
        return Unreachable(f"{self.url}: malformed {what} reply")

    def _info(self, path: str = "info") -> dict:
        info = self._get(path)
        if not _info_shaped(info):
            raise self._malformed("info")
        return info

    def _exchange(self, method: str, path: str, data: bytes | None, headers: dict, cap: int,
                  budget: float, base: str | None = None) -> bytes:
        """One HTTP exchange, all of it within ``budget`` seconds; the body of a 200 reply.

        A watchdog shuts the socket down when the budget runs out, which ends any read in
        progress (a trickled status line or header, a flood of ``100 Continue``, a slow body).
        Redirects are never followed. Raises ``_Error`` for any other status, ``OSError`` /
        ``HTTPException`` / ``ValueError`` for anything else that went wrong.
        """
        u = split_member_url(base or self.url)
        if u.scheme == "https":
            # Certificate chain and hostname are always verified (``cafile``, else system trust).
            conn = http.client.HTTPSConnection(u.hostname, u.port, timeout=self.timeout,
                                               context=tls_client_context(self.cafile))
        else:
            conn = http.client.HTTPConnection(u.hostname, u.port, timeout=self.timeout)
        expired, held = threading.Event(), []
        dups = []
        r = None  # closed below: an open response keeps the socket alive after conn.close()

        def expire():
            expired.set()
            for sock in held + [conn.sock]:  # the response keeps reading from ``held[0]``
                if sock is not None:
                    try:
                        sock.shutdown(socket.SHUT_RDWR)
                    except OSError:
                        pass

        timer = threading.Timer(budget, expire)
        timer.daemon = True
        timer.start()
        try:
            if u.scheme == "https":
                # Connect and handshake by hand so the watchdog also ends a handshake that is
                # trickled: wrapping detaches the raw socket, so the watchdog holds a duplicate.
                raw = socket.create_connection((u.hostname, u.port or 443), self.timeout)
                dups.append(raw.dup())
                held.append(dups[0])
                conn.sock = tls_client_context(self.cafile).wrap_socket(raw, server_hostname=tls_server_name(u.hostname))
            else:
                conn.connect()
            held.append(conn.sock)
            if expired.is_set():
                raise TimeoutError("no connection in time")
            conn.request(method, (u.path or "") + path, body=data, headers=headers)
            if expired.is_set():
                raise TimeoutError("no reply in time")
            r = conn.getresponse()
            length = r.getheader("Content-Length")
            if length is not None and length.strip().isdigit() and int(length) > cap:
                raise _TooLarge("reply too large")
            chunks, n = [], 0
            while True:
                chunk = r.read1(1 << 16)
                if not chunk:
                    break
                n += len(chunk)
                if n > cap:
                    raise _TooLarge("reply too large")
                chunks.append(chunk)
            if expired.is_set():
                raise TimeoutError("no complete reply in time")
            body = b"".join(chunks)
        except (OSError, http.client.HTTPException) as e:
            if expired.is_set():
                raise TimeoutError(f"no complete reply within {budget:g} s") from e
            raise
        finally:
            timer.cancel()
            if r is not None:
                r.close()
            conn.close()
            for d in dups:
                d.close()
        if r.status != 200:
            raise _Error(r.status, body)
        return body

    def _request(self, method: str, path: str, data: bytes | None, headers: dict, what: str, cap: int,
                 budget: float, base: str | None = None):
        """The ``ok`` result of a call, else the error its reply means (``Unreachable`` if malformed)."""
        try:
            reply = _parse(self._exchange(method, path, data, headers, cap, budget, base))
        except _Error as e:
            self._error(e, get=method == "GET")
        except (OSError, http.client.HTTPException, *_MALFORMED_JSON) as e:
            err = Unreachable(f"{self.url}: {e}")
            err.too_large = isinstance(e, _TooLarge)
            raise err from e
        if not isinstance(reply, dict) or "ok" not in reply:
            raise self._malformed(what)
        return reply["ok"]

    def _get(self, path: str, cap: int | None = None):
        cap = self.max_response if cap is None else min(cap, self.max_response)
        return self._request("GET", f"/v0/{path}", None, {}, path, cap, REPLY_DEADLINE * self.timeout)

    def _call(self, method: str, body: dict, *, raw: bytes | None = None, budget: float | None = None):
        headers = {"Content-Type": "application/json"}
        admin = method in self.admin_methods
        if admin and self.admin_token is not None:
            headers["Authorization"] = f"Bearer {self.admin_token}"
        cap = MAX_ADMIN_BODY if admin else min(MAX_REPLY, self.max_response)
        if budget is None:
            budget = (ADMIN_DEADLINE if admin else REPLY_DEADLINE) * self.timeout
        return self._request("POST", f"/v0/{method}", json.dumps(body).encode() if raw is None else raw, headers,
                             method, cap, budget, self.admin_url if admin else None)

    def _error(self, e: _Error, get: bool = False):
        """Raise what an error reply means: ``Conflict``, ``Rejected``, or ``Unreachable`` if malformed.

        A GET has no refusal to report: any error reply to one is ``Unreachable``.
        """
        try:
            err = _parse(e.body)
        except _MALFORMED_JSON:
            err = None
        if not isinstance(err, dict):
            raise Unreachable(f"{self.url}: HTTP {e.status}") from e
        msg = err.get("message")
        msg = msg if isinstance(msg, str) else "rejected"
        if not get and msg.startswith(("unknown method", "unknown path")):
            raise Unsupported(msg) from e
        if get:
            raise Unreachable(f"{self.url}: HTTP {e.status}: {msg}") from e
        if err.get("error") == "conflict":
            vote = err.get("vote")
            if vote is not None and not _vote_shaped(vote):
                raise self._malformed("conflict") from e
            raise Conflict(vote) from e
        raise Rejected(msg) from e

    def spend(self, req: dict) -> dict:
        v = self._call("spend", {"request": req})
        if not _vote_shaped(v):
            raise self._malformed("SPEND")
        return v

    def release(self, sigil: str, proof: dict) -> int:
        gen = self._call("release", {"sigil": sigil, "proof": proof})
        if not _is_int(gen):
            raise self._malformed("RELEASE")
        return gen

    def handover_size(self, checkpoint: list | None = None) -> dict:
        """What FREEZE (SUCCEED) would hand over (``sigil/handover.py``); the caller checks the figures."""
        return self._call("handover_size", {"checkpoint": checkpoint or []})

    def unheld(self, req: dict) -> dict:
        """A release statement ``{witness, sig}`` (SPEC §5.8); the caller verifies the signature."""
        st = self._call("unheld", {"request": req})
        if not (isinstance(st, dict) and isinstance(st.get("witness"), str) and isinstance(st.get("sig"), str)):
            raise self._malformed("unheld")
        return st

    def expire(self, sigil: str, cert: dict) -> bool:
        if self._call("expire", {"sigil": sigil, "certificate": cert}) is not True:
            raise self._malformed("expire")
        return True

    def receipt(self, sigil: str, cert: dict) -> dict:
        """Store a release certificate and answer ``{witness, sig}`` (SPEC §5.8); the caller verifies it."""
        st = self._call("receipt", {"sigil": sigil, "certificate": cert})
        if not (isinstance(st, dict) and isinstance(st.get("witness"), str) and isinstance(st.get("sig"), str)):
            raise self._malformed("receipt")
        return st

    def status(self, sigil: str, gen: int | None = None) -> dict:
        # A reply of the wrong shape counts as no answer, and votes that are not well-formed vote
        # objects are dropped (the rest are still verified by whoever uses them). With ``gen`` the
        # witness also returns the owner authorisations behind what it reports (SPEC §5.3,
        # ``auths``); an older witness ignores ``gen`` and sends none, and a malformed ``auths``
        # is dropped like a malformed vote: either way the report simply has no evidence.
        body = {"sigil": sigil} if gen is None else {"sigil": sigil, "gen": gen}
        st = self._call("status", body)
        if not (isinstance(st, dict) and _is_int(st.get("gen")) and st["gen"] >= 0
                and (st.get("tid") is None or isinstance(st.get("tid"), str))
                and isinstance(st.get("votes"), list)):
            raise self._malformed("STATUS")
        votes = [v for v in st["votes"][:MAX_STATUS_VOTES] if _vote_shaped(v)]
        st = dict(st, votes=votes)
        if gen is None:
            st.pop("auths", None)
        elif isinstance(st.get("auths"), list):
            st["auths"] = [a for a in st["auths"][:MAX_STATUS_AUTHS] if _auth_shaped(a)]
        else:
            st.pop("auths", None)
        return st

    def membership(self) -> tuple[str | None, int | None]:
        """The ``(constellation, version)`` the member says it serves (``/v0/info``, asked afresh; standby
        members answer the same keys). ``(None, None)`` before it joined, adopted or entered standby."""
        info = self._info()
        cid, version = info.get("constellation"), info.get("version")
        if not (cid is None and version is None or isinstance(cid, str) and _is_int(version)):
            raise self._malformed("info")
        return cid, version

    def retired(self) -> bool:
        """Does the witness say (``/v0/info``, asked afresh) it has frozen for a successor? A reply
        without a boolean ``frozen`` is malformed: the caller treats it as no answer."""
        frozen = self._info().get("frozen")
        if not isinstance(frozen, bool):
            raise self._malformed("info")
        return frozen

    def heartbeat(self, challenge: str) -> dict:
        hb = self._call("heartbeat", {"challenge": challenge})
        if not isinstance(hb, dict):
            raise self._malformed("heartbeat")
        return hb

    def sell_stamp(self, blinded: int) -> int:
        sig = self._call("sell_stamp", {"blinded": format(blinded, "x")})
        try:
            return parse_hex(sig)
        except (TypeError, ValueError):
            raise self._malformed("sell_stamp") from None

    def charters(self) -> dict:
        """The charter chains the witness offers, ``{cid: chain}`` (each verified by the caller)."""
        chains = self._get("charters")
        if not isinstance(chains, dict):
            raise self._malformed("charters")
        return {cid: c for cid, c in chains.items() if isinstance(c, list)}

    def chain(self, cid: str) -> list:
        """The witness's charter chain of ``cid`` (``[]`` if it knows none; verified by the caller).

        Asked for by name, so it arrives however many other chains gossip has handed the
        witness. A witness older than ``GET /v0/charters/<cid>`` answers 404: then the chain
        is taken from ``GET /v0/charters``.
        """
        if not (isinstance(cid, str) and cid.isalnum()):
            return []
        try:
            chain = self._get(f"charters/{cid}")
        except Unreachable as e:
            if getattr(e.__cause__, "status", None) != 404:
                raise
            chain = self.charters().get(cid, [])
        if not isinstance(chain, list):
            raise self._malformed("charters")
        return chain

    # Rotation (SPEC §5.4): operator calls, authorised by ``admin_token``.

    def _sig_snapshot(self, method: str, out) -> tuple[str, dict]:
        # A snapshot maps sigils to lists of evidence entries (SPEC §5.4); each entry is
        # checked by the member that adopts it.
        snap = out.get("snapshot") if isinstance(out, dict) else None
        if not (isinstance(out.get("sig") if isinstance(out, dict) else None, str) and isinstance(snap, dict)
                and all(isinstance(v, list) for v in snap.values())):
            raise self._malformed(method)
        return out["sig"], portable_snapshot(out["snapshot"])

    def _membership(self, method: str, out) -> None:
        if not (isinstance(out, dict) and isinstance(out.get("constellation"), str) and _is_int(out.get("version"))):
            raise self._malformed(method)
        self.cid, self.version = out["constellation"], out["version"]

    def freeze(self, next_charter: dict, checkpoint: list | None = None) -> tuple[str, dict]:
        body = {"charter": next_charter}
        if checkpoint:
            body["checkpoint"] = checkpoint
        return self._fetch_snapshot("freeze", body)

    # Where ``freeze`` and ``succeed`` put a snapshot that comes in pages: ``(Merged, accept)``, set by the
    # rotation driver for one call. Without it they ask for, and answer, the whole snapshot in one reply.
    sink = None

    def _fetch_snapshot(self, method: str, body: dict) -> tuple[str, dict]:
        """``(signature, snapshot)`` of a FREEZE or SUCCEED. With a ``sink``, a snapshot larger than a page
        goes there page by page (if ``accept(signature)``: else none of it is read) and ``{}`` is returned."""
        paged = self.sink is not None and paging.FEATURE in getattr(self, "features", [])
        if paged:
            body = dict(body, page_bytes=paging.PAGE_BYTES)
        for attempt in range(3):
            out = self._call(method, body)
            if not (paged and isinstance(out, dict) and "capture" in out):
                return self._sig_snapshot(method, out)
            sig, name, n = out.get("sig"), out.get("capture"), out.get("pages")
            if not (isinstance(sig, str) and is_hash(name) and _is_int(n) and 1 <= n <= paging.MAX_PAGES):
                raise self._malformed(method)
            merged, accept = self.sink
            if not accept(sig):
                return sig, {}
            try:
                self._fetch_pages(name, n, merged)
            except Unreachable:
                raise
            except Rejected:
                # Something was stored at the member since, or it restarted. What was read is evidence all
                # the same; ask again for the whole, so that nothing it holds now is missing.
                if attempt == 2:
                    raise
                continue
            return sig, {}
        raise AssertionError("unreachable")

    def _fetch_pages(self, name: str, n: int, merged) -> None:
        size = 0
        for index in range(n):
            out = self._call("snapshot_page", {"capture": name, "index": index})
            page = out.get("page") if isinstance(out, dict) else None
            if not (isinstance(page, dict) and out.get("capture") == name and out.get("index") == index
                    and all(isinstance(v, list) for v in page.values())):
                raise self._malformed("snapshot_page")
            page = portable_snapshot(page)
            before = merged.size
            merged.add(page)
            size += merged.size - before
            if size > paging.MAX_HANDOVER_BYTES:
                raise Unreachable(f"{self.url}: its snapshot is larger than a hand-over may be")

    def handover(self, cid: str, version: int, charter: str, pages: list, checkpoint: list | None = None) -> None:
        """ADOPT (a standby member: STANDBY) in pages: ``pages`` are the canonical bytes of snapshots in
        sorted sigil order (``paging.Merged.pages``). The member joins with all of them or not at all; a
        call that fails leaves what it staged, and calling again sends the rest."""
        digests = [paging.page_digest(p) for p in pages]
        size = sum(map(len, pages))
        name = paging.handover_id(cid, version, charter, digests, size)
        out = self._call("handover_begin", {"constellation": cid, "version": version, "charter": charter,
                                            "pages": digests, "bytes": size})
        if isinstance(out, dict) and out.get("adopted") is True:
            return self._membership("handover_begin", out)
        staged = out.get("staged") if isinstance(out, dict) else None
        if not (isinstance(staged, list) and out.get("handover") == name):
            raise self._malformed("handover_begin")
        for index, page in enumerate(pages):
            if index not in staged:
                self._call("handover_page", {}, raw=b'{"handover":"%s","index":%d,"page":%s}'
                           % (name.encode(), index, page))
        body = {"handover": name}
        if checkpoint:
            body["checkpoint"] = checkpoint
        # The commit works through the whole hand-over: give it as long as its size asks for.
        # Nothing comes back until it is done, so the socket's own timeout must be that long too.
        patient = copy.copy(self)
        patient.timeout = budget = ADMIN_DEADLINE * self.timeout + size / paging.STAGE_RATE
        self._membership("handover_commit", patient._call("handover_commit", body, budget=budget))

    def adopt(self, cid: str, version: int, snapshots: list, checkpoint: list | None = None) -> None:
        body = {"constellation": cid, "version": version, "snapshots": snapshots}
        if checkpoint:
            body["checkpoint"] = checkpoint
        self._membership("adopt", self._call("adopt", body))

    def settled_records(self) -> dict:
        """SETTLED (SPEC §5.7, operator call): ``{settled, checkpointed}`` lists of ``[sigil, gen, tid]``."""
        out = self._call("settled", {})
        if not (isinstance(out, dict) and isinstance(out.get("settled"), list)
                and isinstance(out.get("checkpointed"), list)):
            raise Unreachable(f"{self.url}: malformed SETTLED reply")
        return out

    # Settlement (SPEC §5.7): anyone may present a certificate.

    def settle(self, cert: dict) -> dict:
        return self._call("settle", {"settlement": cert})

    # Gossip (docs/WIRE.md "Gossip"). Nothing pulled is trusted: the caller
    # admits it through a ``GossipStore``, which verifies every item.

    def bonds(self) -> dict | None:
        """The witness's signed bonds document, or None if it publishes none. Nothing in it is
        trusted: ``bonds.verify_manifest`` checks it (docs/design/BONDS.md 3)."""
        doc = self._get("bonds", MAX_BONDS_FILE + 1024)
        if doc is not None and not (isinstance(doc, dict) and isinstance(doc.get("manifest"), dict)
                                    and isinstance(doc.get("sig"), str)):
            raise self._malformed("bonds")
        return doc

    def proofs(self) -> dict:
        """The ``{proofs, forks}`` the witness holds (each item verified by the caller)."""
        out = self._get("proofs")
        if not isinstance(out, dict):
            raise self._malformed("proofs")
        proofs, forks = out.get("proofs"), out.get("forks")
        return {"proofs": proofs if isinstance(proofs, list) else [],
                "forks": forks if isinstance(forks, list) else []}

    def pull(self, cids=()) -> dict:
        """Everything the witness can gossip: ``{charters, proofs, forks}``.

        If every chain it holds is more than one reply can carry (gossip admits any valid
        genesis, so anyone can fill a witness), the chains of ``cids`` are asked for one by one.
        """
        out = self.proofs()
        try:
            out["charters"] = self.charters()
        except Unreachable as e:
            if not cids or not getattr(e, "too_large", False):
                raise
            out["charters"] = {cid: c for cid in cids if (c := self.chain(cid))}
        return out

    def gossip(self, msg: dict) -> dict:
        """Offer ``{charters, proofs, forks}``; returns the counts the witness accepted."""
        out = self._call("gossip", msg)
        if not (isinstance(out, dict) and all(_is_int(v) for v in out.values())):
            raise self._malformed("gossip")
        return out


class RemoteStandby(RemoteWitness):
    """A standby member reached over HTTP, with the interface of ``succession.Standby``."""

    admin_methods = STANDBY_ADMIN_METHODS

    def __init__(self, url: str, timeout: float = 5.0, *, admin_token: str | None = None,
                 cafile: str | None = None, admin_url: str | None = None):
        self.url = url.rstrip("/")
        self.timeout = timeout
        self.admin_token = admin_token
        self.cafile = cafile
        self.admin_url = admin_url.rstrip("/") if admin_url else None
        info = self._info()
        self.pk, self.cid, self.version = info["pk"], info.get("constellation"), info.get("version")
        self.stamps = None
        self.desk = None
        self.features = info.get("features") if isinstance(info.get("features"), list) else []

    def __repr__(self):
        return f"RemoteStandby({self.url}, {self.pk[:8]})"

    def mirror_bind(self, req: dict) -> dict:
        ack = self._call("mirror", {"request": req})
        if not isinstance(ack, dict):
            raise self._malformed("mirror")
        return ack

    def note_release(self, sigil: str, entry: dict) -> bool:
        out = self._call("note_release", {"sigil": sigil, "entry": entry})
        if not isinstance(out, bool):
            raise self._malformed("note_release")
        return out

    # Operator calls, authorised by ``admin_token``.

    def enter(self, cid: str, version: int, snapshots: list, checkpoint: list | None = None) -> None:
        body = {"constellation": cid, "version": version, "snapshots": snapshots}
        if checkpoint:
            body["checkpoint"] = checkpoint
        self._membership("standby", self._call("standby", body))

    def succeed(self, next_charter: dict, sigs: dict | None = None,
                checkpoint: list | None = None) -> tuple[str, dict]:
        body = {"charter": next_charter, "sigs": sigs or {}}
        if checkpoint:
            body["checkpoint"] = checkpoint
        return self._fetch_snapshot("succeed", body)

    def probe(self, urls: list) -> int:
        out = self._call("probe", {"urls": list(urls)})
        if not (isinstance(out, dict) and _is_int(out.get("answered")) and out["answered"] >= 0):
            raise self._malformed("probe")
        return out["answered"]

    def status(self, sigil: str, gen: int | None = None) -> dict:
        """The ``{bindings: [[gen, tid], ...]}`` of ``sigil`` in the member's mirror log. With ``gen`` the
        member also returns the owner authorisations behind its bindings at ``gen`` (SPEC §5.3,
        ``auths``); an older member ignores ``gen`` and sends none, and a malformed ``auths`` is
        dropped, as for a witness: the binding then simply has no evidence."""
        st = self._call("status", {"sigil": sigil} if gen is None else {"sigil": sigil, "gen": gen})
        if not (isinstance(st, dict) and isinstance(st.get("bindings"), list)
                and all(isinstance(b, list) and len(b) == 2 and _is_int(b[0]) and isinstance(b[1], str)
                        for b in st["bindings"])):
            raise self._malformed("STATUS")
        if gen is None:
            st.pop("auths", None)
        elif isinstance(st.get("auths"), list):
            st["auths"] = [a for a in st["auths"][:MAX_STATUS_AUTHS] if _auth_shaped(a)]
        else:
            st.pop("auths", None)
        return st

    def info(self) -> dict:
        return self._info()

    def retired(self) -> bool:
        """Does the standby member say (``/v0/info``, asked afresh) it has fenced for a successor?"""
        fenced = self._info().get("fenced")
        if not isinstance(fenced, bool):
            raise self._malformed("info")
        return fenced


def _fenced(standbys: list, committee: list) -> list:
    """Those of ``standbys`` in ``committee`` that say they have signed a successor."""
    out = []
    for m in standbys:
        try:
            if m.pk in committee and m.retired():
                out.append(m)
        except Rejected:
            continue
    return out


def _refuses(fenced: list, committee: list, nxt: dict, ck: list) -> bool:
    """Do so many of ``fenced`` refuse to sign ``nxt`` that no quorum of ``committee`` can? Asking a member
    that is fenced changes nothing: it answers for the successor it signed and refuses any other."""
    refused = set()
    for m in fenced:
        try:
            m.sink = (_Collected(), lambda _sig: False)     # a signature is enough: read no pages
            m.succeed(nxt, {}, ck)
        except Rejected as e:
            if "already signed a different successor" in str(e):
                refused.add(m.pk)
        finally:
            m.sink = None
    return bool(refused) and len(set(committee)) - len(refused) < quorum(len(committee))


def _gate_evidence(cur: dict, evidence: bool | None, joining: list):
    """The ``evidence`` flag of the next charter (SPEC §3.7): ``True`` declares that every member serves
    STATUS evidence, so a wallet sets aside evidence-less reports of the home by default (§4 rule 3b).
    ``evidence=None`` carries the current charter's flag over; ``False`` drops it; ``True`` sets it. A
    flag is put in only if every member that will adopt or stand by announces the ``evidence`` feature
    (``/v0/info``): an older daemon cannot serve evidence, and its honest live binding would then be set
    aside. The announcement is the daemon's own claim, as for ``checkpoint``."""
    want = serves_evidence(cur) if evidence is None else evidence
    if not want:
        return None
    if all("evidence" in getattr(m, "features", []) for m in joining):
        return True
    raise RuntimeError("a new member or standby member does not announce the evidence feature (SPEC §3.7); "
                       "a charter must not declare evidence of a home with a member that cannot serve it")


def _gate_checkpoint(ck: list, cur: dict, joining: list) -> list:
    """Put a checkpoint in the next charter only if every member that will adopt or stand by
    for it announces the feature: an older daemon accepts such a charter but ignores the set,
    and would then treat the checkpointed sigils as fresh. Without the current version's own
    checkpoint the next charter may simply carry none; with one it must carry it, so the
    rotation is refused."""
    if all("checkpoint" in getattr(m, "features", []) for m in joining):
        return ck
    if cur.get("checkpoint") is not None:
        raise RuntimeError("a new member or standby member does not support checkpoints (SPEC §5.7)")
    return []


class RemoteNetwork:
    """The address book of a real network: constellation id -> witness URLs.

    Unreachable witnesses are treated like crashed ones. Charter chains are
    fetched from the witnesses and verified before use. ``committees`` maps a
    constellation id to the URLs of its current successor committee's standby
    members (SPEC §5.5).
    """

    cafile: str | None = None            # class defaults: plain-HTTP, no operator listeners
    admin_urls: dict = {}

    def __init__(self, directory: dict, *, timeout: float = 5.0, registry: Registry | None = None,
                 committees: dict | None = None, cafile: str | None = None, admin_urls: dict | None = None):
        self.registry = registry or Registry()
        self.timeout = timeout
        self.cafile = cafile  # CA bundle (path or PEM) every ``https://`` witness is verified with
        self.admin_urls: dict[str, str] = dict(admin_urls or {})  # witness URL -> its admin listener
        self.urls: dict[str, list] = {cid: list(urls) for cid, urls in directory.items()}
        self.committees: dict[str, list] = {cid: list(urls) for cid, urls in (committees or {}).items()}
        self._clients: dict[str, RemoteWitness] = {}
        self._standbys: dict[str, RemoteStandby] = {}
        # FREEZE is irreversible. Keep the proposed successor stable when an
        # operator retries after fewer than a quorum answered; SETTLED replies
        # can change between attempts and otherwise change its checkpoint.
        self._rotation_plans: dict[tuple, tuple[list, dict]] = {}
        self.down: set[str] = set()
        for cid in self.urls:
            self.refresh_charters(cid)

    def _tls(self, url: str) -> dict:
        """The transport settings of a client for ``url``: CA bundle and operator listener."""
        out = {}
        if self.cafile is not None:
            out["cafile"] = self.cafile
        if url.rstrip("/") in self.admin_urls:
            out["admin_url"] = self.admin_urls[url.rstrip("/")]
        return out

    @classmethod
    def from_directory(cls, d: dict, *, base: str | None = None, **kw) -> "RemoteNetwork":
        """A network from a parsed directory file (docs/WIRE.md "Files"): the flat
        ``{cid: [url]}`` form or ``{"constellations": ..., "committees": ...}``, with the optional
        ``"ca"`` (path, relative to ``base``, or PEM text) and ``"admin"`` entries."""
        d = dict(d)
        ca, admin = d.pop("ca", None), d.pop("admin", None)
        if ca is not None:
            if not isinstance(ca, str) or not ca:
                raise ValueError('directory "ca" must be a path or PEM text')
            if "-----BEGIN" not in ca:
                ca = ca if os.path.isabs(ca) or base is None else os.path.join(base, ca)
                if not os.path.isfile(ca):
                    raise ValueError(f'directory "ca": no such file: {ca}')
        if ca is not None:
            try:  # a bundle that cannot be loaded is a configuration error, not "every member is down"
                tls_client_context(ca)
            except (ssl.SSLError, OSError, ValueError) as e:
                raise ValueError(f'directory "ca": not a usable CA bundle ({getattr(e, "reason", None) or e})') from None
        if admin is not None and not (isinstance(admin, dict) and all(
                isinstance(k, str) and isinstance(v, str) for k, v in admin.items())):
            raise ValueError('directory "admin" must map witness URLs to admin URLs')
        admin_urls: dict[str, str] = {}
        for k, v in (admin or {}).items():
            try:
                public, private = split_member_url(k), split_member_url(v)
            except ValueError as e:
                raise ValueError(f'directory "admin": {e}') from None
            if k.rstrip("/") in admin_urls:
                raise ValueError(f'directory "admin": {k!r} is listed twice')
            if public.scheme == "https" and private.scheme != "https":
                # The operator token would cross the network in the clear for a member whose public
                # endpoint is TLS (the admin listener uses the same TLS settings, WIRE.md).
                raise ValueError(f'directory "admin": {k!r} is https but its admin URL {v!r} is not')
            admin_urls[k.rstrip("/")] = v
        listed = {u.rstrip("/") for part in ((d.get("constellations") or {}), (d.get("committees") or {}), d)
                  for urls in (part.values() if isinstance(part, dict) else ()) if isinstance(urls, list)
                  for u in urls if isinstance(u, str)}
        for k in admin_urls:
            if k not in listed:  # it would silently never apply (the lookup is by exact URL)
                raise ValueError(f'directory "admin": {k!r} is not a URL listed in the directory')
        kw.setdefault("cafile", ca)
        kw.setdefault("admin_urls", admin_urls)
        if "constellations" in d:
            return cls(d["constellations"], committees=d.get("committees"), **kw)
        return cls(d, **kw)

    def _standby_client(self, url: str) -> RemoteStandby | None:
        c = self._standbys.get(url)
        if c is None:
            try:
                c = self._standbys[url] = RemoteStandby(url, self.timeout, **self._tls(url))
            except Rejected:  # unreachable, refused (e.g. rate limited) or a malformed reply
                return None
        return c

    def committee(self, cid: str) -> list:
        """The reachable standby members of ``cid``'s current version."""
        return [m for m in (self._standby_client(u) for u in self.committees.get(cid, []))
                if m is not None and m.pk not in self.down]

    def _client(self, url: str) -> RemoteWitness | None:
        c = self._clients.get(url)
        if c is None:
            try:
                c = self._clients[url] = RemoteWitness(url, self.timeout, **self._tls(url))
            except Rejected:  # unreachable, refused (e.g. rate limited) or a malformed reply
                return None
        return c

    def configured(self) -> set:
        """The constellations this address book was given: the default trust of a wallet.

        Never whatever the registry learned since (from witnesses or dossiers): gossip
        admits any valid genesis chain from anyone, so learning a chain is not a reason to
        trust it.
        """
        return set(self.urls) | set(self.committees)

    def refresh_charters(self, cid: str) -> None:
        """Learn ``cid``'s charter chain and current member identities from its URLs."""
        # A successor committee may have changed while reusing the same URLs.
        # Re-read /info before using its members for mirror acks or rotation.
        for url in self.committees.get(cid, []):
            self._standbys.pop(url, None)
        for url in self.urls.get(cid, []):
            # The operator may have rotated a new member onto the same URL.
            # A cached RemoteWitness keeps its old /info key indefinitely.
            self._clients.pop(url, None)
            c = self._client(url)
            if c is None:
                continue
            try:
                chain = c.chain(cid)
            except Rejected:
                continue
            try:
                self.registry.add_chain(cid, chain)
            except (ValueError, KeyError, TypeError, AttributeError, IndexError, RecursionError):
                pass  # invalid, malformed or forked chains are ignored, never trusted

    def all_witnesses(self, cid: str) -> list:
        return [c for c in (self._client(u) for u in self.urls.get(cid, [])) if c is not None]

    def witnesses(self, cid: str) -> list:
        return [w for w in self.all_witnesses(cid) if w.pk not in self.down]

    def rotate(self, cid: str, new_urls: list, admin_token, *, committee_urls: list | None = None,
               dead_man: int | None = None, compact: bool = True, evidence: bool | None = None) -> int:
        """Rotate ``cid`` to the witnesses serving at ``new_urls``; returns the new version.

        ``evidence`` (SPEC §3.7): ``None`` carries the current charter's ``evidence`` flag over (refusing if a
        new member does not announce the feature), ``True`` sets it, ``False`` drops it.

        As ``Network.rotate``: every reachable current member freezes for the
        next charter and signs it, and every new member adopts the union of the
        evidence handed over by the members that signed. New members must be
        running and not yet joined (store created with ``init-store --adopt``). ``admin_token``
        is one token for every witness, or a dict ``{url: token}``.

        If the current version has a successor committee, its standby members get
        the members' signatures as the request and must sign too (SPEC §5.5); their
        mirror logs join the evidence. ``committee_urls`` (standby members started
        with a store from ``init-store --standby --wait``) and ``dead_man`` give the new version a
        committee, which enters standby with the same evidence.

        With ``compact`` (SPEC §5.7) and SETTLED replies from every distinct
        current charter member, the new charter adds sigils they all hold settled
        to the current checkpoint. If a reply is missing, it carries only the
        current checkpoint. Members omit checkpointed sigils from their snapshots;
        new members adopt them from the checkpoint set alone.

        Nothing a witness answers is trusted: a charter signature that does not
        verify is dropped together with its evidence. Raises ``RuntimeError`` if
        fewer than a quorum signed (the members that did sign stay frozen, as
        with ``Network.rotate``), and ``RotationIncomplete`` if the new version
        is in force but some new member or standby member has not adopted. A
        retry on this operator for the same parent charter, successor keys,
        committee and options reuses its original checkpoint and charter body.
        """
        token = admin_token.get if isinstance(admin_token, dict) else (lambda _url: admin_token)
        chain, cur = self._current(cid)
        new = [RemoteWitness(u, self.timeout, admin_token=token(u), **self._tls(u)) for u in new_urls]
        standbys, succ = self._new_committee(committee_urls, dead_man, token)
        olds = []
        for url in self.urls.get(cid, []):
            try:
                olds.append(RemoteWitness(url, self.timeout, admin_token=token(url), **self._tls(url)))
            except Rejected:
                continue
        plan_key = (cid, charter_hash(cur), tuple(w.pk for w in new), tuple(m.pk for m in standbys),
                    dead_man, compact, evidence)
        plans = getattr(self, "_rotation_plans", None)
        if plans is None:
            plans = self._rotation_plans = {}
        if plan_key in plans:
            ck, nxt = plans[plan_key]
            if ck and any("checkpoint" not in getattr(m, "features", []) for m in new + standbys):
                raise RuntimeError("a new member or standby member no longer supports the planned checkpoint")
        else:
            # A checkpoint addition must be settled at every current member that
            # may later be needed to sign. Intersecting only the available SETTLED
            # replies can freeze a minority for a binding the missing honest
            # members never settled, making the original plan impossible to finish.
            members = {w.pk: w for w in olds if w.pk in cur["witnesses"]}
            answers = settled_answers(members.values())
            all_answered = len(members) == len(cur["witnesses"]) and len(answers) == len(members)
            ck = plan_checkpoint(cur, answers, compact and all_answered)
            ck = _gate_checkpoint(ck, cur, new + standbys)
            nxt = charter_body(cur["name"], cur["version"] + 1, [w.pk for w in new], charter_hash(cur), succ,
                               checkpoint_hash(ck) if ck else None, _gate_evidence(cur, evidence, new + standbys))
            plans[plan_key] = (ck, nxt)
        committee = cur["successor"]["committee"] if cur.get("successor") is not None else []
        mirrors = []
        for url in self.committees.get(cid, []) if committee else []:
            try:
                mirrors.append(RemoteStandby(url, self.timeout, admin_token=token(url), **self._tls(url)))
            except Rejected:
                continue
        # A standby member that has signed a successor signs no other. Find out before anything is frozen:
        # members frozen for a body it refuses could never complete it.
        fenced = _fenced(mirrors, committee)
        blocked = _refuses(fenced, committee, nxt, ck)
        if blocked and compact:
            # ``succeed`` never compacts, so a takeover it left half signed has the body without compaction.
            kept = _gate_checkpoint(plan_checkpoint(cur, settled_answers(olds + mirrors), compact=False),
                                    cur, new + standbys)
            body = dict(nxt)
            body.pop("checkpoint", None)
            if kept:
                body["checkpoint"] = checkpoint_hash(kept)
            if not _refuses(fenced, committee, body, kept):
                logger.warning("standby members have signed the successor without compaction: completing that one")
                ck, nxt, blocked = kept, body, False
                plans[plan_key] = (ck, nxt)
        if blocked:
            plans.pop(plan_key, None)
            raise RuntimeError("standby members have already signed a different successor and sign no other: "
                               "nothing was frozen. Complete that one: the same new members, committee, dead_man "
                               "and evidence (compact=False if it was a takeover by succeed)")
        # Before anything is frozen: a hand-over that cannot be delivered would strand the home, and so would
        # a new member without the charters its release evidence cites.
        adopters = [w for w in new if w.pk not in cur["witnesses"]] + standbys
        got = preflight(olds, len(cur["witnesses"]), mirrors, len(committee), ck or [], MAX_ADMIN_BODY,
                        adopters=new + standbys, paged_limit=paging.MAX_HANDOVER_BYTES)
        self._charters_first(cid, cur, got, olds + mirrors, adopters)
        sigs, collected = {}, _Collected()
        for w in olds:
            accept = _accepts(w.pk, cur["witnesses"], sigs, nxt)
            try:
                w.sink = (collected, accept)
                sig, snap = w.freeze(nxt, ck)
            except Rejected:  # includes Unreachable
                continue
            if accept(sig):
                sigs[w.pk] = sig
                collected.take(snap)
        if len(sigs) < quorum(len(cur["witnesses"])):
            raise RuntimeError("not enough live witnesses to rotate")
        frozen = set(sigs)
        if cur.get("successor") is not None:
            csigs = self._committee_sign(cid, cur, nxt, dict(sigs), collected, token, ck)
            if len(csigs) < quorum(len(cur["successor"]["committee"])):
                raise RuntimeError("not enough live standby members to sign the rotation")
            sigs.update(csigs)
        try:
            return self._install(cid, chain, cur, nxt, sigs, collected, new, frozen, standbys,
                                 list(new_urls), list(committee_urls or []), ck, olds + mirrors)
        finally:
            plans.pop(plan_key, None)

    def succeed(self, cid: str, new_urls: list, admin_token, *, committee_urls: list | None = None,
                dead_man: int | None = None, evidence: bool | None = None) -> int:
        """Dead-man takeover of ``cid`` (SPEC §5.5); returns the new version.

        The current version's standby members sign the next charter alone, each
        only if the dead-man condition holds for it; the new members adopt from
        their mirror logs. Raises ``RuntimeError`` without a quorum of signatures.
        """
        token = admin_token.get if isinstance(admin_token, dict) else (lambda _url: admin_token)
        chain, cur = self._current(cid)
        if cur.get("successor") is None:
            raise ValueError("this version names no successor committee")
        new = [RemoteWitness(u, self.timeout, admin_token=token(u), **self._tls(u)) for u in new_urls]
        standbys, succ = self._new_committee(committee_urls, dead_man, token)
        # Alone, the committee carries exactly the version's checkpoint (SPEC §5.7).
        members = []
        for url in self.committees.get(cid, []):
            try:
                members.append(RemoteStandby(url, self.timeout, admin_token=token(url), **self._tls(url)))
            except Rejected:
                continue
        ck = _gate_checkpoint(plan_checkpoint(cur, settled_answers(members), compact=False), cur, new + standbys)
        nxt = charter_body(cur["name"], cur["version"] + 1, [w.pk for w in new], charter_hash(cur), succ,
                           checkpoint_hash(ck) if ck else None, _gate_evidence(cur, evidence, new + standbys))
        committee = cur["successor"]["committee"]
        mirrors = []
        for url in self.committees.get(cid, []):
            try:
                mirrors.append(RemoteStandby(url, self.timeout, admin_token=token(url), **self._tls(url)))
            except Rejected:
                continue
        # Before the dry run, not after it: nothing slow may come between that answer and SUCCEED.
        got = preflight([], len(cur["witnesses"]), mirrors, len(committee), ck or [], MAX_ADMIN_BODY,
                        succession=True, adopters=new + standbys, paged_limit=paging.MAX_HANDOVER_BYTES)
        self._charters_first(cid, cur, got, mirrors, new + standbys)
        # Two phases: a member that signs fences at once (SPEC §5.5), so asking members one by
        # one could fence a minority and leave a live home unable to collect an ack quorum.
        # First ask each (read-only) whether it considers the version dead; send SUCCEED only
        # if a quorum does. (A member's view can still change in between; a successor body
        # some member signed must then be completed, never abandoned.)
        agree = set()
        for url in self.committees.get(cid, []):
            try:
                m = RemoteStandby(url, self.timeout, **self._tls(url))
                info = m.info()
            except Rejected:
                continue
            if (m.pk in committee and isinstance(info, dict) and info.get("dead") is True
                    and info.get("version") == cur["version"]):
                agree.add(m.pk)
        if len(agree) < quorum(len(committee)):
            raise RuntimeError("not enough standby members agree the version is dead")
        collected = _Collected()
        sigs = self._committee_sign(cid, cur, nxt, {}, collected, token, ck)
        if len(sigs) < quorum(len(committee)):
            if sigs:
                # Those members signed and fenced: they never acknowledge anything for this version again,
                # so a home without a quorum of acknowledgements cannot vote until this successor exists.
                raise RuntimeError(f"only {len(sigs)} of {quorum(len(committee))} standby members needed signed "
                                   "this successor and are now fenced; the home cannot vote until this same "
                                   "successor (same new members, committee, dead_man and evidence) is completed, "
                                   "by a retry of succeed or cooperatively by rotate with compact=False; never "
                                   "abandon it (SPEC §5.5)")
            raise RuntimeError("not enough standby members agree the version is dead")
        return self._install(cid, chain, cur, nxt, sigs, collected, new, set(), standbys,
                             list(new_urls), list(committee_urls or []), ck, mirrors)

    def handover_report(self, cid: str, admin_token) -> dict:
        """How large the next hand-over of ``cid`` would be (``sigil/handover.py``); changes nothing."""
        token = admin_token.get if isinstance(admin_token, dict) else (lambda _url: admin_token)
        cur = self._current(cid)[1]
        committee = cur["successor"]["committee"] if cur.get("successor") is not None else []
        groups = []
        for cls, urls in ((RemoteWitness, self.urls.get(cid, [])),
                          (RemoteStandby, self.committees.get(cid, []) if committee else [])):
            group = []
            for url in urls:
                try:
                    group.append(cls(url, self.timeout, admin_token=token(url), **self._tls(url)))
                except Rejected:
                    continue
            groups.append(group)
        return report(groups[0], len(cur["witnesses"]), groups[1], len(committee), [], MAX_ADMIN_BODY,
                      paging.MAX_HANDOVER_BYTES)

    def probe(self, cid: str, admin_token) -> int:
        """Have each standby challenge members; return a count only if all answered."""
        token = admin_token.get if isinstance(admin_token, dict) else (lambda _url: admin_token)
        n = 0
        for url in self.committees.get(cid, []):
            n += RemoteStandby(url, self.timeout, admin_token=token(url), **self._tls(url)).probe(self.urls.get(cid, []))
        return n

    def _current(self, cid: str) -> tuple[list, dict]:
        self.refresh_charters(cid)
        chain = self.registry.chain(cid)
        if not chain:
            raise ValueError(f"unknown constellation {cid[:12]}")
        return chain, chain[-1]["body"]

    def _new_committee(self, urls, dead_man, token) -> tuple[list, dict | None]:
        if not urls:
            return [], None
        if dead_man is None:
            raise ValueError("a new committee needs a dead_man period")
        standbys = [RemoteStandby(u, self.timeout, admin_token=token(u), **self._tls(u)) for u in urls]
        return standbys, successor_clause([m.pk for m in standbys], dead_man)

    def _committee_sign(self, cid, cur, nxt, member_sigs, collected, token, ck=None) -> dict:
        out = {}
        committee = cur["successor"]["committee"]
        for url in self.committees.get(cid, []):
            try:
                m = RemoteStandby(url, self.timeout, admin_token=token(url), **self._tls(url))
                accept = _accepts(m.pk, committee, out, nxt)
                m.sink = (collected, accept)
                sig, snap = m.succeed(nxt, member_sigs, ck)
            except Rejected:  # includes Unreachable
                continue
            if accept(sig):
                out[m.pk] = sig
                collected.take(snap)
        return out

    # ------------------------------------------------- the charters release evidence cites
    # An adopter or standby member keeps a release entry only if it can verify its death proof, which needs
    # the charter of the constellation the proof is from. Without it the binding stays and the coin is stuck.

    def _fetch_chains(self, cids, sources: list) -> dict:
        """``{cid: chain}`` for those of ``cids`` that we or one of ``sources`` can serve: the longest chain
        that verifies and extends what we know. Nothing here is trusted by this network's wallets."""
        out = {}
        for c in sorted(cids):
            known = Registry()
            best = self.registry.chain(c)
            try:
                known.add_chain(c, best)
            except (ValueError, KeyError, TypeError, AttributeError):
                continue
            for src in sources:
                try:
                    known.add_chain(c, src.chain(c))     # longer, valid, and no fork: taken
                except (Rejected, ValueError, KeyError, TypeError, AttributeError):
                    continue
            if known.chain(c):
                out[c] = known.chain(c)
        return out

    def _give_chains(self, url: str, chains: dict, cited) -> str | None:
        """Gossip ``chains`` to the daemon at ``url``. What stops it from holding those of ``cited``, or None.
        A failure that concerns none of them is only logged: ADOPT refuses a version it does not know."""
        items = list(chains.items())
        try:
            client = RemoteWitness(url, self.timeout, **self._tls(url))
            for k in range(0, len(items), 32):
                client.gossip({"charters": dict(items[k:k + 32])})
            missing = [c for c in cited if len(client.chain(c)) < len(chains[c])]
        except Rejected as e:       # includes Unreachable
            if cited:
                return str(e)
            logger.warning("%s did not take the new charter: %s", url, e)
            return None
        if missing:
            return "did not take the charter of " + ", ".join(c[:12] for c in missing)
        return None

    def _charters_first(self, cid: str, cur: dict, reports: tuple, sources: list, adopters: list) -> None:
        """Before anything is frozen or fenced: get the chains the members say their release evidence cites,
        and give them to the new members. Raises ``RuntimeError`` if that cannot be done.

        A constellation that only *f* or fewer members name and nobody serves is a faulty member's word
        against the rest, and does not block."""
        committee = cur["successor"]["committee"] if cur.get("successor") is not None else []
        named: dict = {}
        for group, bound in zip(reports, (faults(len(cur["witnesses"])), faults(len(committee)) if committee else 0)):
            count: dict = {}
            for r in group:
                for c in set(r["homes"]):
                    count[c] = count.get(c, 0) + 1
            for c, k in count.items():
                if c != cid:
                    named[c] = named.get(c, False) or k > bound
        chains = self._fetch_chains(named, sources)
        absent = [c for c, many in named.items() if c not in chains]
        needed = [c for c in absent if named[c]]
        if needed:
            raise RuntimeError("no member serves the charter of " + ", ".join(c[:12] for c in sorted(needed))
                               + ", which release evidence of this home cites: nothing was frozen or fenced")
        for c in sorted(absent):
            logger.warning("no charter for %s, which a member's release evidence names", c[:12])
        if chains:
            for m in adopters:
                why = self._give_chains(m.url, chains, list(chains))
                if why is not None:
                    raise RuntimeError(f"{m.url} cannot be given the charters release evidence cites ({why}): "
                                       "nothing was frozen or fenced")

    def _install(self, cid, chain, cur, nxt, sigs, collected, new, frozen, standbys, new_urls,
                 committee_urls, ck=None, sources=()) -> int:
        new_chain = chain + [{"body": nxt, "sigs": sigs}]
        self.registry.add_chain(cid, new_chain)
        # Everyone involved learns the new version (gossip admits it only if it verifies), and the chains the
        # handed-over death proofs cite.
        everyone = self.urls.get(cid, []) + new_urls + self.committees.get(cid, []) + committee_urls
        cited = self._fetch_chains(collected.homes - {cid}, list(sources))
        for c in sorted(collected.homes - {cid} - set(cited)):
            logger.warning("no charter for %s, which handed-over release evidence cites", c[:12])
        chains = {cid: new_chain, **cited}
        unready = {}
        for url in dict.fromkeys(everyone):
            why = self._give_chains(url, chains, list(cited))
            if why is not None:
                unready[url] = why
                logger.warning("%s did not get the charters of version %s: %s", url, nxt["version"], why)
        pending = []
        joiners = []
        for w in new:
            if w.pk in cur["witnesses"] and w.pk not in frozen:
                pending.append(w.url)  # a re-used key must bring its own votes (SPEC §5.4)
                continue
            joiners.append((w, w.adopt))
        joiners += [(m, m.enter) for m in standbys]
        # Pages only if every one of them takes pages and one request would be more than a page.
        chunked = (collected.size > paging.PAGE_BYTES
                   and all(paging.FEATURE in getattr(m, "features", []) for m, _ in joiners))
        pages = merged = None
        if chunked:
            pages = collected.pages(max(paging.PAGE_BYTES, collected.size // (paging.MAX_PAGES // 2)))
        elif joiners:
            merged = [collected.snapshot()]     # what an adopter takes from them, sent once
        for m, join in joiners:
            if m.url.rstrip("/") in [u.rstrip("/") for u in unready]:
                pending.append(m.url)           # joining without them would drop evidence for good
                continue
            try:
                if chunked:
                    m.handover(cid, nxt["version"], charter_hash(nxt), pages, ck)
                else:
                    join(cid, nxt["version"], merged, ck)
            except Rejected as e:
                logger.warning("%s has not joined version %s: %s", m.url, nxt["version"], e)
                pending.append(m.url)
        for url in everyone:
            self._clients.pop(url, None)
            self._standbys.pop(url, None)
        self.urls[cid] = new_urls
        self.committees[cid] = committee_urls
        self.last_handover = (collected.whole, ck or [])  # for measurements (the soak test)
        if pending:
            e = RotationIncomplete(nxt["version"], pending)
            e.checkpoint = ck  # what a late ADOPT must be given with the snapshots
            e.handover = collected
            raise e
        return nxt["version"]

    def find_votes(self, sigil: str) -> list:
        out = []
        for cid in self.urls:
            for w in self.witnesses(cid):
                try:
                    out.extend(w.status(sigil)["votes"])
                except Rejected:
                    pass
        return out
