"""Admission control for a witness on the open network (docs/WIRE.md "Admission control").

Stamps (``sigil.stamps``) price a witness's attention, but they are opt-in and
only as strong as the payment behind them (``/v0/sell_stamp`` is an operator
call; the stamp desk, ``sigil.deskd``, sells stamps for a Sigil payment). A witness
listening on a non-loopback address therefore limits every client by default:

* a **token bucket per client** (``RateLimiter``): ``rate`` requests per second,
  bursts of up to ``burst``. The client is its IPv4 address or its IPv6 /64
  (one subscriber usually holds a whole /64). A request over the limit is
  answered HTTP 429 ``rejected`` before its body is read: the witness's state
  never sees it, so a refusal can only cost liveness, never safety (declining to
  vote is abstention, SPEC §5);
* **connection caps**: at most ``MAX_CONNECTIONS`` open connections in all and
  ``MAX_CLIENT_CONNECTIONS`` per client, and an idle connection is closed after
  ``IDLE_TIMEOUT`` seconds, so slow or silent clients cannot pin threads or
  file descriptors.

A witness listening on loopback (tests, a local testnet) has no rate limit unless
asked for one; ``--rate-limit 0`` turns it off anywhere. The Rust witness
(``rust/sigil-witness/src/ratelimit.rs``) implements the same rules with the same
defaults, bit for bit (``tests/vectors.rs`` replays this module's verdicts).
"""

import ipaddress
import math
import threading
import time
from collections import OrderedDict

DEFAULT_RATE = 20.0          # requests per second per client
DEFAULT_BURST = 100          # tokens a client may save up
STAMPLESS_CLIENT_RATE = 0.5  # unstamped seal requests (SPEC §5.1 step 4b) per second per client, a stamped witness
STAMPLESS_CLIENT_BURST = 8
MAX_CLIENTS = 65_536         # buckets kept; the least recently seen is forgotten first
MAX_CONNECTIONS = 256        # open connections in all
MAX_CLIENT_CONNECTIONS = 16  # open connections per client (with a rate limit)
IDLE_TIMEOUT = 30.0          # seconds a connection may wait for the client


def client_key(host: str) -> str:
    """The client a request is counted against: an IPv4 address or an IPv6 /64."""
    try:
        ip = ipaddress.ip_address(host)
    except ValueError:
        return host
    if ip.version == 6:
        if ip.ipv4_mapped is not None:
            return str(ip.ipv4_mapped)
        return f"{ipaddress.IPv6Network((int(ip) >> 64 << 64, 64)).network_address}/64"
    return str(ip)


def is_loopback(host: str) -> bool:
    """Does a listen address only accept connections from this machine?"""
    if host == "localhost":
        return True
    try:
        return ipaddress.ip_address(host).is_loopback
    except ValueError:
        return False


MAX_FORWARDED = 32            # entries of X-Forwarded-For read; a longer chain is not trusted at all
FORWARDED_HEADER = "X-Forwarded-For"


def _ip(text: str):
    """An IP address from ``text`` (an IPv6 one may be bracketed), IPv4-mapped IPv6 as IPv4; else None."""
    text = text.strip()
    if text.startswith("[") and text.endswith("]"):
        text = text[1:-1]
    try:
        ip = ipaddress.ip_address(text)
    except ValueError:
        return None
    return ip.ipv4_mapped if ip.version == 6 and ip.ipv4_mapped is not None else ip


class TrustedProxies:
    """Reverse proxies whose ``X-Forwarded-For`` the daemon believes (``--trusted-proxy CIDR``, docs/WIRE.md).

    Behind a proxy every request arrives from the proxy's address, so without this all clients share one
    rate-limit bucket (and one starter allowance at the stamp desk). The header is read **only** when the
    connection's peer is inside a listed network; from any other peer it is ignored, so a client that
    reaches the daemon directly cannot choose its own identity. Of a trusted peer's header the entries are
    taken from the right, skipping trusted proxies; the first address outside them is the client (what
    a proxy appended is trustworthy, what the client wrote to its left is not). A header that is absent,
    longer than ``MAX_FORWARDED`` entries or has an entry that is not an IP address is not guessed at: the
    client is the proxy itself. A network of every address (``/0``) is refused: it would trust everyone.
    """

    def __init__(self, cidrs=()):
        nets = []
        for c in cidrs:
            try:
                net = ipaddress.ip_network(c, strict=True)
            except ValueError as e:
                raise ValueError(f"--trusted-proxy {c!r}: {e}") from None
            if net.prefixlen == 0:
                raise ValueError(f"--trusted-proxy {c!r}: a network of every address would let any client "
                                 "choose its identity")
            nets.append(net)
        self.nets = tuple(nets)

    def __bool__(self) -> bool:
        return bool(self.nets)

    def _trusted(self, ip) -> bool:
        return any(ip.version == n.version and ip in n for n in self.nets)

    def is_proxy(self, host: str) -> bool:
        ip = _ip(host)
        return ip is not None and self._trusted(ip)

    def client(self, peer: str, forwarded=()) -> str:
        """The host a request from ``peer`` is counted against; ``forwarded`` are its header values."""
        ip = _ip(peer)
        if ip is None or not self._trusted(ip):
            return peer
        entries = [e for value in forwarded for e in value.split(",")]
        if not entries or len(entries) > MAX_FORWARDED:
            return peer
        for entry in reversed(entries):
            hop = _ip(entry)
            if hop is None:
                return peer
            if not self._trusted(hop):
                return str(hop)
        return peer


class RateLimiter:
    """A token bucket per client key.

    A full bucket holds ``burst`` tokens; it refills at ``rate`` tokens per
    second and each request takes one. Forgetting a bucket gives that client a
    full one, so evicting the least recently seen when ``max_clients`` are
    tracked can only ever favour the evicted client: an attacker with many
    addresses gains nothing it would not get from fresh addresses anyway.
    """

    def __init__(self, rate: float = DEFAULT_RATE, burst: int = DEFAULT_BURST, *,
                 clock=time.monotonic, max_clients: int = MAX_CLIENTS):
        if not rate > 0 or burst < 1:
            raise ValueError("rate must be positive and burst at least 1")
        self.rate, self.burst = float(rate), float(burst)
        self.clock = clock
        self.max_clients = max_clients
        self._buckets: OrderedDict[str, tuple[float, float]] = OrderedDict()
        self._lock = threading.Lock()

    def admit(self, key: str, now: float | None = None, *, keep: int = 0) -> int:
        """Take one token for ``key``, if that leaves at least ``keep`` of them (for those asked with a smaller
        ``keep``). Returns 0 if admitted, else the seconds to wait."""
        with self._lock:
            now = self.clock() if now is None else now
            tokens, last = self._buckets.pop(key, (self.burst, now))
            tokens = min(self.burst, tokens + max(0.0, now - last) * self.rate)
            wait = 0
            if tokens >= 1.0 + keep:
                tokens -= 1.0
            else:
                wait = max(1, math.ceil((1.0 + keep - tokens) / self.rate))
            self._buckets[key] = (tokens, now)
            while len(self._buckets) > self.max_clients:
                self._buckets.popitem(last=False)
            return wait

    def refund(self, key: str) -> None:
        """Give back a token ``admit`` took for ``key``, for a request that turned out not to count."""
        with self._lock:
            if key in self._buckets:
                tokens, last = self._buckets[key]
                self._buckets[key] = (min(self.burst, tokens + 1.0), last)

    def __len__(self) -> int:
        return len(self._buckets)


class ConnectionLimiter:
    """Counts open connections, in all and per client. A connection whose reply is on its way out
    (``answered``) no longer counts against its client's cap, so that the client's next call, on a
    new connection, is not refused while the old one closes; at most ``per_client`` of those are set
    aside per client, and all of them count against the total until released."""

    def __init__(self, total: int = MAX_CONNECTIONS, per_client: int | None = MAX_CLIENT_CONNECTIONS):
        self.total, self.per_client = total, per_client
        self._open: dict[str, int] = {}
        self._draining: dict[str, int] = {}
        self._n = 0
        self._lock = threading.Lock()

    def acquire(self, key: str, capped: bool = True) -> bool:
        """A slot for ``key``; ``capped=False`` (a trusted proxy: all its clients share its address)
        skips the per-client cap, never the total."""
        with self._lock:
            if self._n >= self.total or (capped and self.per_client is not None
                                         and self._open.get(key, 0) >= self.per_client):
                return False
            self._n += 1
            self._open[key] = self._open.get(key, 0) + 1
            return True

    def answered(self, key: str) -> bool:
        """Take one of ``key``'s connections out of its per-client count; ``False`` if too many are
        already set aside. If ``True``, pass ``answered=True`` when releasing it."""
        with self._lock:
            if self.per_client is not None and self._draining.get(key, 0) >= self.per_client:
                return False
            self._draining[key] = self._draining.get(key, 0) + 1
            self._drop(self._open, key)
            return True

    def release(self, key: str, answered: bool = False) -> None:
        with self._lock:
            self._n -= 1
            self._drop(self._draining if answered else self._open, key)

    @staticmethod
    def _drop(counts: dict, key: str) -> None:
        left = counts.get(key, 1) - 1
        if left:
            counts[key] = left
        else:
            counts.pop(key, None)
