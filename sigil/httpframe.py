"""The request framing every Sigil HTTP server accepts (docs/WIRE.md "Request framing").

``http.server`` reads a request leniently, and differently from hyper (which the Rust witness uses):
it ignores ``Transfer-Encoding``, folds header lines, takes a head cut off by EOF, runs a body cut
short of its ``Content-Length``. ``StrictHandler`` therefore reads and judges the raw head itself.
``rust/sigil-witness/src/framing.rs`` holds the same rules in the same order with the same
refusals; change both together (``tests/integration/test_wire_framing.py`` compares them).

One request is served per connection, so no two parties can disagree on where a second one starts.
"""

import http.client
import json
import socket
import time
from http.server import BaseHTTPRequestHandler

MAX_HEAD = 16 << 10          # request line, header lines and the closing empty line
MAX_HEADERS = 64             # header lines
MAX_LENGTH_DIGITS = 10       # of a Content-Length: more than any limit, far less than a parser overflows at
LINGER_SECONDS = 1.0         # how long, after a reply, what the client still sends is read and dropped
LINGER_BYTES = 4 << 20       # and how much of it
# An authorised operator's large body (FREEZE, ADOPT, ...) may take longer than ``timeout``: each read
# must still make progress within ``timeout``, and the whole body must arrive within
# ``timeout + length / MIN_BODY_RATE``. 64 KiB/s (512 kbit/s) puts a full 256 MiB hand-over at 4126 s.
MIN_BODY_RATE = 64 << 10

_TOKEN = frozenset(b"!#$%&'*+-.^_`|~0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz")
# RFC 3986 pchar, "/" and "?": no "#", space, control or non-ASCII byte, none of "<>\^`{|}
_TARGET = frozenset(b"-._~!$&'()*+,;=:@/?%0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz")
_DIGITS = frozenset(b"0123456789")
_SINGLE = ("content-length", "host", "authorization", "expect")
_REASON = {400: "Bad Request", 404: "Not Found", 405: "Method Not Allowed", 411: "Length Required",
           417: "Expectation Failed", 431: "Request Header Fields Too Large", 505: "HTTP Version Not Supported"}


class Refused(Exception):
    """A request head outside the rules: the status and message of the reply."""

    def __init__(self, status: int, message: str, head: bool = False):
        super().__init__(message)
        self.status, self.message, self.head = status, message, head


class BodyError(ValueError):
    """The body the head declared did not arrive."""


def head_end(data: bytes, start: int = 0) -> tuple[int | None, int]:
    """Scan ``data`` from ``start`` (the beginning of a line) for the empty line that ends a head.

    Returns ``(length of the head or None if it is not complete, where to resume)``. ``Refused`` for a
    line feed without a carriage return, an empty line before the request line, or a head too long."""
    while True:
        i = data.find(b"\n", start)
        if i < 0 or i >= MAX_HEAD:
            if i >= MAX_HEAD or len(data) >= MAX_HEAD:
                raise Refused(431, "request head too large")
            return None, start
        if i == start or data[i - 1] != 0x0D:
            raise Refused(400, "bare line feed")
        if i == start + 1:  # an empty line
            if start == 0:
                raise Refused(400, "malformed request line")
            return i + 1, i + 1
        start = i + 1


def parse_head(head: bytes) -> tuple[str, str, str, list]:
    """``(method, target, version, [(name, value)])`` of a complete head, or ``Refused``."""
    lines = head[:-4].split(b"\r\n")
    parts = lines[0].split(b" ")
    is_head = parts[0] == b"HEAD"

    def no(status, message):
        return Refused(status, message, is_head)

    if len(parts) != 3 or not parts[0] or not _TOKEN.issuperset(parts[0]):
        raise no(400, "malformed request line")
    method, target, version = parts
    if not (len(version) == 8 and version.startswith(b"HTTP/") and version[5] in _DIGITS and version[6] == 0x2E
            and version[7] in _DIGITS):
        raise no(400, "malformed request line")
    if version not in (b"HTTP/1.0", b"HTTP/1.1"):
        raise no(505, "HTTP version not supported")
    if method not in (b"GET", b"POST"):
        raise no(405, "method not allowed")
    if not target.startswith(b"/") or not _TARGET.issuperset(target):
        raise no(400, "malformed request target")
    path, mark, _ = target.partition(b"?")
    if b"%" in path or (method == b"POST" and mark):
        raise no(404, "unknown path")
    if len(lines) - 1 > MAX_HEADERS:
        raise no(431, "too many header fields")
    headers = []
    for line in lines[1:]:
        name, colon, value = line.partition(b":")
        if not colon or not name or not _TOKEN.issuperset(name):
            raise no(400, "malformed header line")
        if any((c < 0x20 and c != 0x09) or c == 0x7F for c in value):
            raise no(400, "malformed header line")
        headers.append((name.decode("ascii"), value.strip(b" \t").decode("latin-1")))
    seen: dict = {}
    for name, value in headers:
        seen.setdefault(name.lower(), []).append(value)
    if "transfer-encoding" in seen:
        raise no(400, "Transfer-Encoding is not supported")
    for name in _SINGLE:
        if len(seen.get(name, ())) > 1:
            raise no(400, f"repeated {name} header")
    if version == b"HTTP/1.1" and "host" not in seen:
        raise no(400, "missing host header")
    length = seen.get("content-length", [None])[0]
    if length is not None and not (0 < len(length) <= MAX_LENGTH_DIGITS and _DIGITS.issuperset(length.encode("latin-1"))):
        raise no(400, "bad Content-Length")
    if method == b"POST" and length is None:
        raise no(411, "Content-Length required")
    if method == b"GET" and length is not None and length.strip("0"):
        raise no(400, "GET takes no body")
    expect = seen.get("expect", [None])[0]
    if expect is not None and version == b"HTTP/1.1" and expect.lower() != "100-continue":
        raise no(417, "expectation not supported")
    return method.decode(), target.decode(), version.decode(), headers


class StrictHandler(BaseHTTPRequestHandler):
    """``BaseHTTPRequestHandler`` with the framing above: ``do_GET`` or ``do_POST`` for one request.

    ``self.headers``, ``self.path``, ``self.command`` and ``self.request_version`` are set as usual;
    a body is read with ``read_body`` (never from ``rfile``). Set ``timeout`` in the subclass."""

    protocol_version = "HTTP/1.1"

    def handle_one_request(self):
        self.close_connection = True
        self._rest, self._continued = b"", False
        self.command, self.requestline, self.request_version = "", "", "HTTP/1.1"
        self._deadline = time.monotonic() + self.timeout
        try:
            try:
                head = self._read_head()
                if head is None:  # closed, or silent for too long: nothing to answer
                    return
                method, target, version, headers = parse_head(head)
            except Refused as e:
                self._refuse(e)
            else:
                self.command, self.path, self.request_version = method, target, version
                self.requestline = f"{method} {target} {version}"
                self.protocol_version = version
                self.headers = http.client.HTTPMessage()
                for name, value in headers:
                    self.headers[name] = value
                (self.do_GET if method == "GET" else self.do_POST)()
            self.wfile.flush()
            self._linger()
        except OSError:  # the client is gone or stalled
            pass

    def _recv(self, limit: int) -> bytes:
        """Up to ``limit`` bytes, all of the request's waiting within one deadline; ``b""`` at EOF."""
        left = self._deadline - time.monotonic()
        if left <= 0:
            raise TimeoutError("request not received in time")
        self.connection.settimeout(left)
        try:
            return self.rfile.read1(limit)
        finally:
            self.connection.settimeout(self.timeout)

    def _read_head(self) -> bytes | None:
        data, start = b"", 0
        while True:
            chunk = self._recv(4096)
            if not chunk:
                return None  # a head cut off by EOF is not a request
            data += chunk
            end, start = head_end(data, start)
            if end is not None:
                self._rest = data[end:]
                return data[:end]

    def declared_length(self) -> int:
        """The ``Content-Length`` (0 if none); the head's check left at most ten ASCII digits."""
        return int(self.headers.get("Content-Length", "0"))

    def read_body(self, n: int, patient: bool = False) -> bytes:
        """The first ``n`` bytes of the body (``n`` at most the declared length), or ``BodyError``.

        The whole body must arrive within ``timeout``; with ``patient`` (an authorised operator's
        evidence) each read has ``timeout`` and the whole body ``timeout + n / MIN_BODY_RATE``.
        ``100 Continue`` is sent here, when asked for."""
        if (n and not self._continued and self.request_version == "HTTP/1.1"
                and self.headers.get("Expect") is not None):
            self._continued = True
            self.wfile.write(b"HTTP/1.1 100 Continue\r\n\r\n")
            self.wfile.flush()
        self._deadline = time.monotonic() + self.timeout
        overall = self._deadline + n / MIN_BODY_RATE
        chunks, self._rest = [self._rest[:n]], self._rest[n:]
        left = n - len(chunks[0])
        try:
            while left > 0:
                if patient:
                    self._deadline = min(overall, time.monotonic() + self.timeout)
                chunk = self._recv(min(left, 1 << 16))
                if not chunk:
                    raise BodyError("body shorter than Content-Length")
                chunks.append(chunk)
                left -= len(chunk)
        except TimeoutError:
            raise BodyError("body not received in time") from None
        return b"".join(chunks)

    def _answering(self):
        if answered := getattr(self.server, "answered", None):
            answered(self.request, self.client_address)

    def end_headers(self):
        self._answering()
        self.send_header("Connection", "close")
        super().end_headers()

    def _refuse(self, e: Refused):
        data = json.dumps({"error": "bad_request", "message": e.message, "vote": None}).encode()
        lines = [f"HTTP/1.1 {e.status} {_REASON[e.status]}", "Content-Type: application/json",
                 f"Content-Length: {len(data)}", "Connection: close"]
        if e.status == 405:
            lines.append("Allow: GET, POST")
        self._answering()
        self.wfile.write(("\r\n".join(lines) + "\r\n\r\n").encode() + (b"" if e.head else data))

    def _linger(self):
        """Say we are done, then read and drop what the client still sends (bounded): closing on
        unread bytes would reset the connection and could cost the client the reply."""
        try:
            raw = self.connection
            raw.shutdown(socket.SHUT_WR)
            end, seen = time.monotonic() + LINGER_SECONDS, 0
            while seen < LINGER_BYTES and (left := end - time.monotonic()) > 0:
                raw.settimeout(left)
                chunk = raw.recv(1 << 16)
                if not chunk:
                    break
                seen += len(chunk)
        except OSError:
            pass
