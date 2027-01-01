"""Request framing: both witnesses answer the same bytes the same way (docs/WIRE.md "Request framing").

Raw sockets, one corpus, a Rust and a Python process holding the same key (witness, standby member and
a pair with an operator-only listener). Every case states the status both must answer; both must answer
once, close the connection and give the same body. Also here: the stamp desk and auditor servers (Python
only) refuse the same framing, and both daemons refuse the same operator files at start.
"""

import json
import os
import re
import select
import socket
import subprocess
import sys
import threading
import time
import unittest

from sigil.auditor import AuditorServer
from sigil.desk import DeskServer

from tests.integration.compat_harness import (ROOT, RUST_BIN, Daemon, env, free_port, make_tmpdir,
                                              new_constellation, requires_rust, wait_http, write_token)

SIGIL = b'{"sigil":"' + b"0" * 64 + b'"}'
HOST = b"Host: x\r\n"
KINDS = ("rust", "python")


def request(method=b"POST", target=b"/v0/status", headers=b"", body=None, *, version=b"1.1", length=True, host=HOST):
    """A request; ``length`` is True (the body's), False (no header) or the header's value."""
    body = (SIGIL if method == b"POST" else b"") if body is None else body
    head = host + headers
    if length is True and (body or method == b"POST"):
        head += b"Content-Length: %d\r\n" % len(body)
    elif length is not True and length is not False:
        head += b"Content-Length: " + length + b"\r\n"
    return method + b" " + target + b" HTTP/" + version + b"\r\n" + head + b"\r\n" + body


def get(target, headers=b"", **kw):
    return request(b"GET", target, headers, **kw)


def chunked(body):
    return b"%x\r\n" % len(body) + body + b"\r\n0\r\n\r\n"


def exchange(port: int, data: bytes, *, half_close: bool = False, pieces: tuple = (), every: float = 0.1,
             watch: bool = False, timeout: float = 10):
    """Send ``data`` (then ``pieces``, one each ``every`` seconds), read to the end: ``(bytes, whether the
    server closed)``. With ``watch``, stop sending once the server has something to say."""
    out, closed = b"", False
    with socket.create_connection(("127.0.0.1", port), timeout=timeout) as s:
        try:
            s.sendall(data)
            for p in pieces:
                if not watch:
                    time.sleep(every)
                elif select.select([s], [], [], every)[0]:
                    break   # answered already
                s.sendall(p)
            if half_close:
                s.shutdown(socket.SHUT_WR)
        except (BrokenPipeError, ConnectionResetError):
            pass  # refused while we were still sending: the reply is what counts
        try:
            while chunk := s.recv(65536):
                out += chunk
            closed = True
        except ConnectionResetError:
            closed = True
        except TimeoutError:
            pass
    return out, closed


def replies(raw: bytes) -> list:
    """``[(status line, headers, body)]`` of every response in ``raw``."""
    out = []
    for part in re.split(rb"(?=HTTP/1\.[01] \d{3} )", raw):
        if part:
            head, _, body = part.partition(b"\r\n\r\n")
            lines = head.split(b"\r\n")
            headers = {k.strip().lower(): v.strip() for k, _, v in (h.partition(b":") for h in lines[1:])}
            out.append((lines[0], headers, body))
    return out


@requires_rust
class WireFramingTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        d = cls.dir = make_tmpdir(cls, "framing")
        cls.token, cls.token_file = write_token(d)
        c = new_constellation(d, "framing", 4, committee=4, dead_man=3600)
        cls.c = c

        def twins(name, key, role="witness", admin=False):
            out = {}
            for kind in KINDS:
                args = ["--admin-token", cls.token_file]
                if admin:
                    args += ["--admin-port", str(free_port("127.0.0.1"))]
                out[kind] = Daemon(kind, key, c["registry"], c["cid"],
                                   os.path.join(d, f"{name}-{kind}.{'redb' if kind == 'rust' else 'db'}"),
                                   os.path.join(d, f"{name}-{kind}.log"), role=role, args=args)
            return out

        cls.plain = twins("plain", c["keys"][0])
        cls.standby = twins("standby", c["committee"][0], role="standby")
        cls.admin = twins("admin", c["keys"][1], admin=True)
        every = [dmn for t in (cls.plain, cls.standby, cls.admin) for dmn in t.values()]
        for dmn in every:
            dmn.start(wait=False)
            cls.addClassCleanup(dmn.stop)
        for dmn in every:
            wait_http(dmn.url, proc=dmn.proc, log=dmn.log)

    # ------------------------------------------------------------ the comparison

    def answer(self, port, data, **kw):
        """One reply, normalised: ``(status, version, body)``; None for a silent close."""
        raw, closed = exchange(port, data, **kw)
        self.assertTrue(closed, f"connection left open after {raw[:200]!r}")
        found = replies(raw)
        interim = [r for r in found if r[0].split()[1] == b"100"]
        found = [r for r in found if r not in interim]
        self.assertLessEqual(len(found), 1, f"more than one reply: {raw[:400]!r}")
        if not found:
            return None
        line, headers, body = found[0]
        version, status = line.split()[:2]
        self.assertEqual(headers.get(b"connection", b"close" if version == b"HTTP/1.0" else b"").lower(), b"close", raw)
        if body:
            self.assertEqual(int(headers[b"content-length"]), len(body), raw)
            body = json.loads(body)
            if isinstance(body.get("ok"), dict):
                body["ok"].pop("desk_auth", None)
        return int(status), version.decode() + (" 100" if interim else ""), body

    def check(self, name, data, status, *, twins=None, admin=False, message=None, parser=False, **kw):
        """Both daemons answer ``data`` with ``status`` (None: nothing) and the same body."""
        twins = twins or self.plain
        got = {}
        for kind in KINDS:
            port = twins[kind].admin_port if admin else twins[kind].port
            try:
                got[kind] = self.answer(port, data, **kw)
            except (AssertionError, ValueError, KeyError) as e:
                got[kind] = f"{type(e).__name__}: {e}"[:300]
        self.cases += 1
        if parser:  # the two JSON parsers word the same fault differently
            for a in got.values():
                if isinstance(a, tuple) and a[0] == 400:
                    a[2].pop("message", None)
        r, p = got["rust"], got["python"]
        status_of = {k: a[0] if isinstance(a, tuple) else a for k, a in got.items()}
        ok = r == p and status_of["rust"] == status
        if ok and message is not None:
            ok = message in r[2]["message"]
        if not ok:
            self.diffs.append(f"{name}: wanted {status}\n  rust   {r}\n  python {p}"[:700])

    def setUp(self):
        self.cases, self.diffs = 0, []

    def tearDown(self):
        self.assertFalse(self.diffs, f"{len(self.diffs)} of {self.cases} cases differ:\n" + "\n".join(self.diffs))

    # ------------------------------------------------------------ lengths and encodings

    def test_transfer_encoding(self):
        te = b"Transfer-Encoding: "
        no = "Transfer-Encoding is not supported"
        self.check("chunked", request(headers=te + b"chunked\r\n", body=chunked(SIGIL), length=False), 400, message=no)
        self.check("chunked and length", request(headers=te + b"chunked\r\n", body=chunked(SIGIL)), 400, message=no)
        for value in (b"gzip", b"identity", b"", b"gzip, chunked", b"xchunked"):
            self.check(f"TE {value}", request(headers=te + value + b"\r\n"), 400, message=no)
        self.check("TE lower case", request(headers=b"transfer-encoding: CHUNKED\r\n", body=chunked(SIGIL),
                                            length=False), 400, message=no)
        self.check("TE on GET", get(b"/v0/info", te + b"chunked\r\n", body=b"0\r\n\r\n"), 400, message=no)
        self.check("CL.TE smuggle", request(headers=te + b"chunked\r\n", length=b"4",
                                            body=b"0\r\n\r\nGET /v0/proofs HTTP/1.1\r\nHost: x\r\n\r\n"), 400, message=no)

    def test_content_length(self):
        n = len(SIGIL)
        for name, value in (("repeated, equal", b"%d\r\nContent-Length: %d" % (n, n)),
                            ("repeated, different", b"%d\r\nContent-Length: 3" % n)):
            self.check(f"CL {name}", request(length=value), 400, message="repeated content-length")
        for value in (b"%d, %d" % (n, n), b"+%d" % n, b"-1", b"", b"0x4d", b"\xa0%d" % n, b"1_0",
                      b"18446744073709551615", b"99999999999999999999999", b"00000000000%d" % n):
            self.check(f"CL {value!r}", request(length=value), 400, message="bad Content-Length")
        self.check("CL leading zeros", request(length=b"000%d" % n), 200)
        self.check("CL blanks around", request(length=b" \t %d \t " % n), 200)
        self.check("POST without CL", request(length=False, body=b""), 411)
        self.check("POST without CL, with a body", request(length=False), 411)
        self.check("GET with CL 0", get(b"/v0/info", length=b"0"), 200)
        self.check("GET with a body", get(b"/v0/info", body=b"{}", length=b"2"), 400, message="GET takes no body")
        self.check("GET with a request as its body",
                   get(b"/v0/info", body=get(b"/v0/proofs"), length=b"%d" % len(get(b"/v0/proofs"))), 400)

    def test_body_and_length_disagree(self):
        n = len(SIGIL)
        self.check("shorter than CL, then closed", request(length=b"%d" % (n + 10)), 400, half_close=True,
                   message="body shorter than Content-Length")
        self.check("no body at all, then closed", request(length=b"9", body=b""), 400, half_close=True,
                   message="body shorter than Content-Length")
        self.check("longer than CL", request(length=b"10"), 400, parser=True)
        self.check("an object, then junk past CL", request(body=b"{}junk", length=b"2"), 400, message="'sigil'")

    def test_a_stalled_body(self):
        """The one slow case (the daemons' 30 s idle timeout), both daemons at once."""
        data, got = request(length=b"%d" % (len(SIGIL) + 10)), {}
        threads = [threading.Thread(target=lambda k=kind: got.__setitem__(
            k, self.answer(self.plain[k].port, data, timeout=60))) for kind in KINDS]
        for t in threads:
            t.start()
        for t in threads:
            t.join()
        want = (400, "HTTP/1.1", {"error": "bad_request", "message": "body not received in time", "vote": None})
        self.assertEqual(got, {"rust": want, "python": want})

    def test_an_operators_large_body(self):
        """An authorised operator's large body: each read within the 30 s idle timeout, all of it within
        30 s + length / 64 KiB/s (WIRE.md "Request framing"). Slow cases, run together."""
        auth = b"Authorization: Bearer " + self.token.encode() + b"\r\n"
        late = (400, "HTTP/1.1", {"error": "bad_request", "message": "body not received in time", "vote": None})

        def adopt(length, body):
            return request(target=b"/v0/adopt", headers=auth, length=b"%d" % length, body=body)

        # silent after a part: the idle timeout
        stalled = (adopt(2 << 20, b'{"pad":"' + b"x" * 1000), {})
        # a byte every 3 s is never idle, but 1000 bytes are due within 30 s
        trickled = (adopt(1000, b"{"), {"pieces": (b" ",) * 16, "every": 3, "watch": True})
        # 8 MiB are due within 158 s: a body that takes 40 s in all, never idle for 30, still arrives
        big = b'{"pad":"' + b"x" * (8 << 20) + b'"}'
        head = adopt(len(big), b"")
        slow = (head + big[:1 << 20], {"pieces": (big[1 << 20:3 << 20], big[3 << 20:5 << 20], big[5 << 20:]),
                                      "every": 14})
        cases = {"stalled": stalled, "trickled": trickled, "slow but in time": slow}
        got = {}

        def run(name, kind):
            data, kw = cases[name]
            started = time.monotonic()
            try:
                reply = self.answer(self.plain[kind].port, data, timeout=60, **kw)
            except (AssertionError, ValueError, KeyError) as e:
                reply = f"{type(e).__name__}: {e}"[:200]
            got[name, kind] = (reply, time.monotonic() - started)

        threads = [threading.Thread(target=run, args=(name, kind)) for name in cases for kind in KINDS]
        for t in threads:
            t.start()
        for t in threads:
            t.join()
        for kind in KINDS:
            reply, took = got["stalled", kind]
            self.assertEqual(reply, late, f"stalled, {kind}")
            self.assertLess(took, 45, f"stalled, {kind}")
            reply, took = got["trickled", kind]
            self.assertEqual(reply, late, f"trickled, {kind}")
            self.assertLess(took, 45, f"trickled, {kind}")
            reply, took = got["slow but in time", kind]
            self.assertGreater(took, 40, f"slow, {kind}")
            self.assertEqual(reply[0], 400, f"slow, {kind}: {reply}")   # read whole, then refused for what it is
            self.assertEqual(reply[2]["message"], "'constellation'", f"slow, {kind}")
        self.assertEqual(got["slow but in time", "rust"][0], got["slow but in time", "python"][0])

    def test_body_limits(self):
        def body(size):
            return b'{"a":"' + b"x" * (size - 8) + b'"}'
        self.check("1 MiB", request(body=body(1 << 20)), 400, message="'sigil'")
        self.check("1 MiB + 1", request(body=body((1 << 20) + 1)), 400, message="body too large")
        self.check("1 MiB + 1 declared, not sent", request(length=b"1048577", body=b""), 400, message="body too large")
        self.check("4 MiB", request(body=body(4 << 20)), 400, message="body too large")
        self.check("admin call, wrong token, huge", request(target=b"/v0/adopt", headers=b"Authorization: Bearer no\r\n",
                                                             length=b"10000000", body=b""), 403)

    # ------------------------------------------------------------ the head

    def test_head_limits(self):
        def fields(k):  # with Host and Content-Length, k + 2 header lines
            return b"".join(b"X-%d: a\r\n" % i for i in range(k))
        self.check("64 header lines", request(headers=fields(62)), 200)
        self.check("65 header lines", request(headers=fields(63)), 431, message="too many header fields")
        self.check("150 header lines", request(headers=fields(150)), 431)
        base = len(request(body=b"", length=b"%d" % len(SIGIL), headers=b"X: \r\n"))
        for size, status in ((16384, 200), (16385, 431)):
            data = request(headers=b"X: " + b"a" * (size - base) + b"\r\n")
            self.assertEqual(data.index(b"\r\n\r\n") + 4, size)
            self.check(f"head of {size} bytes", data, status)
        self.check("one huge header", request(headers=b"X: " + b"a" * 65536 + b"\r\n"), 431)
        self.check("many large headers", request(headers=b"".join(b"X-%d: %s\r\n" % (i, b"a" * 8000)
                                                                  for i in range(52))), 431)
        self.check("request line 9k", request(target=b"/v0/status?" + b"a" * 9000), 404)
        self.check("request line 70k", request(target=b"/v0/status?" + b"a" * 70000), 431)
        self.check("head in pieces", b"POST /v0/status HT", 200,
                   pieces=(b"TP/1.1\r", b"\nHost: x\r\nContent-Length: %d\r\n\r" % len(SIGIL), b"\n" + SIGIL))
        self.check("head cut off", b"POST /v0/status HTTP/1.1\r\nHost: x\r\n", None, half_close=True)
        self.check("nothing", b"", None, half_close=True)

    def test_header_lines(self):
        for name, headers in (("obs-fold", b"X: a\r\n b\r\n"), ("space before colon", b"X : a\r\n"),
                              ("no colon", b"garbage\r\n"), ("empty name", b": a\r\n"), ("bad name", b"X(y): a\r\n"),
                              ("high byte in name", b"X\xff: a\r\n"), ("bare CR", b"X: a\rb\r\n"),
                              ("NUL", b"X: a\x00b\r\n"), ("control", b"X: a\x01b\r\n"), ("DEL", b"X: a\x7fb\r\n"),
                              ("vertical tab", b"X: a\x0bb\r\n")):
            self.check(name, request(headers=headers), 400, message="malformed header line")
        self.check("obs-fold first", b"POST /v0/status HTTP/1.1\r\n  X: a\r\nHost: x\r\nContent-Length: %d\r\n\r\n"
                   % len(SIGIL) + SIGIL, 400)
        self.check("folded Content-Length", request(headers=b"Content-Length:\r\n %d\r\n" % len(SIGIL), length=False), 400)
        self.check("high bytes in a value", request(headers=b"X: a\xff\xc3\xa9b\r\n"), 200)
        for case in (bytes.lower, bytes.upper):
            self.check(f"{case.__name__}-case names", b"POST /v0/status HTTP/1.1\r\n" + case(b"Host") + b": x\r\n"
                       + case(b"Content-Length") + b": %d\r\n\r\n" % len(SIGIL) + SIGIL, 200)
        self.check("LF line ends", request().replace(b"\r\n", b"\n"), 400, message="bare line feed")
        self.check("one bare LF", request(headers=b"X: a\n"), 400, message="bare line feed")
        self.check("no Host", request(host=b""), 400, message="missing host header")
        self.check("two Hosts", request(headers=b"Host: y\r\n"), 400, message="repeated host header")
        self.check("HTTP/1.0 without Host", request(host=b"", version=b"1.0"), 200)

    def test_authorization(self):
        good = b"Authorization: Bearer " + self.token.encode() + b"\r\n"
        bad = b"Authorization: Bearer no\r\n"
        for name, headers, status in (
                ("good", good, 200), ("lower-case name", good.replace(b"Authorization", b"authorization"), 200),
                ("blanks around", b"Authorization:  \t Bearer " + self.token.encode() + b" \t\r\n", 200),
                ("bad then good", bad + good, 400), ("good then bad", good + bad, 400), ("twice good", good + good, 400)):
            self.check(f"authorization {name}", request(target=b"/v0/settled", headers=headers), status)

    def test_request_line_and_versions(self):
        for name, data in (("leading CRLF", b"\r\n" + request()), ("two spaces", request().replace(b" /v0", b"  /v0")),
                           ("tab", request().replace(b" /v0", b"\t/v0")),
                           ("trailing blank", request().replace(b"HTTP/1.1\r\n", b"HTTP/1.1 \r\n")),
                           ("HTTP/0.9", b"GET /v0/info\r\n\r\n"), ("version HTTP", b"GET /v0/info HTTP\r\n\r\n"),
                           ("HTTP/1.01", request(version=b"1.01")), ("lower-case http", b"GET /v0/info http/1.1\r\n\r\n"),
                           ("junk", b"garbage\r\n\r\n"), ("TLS hello", b"\x16\x03\x01\x02\x00\x01\x00\x01\xfc\x03\x03\r\n\r\n")):
            self.check(name, data, 400, message="malformed request line")
        for version in (b"0.9", b"1.2", b"2.0"):
            self.check(f"HTTP/{version}", request(version=version), 505)
        self.check("h2 preface", b"PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n", 505)
        self.check("HTTP/1.0", request(version=b"1.0"), 200)
        self.check("HTTP/1.0 keep-alive", request(version=b"1.0", headers=b"Connection: keep-alive\r\n"), 200)

    def test_one_request_per_connection(self):
        self.check("two requests", request() + request(), 200)
        self.check("three pipelined", get(b"/v0/info") * 3, 200)
        self.check("sent after the first", request(), 200, pieces=(request(),))
        self.check("Connection: close", request(headers=b"Connection: close\r\n"), 200)
        self.check("upgrade", request(headers=b"Connection: Upgrade\r\nUpgrade: websocket\r\n"), 200)
        self.check("half-closed after the request", request(), 200, half_close=True)
        self.check("half-closed after a GET", get(b"/v0/charters"), 200, half_close=True)

    def test_expect(self):
        expect = b"Expect: 100-continue\r\n"
        self.check("100-continue", request(headers=expect), 200)
        self.check("100-CONTINUE", request(headers=b"Expect: 100-CONTINUE\r\n"), 200)
        self.check("no body is asked for", request(headers=expect, body=b""), 400, message="'sigil'")
        self.check("too large, not asked for", request(headers=expect, length=b"2000000", body=b""), 400)
        self.check("on a GET", get(b"/v0/info", expect), 200)
        self.check("on HTTP/1.0", request(headers=expect, version=b"1.0"), 200)
        self.check("another expectation", request(headers=b"Expect: nonsense\r\n"), 417)
        self.check("twice", request(headers=expect + expect), 400, message="repeated expect header")
        for kind in KINDS:  # the client that waits for it gets 100, then the answer
            head = request(headers=expect, body=b"", length=b"%d" % len(SIGIL))
            with socket.create_connection(("127.0.0.1", self.plain[kind].port), timeout=10) as s:
                s.sendall(head)
                self.assertEqual(s.recv(25), b"HTTP/1.1 100 Continue\r\n\r\n", kind)
                s.sendall(SIGIL)
                self.assertIn(b" 200 ", s.makefile("rb").readline(), kind)

    # ------------------------------------------------------------ methods and paths

    def test_methods(self):
        for method in (b"PUT", b"DELETE", b"OPTIONS", b"PATCH", b"TRACE", b"CONNECT", b"FOO", b"get", b"post"):
            for target in (b"/v0/info", b"/v0/status"):
                self.check(f"{method} {target}", request(method, target, body=b"{}"), 405,
                           message="method not allowed")
        for target in (b"/v0/info", b"/v0/status"):  # no body in the reply to a HEAD
            self.check(f"HEAD {target}", request(b"HEAD", target), 405)
        for target in (b"/v0/info", b"/v0/charters", b"/v0/charters/abc", b"/v0/proofs", b"/v0/bonds"):
            self.check(f"POST {target}", request(target=target), 405, message="method not allowed")
        self.check("GET a call", get(b"/v0/status"), 404)

    def test_get_paths(self):
        for target in (b"/v0/info", b"/v0/info?", b"/v0/info?x=1&y=%41", b"/v0/charters", b"/v0/charters/abc",
                       b"/v0/charters/abc?x", b"/v0/proofs", b"/v0/bonds"):
            self.check(f"GET {target}", get(target), 200)
        for target in (b"/", b"/x", b"/v0", b"/v0/", b"/v1/info", b"/v0/nothing", b"//v0/info", b"/v0//info",
                       b"/v0/info/", b"/v0/charters/", b"/v0/charters/a/b", b"/v0/./info", b"/v0/x/../info",
                       b"/v0/info%20", b"/v0/%69nfo", b"/v0/charters/a%62c", b"/v0/charters/a%2Fb",
                       b"/v0/charters/a%ffb", b"/v0/charters/%"):
            self.check(f"GET {target}", get(target), 404, message="unknown path")
        for target in (b"v0/info", b"*", b"http://x/v0/info", b"/v0/info#f", b"/v0/info\x01", b"/v0/inf\xc3\xa9",
                       b"/v0/charters/{}", b'/v0/charters/"', b"/v0/charters/a\\b", b"/v0/charters/<a>",
                       b"/v0/charters/a|b", b"/v0/charters/a^b", b"/v0/charters/a`b"):
            self.check(f"GET {target}", get(target), 400, message="malformed request target")
        self.check("GET with a blank in the target", get(b"/v0/charters/a b"), 400, message="malformed request line")

    def test_post_paths(self):
        for target in (b"/v0/status?x=1", b"/v0/status?", b"/v0/status/", b"//v0/status", b"/v0//status", b"/v0/%73tatus",
                       b"/v1/status", b"/status", b"/v0/", b"/v0/settled?x", b"/v0/%73ettled", b"/"):
            self.check(f"POST {target}", request(target=target), 404, message="unknown path")
        for target in (b"status", b"*", b"http://x/v0/status", b"/v0/status#f"):
            self.check(f"POST {target}", request(target=target), 400, message="malformed request target")
        for target in (b"/v0/nothing", b"/v0/..", b"/v0/a'b"):
            self.check(f"POST {target}", request(target=target), 400, message="unknown method")

    # ------------------------------------------------------------ the other roles and listeners

    def test_standby_member(self):
        t = self.standby
        self.check("standby info", get(b"/v0/info"), 200, twins=t)
        self.check("standby chunked", request(headers=b"Transfer-Encoding: chunked\r\n", body=chunked(SIGIL),
                                              length=False), 400, twins=t)
        self.check("standby two requests", get(b"/v0/proofs") * 2, 200, twins=t)
        self.check("standby bonds", get(b"/v0/bonds"), 404, twins=t)
        self.check("standby POST bonds", request(target=b"/v0/bonds"), 400, twins=t, message="unknown method")
        self.check("standby POST info", request(target=b"/v0/info"), 405, twins=t)
        self.check("standby POST query", request(target=b"/v0/status?x"), 404, twins=t)

    def test_admin_listener(self):
        auth = b"Authorization: Bearer " + self.token.encode() + b"\r\n"
        t = self.admin
        self.check("public: operator call", request(target=b"/v0/settled", headers=auth), 403, twins=t)
        self.check("public: operator call with a query", request(target=b"/v0/settled?x", headers=auth), 404, twins=t)
        self.check("admin: operator call", request(target=b"/v0/settled", headers=auth), 200, twins=t, admin=True)
        self.check("admin: info", get(b"/v0/info"), 200, twins=t, admin=True)
        for data in (request(), request(target=b"/v0/info"), get(b"/v0/proofs")):
            self.check(f"admin: {data[:20]}", data, 404, twins=t, admin=True, message="unknown path")
        self.check("admin: chunked", request(target=b"/v0/settled", headers=auth + b"Transfer-Encoding: chunked\r\n",
                                             body=chunked(b"{}"), length=False), 400, twins=t, admin=True)
        self.check("admin: PUT", request(b"PUT", b"/v0/settled"), 405, twins=t, admin=True)


@requires_rust
class ConnectionCapTests(unittest.TestCase):
    """With one request per connection, a client's cap of 16 counts calls not yet answered."""

    def test_the_next_call_is_not_refused_while_the_last_ones_close(self):
        d = make_tmpdir(self, "framing-cap")
        c = new_constellation(d, "cap", 1)
        for kind in KINDS:
            with self.subTest(kind):
                dmn = Daemon(kind, c["keys"][0], c["registry"], c["cid"], os.path.join(d, f"{kind}.store"),
                             os.path.join(d, f"{kind}.log"), args=["--rate-limit", "1000", "--rate-burst", "1000"])
                self.addCleanup(dmn.stop)
                dmn.start()
                held = []
                try:
                    for i in range(32):  # 16 answered and still open, then 16 more
                        s = socket.create_connection(("127.0.0.1", dmn.port), timeout=10)
                        held.append(s)
                        s.sendall(get(b"/v0/info"))
                        self.assertTrue(s.recv(65536).startswith(b"HTTP/1.1 200"), f"{kind}: call {i + 1}")
                finally:
                    for s in held:
                        s.close()


class OtherServersTests(unittest.TestCase):
    """The stamp desk and the auditor are Python only; they take the same request heads."""

    def test_the_same_refusals(self):
        for cls, path in ((DeskServer, b"/v0/desk/quote"), (AuditorServer, b"/v0/audit/sign")):
            server = cls(None)  # none of these reaches the desk or auditor
            threading.Thread(target=server.httpd.serve_forever, daemon=True).start()
            self.addCleanup(server.httpd.server_close)
            self.addCleanup(server.httpd.shutdown)
            port = server.httpd.server_address[1]
            for name, data, status in (
                    ("chunked", request(target=path, headers=b"Transfer-Encoding: chunked\r\n",
                                        body=chunked(b"{}"), length=False), 400),
                    ("two lengths", request(target=path, headers=b"Content-Length: 1\r\n"), 400),
                    ("no length", request(target=path, length=False), 411),
                    ("PUT", request(b"PUT", path), 405),
                    ("query", request(target=path + b"?x"), 404),
                    ("LF", request(target=path).replace(b"\r\n", b"\n"), 400),
                    ("short body", request(target=path, length=b"999"), 400),
                    ("unknown, pipelined", request(target=b"/v0/x") * 2, 404)):
                raw, closed = exchange(port, data, half_close=name == "short body")
                got = replies(raw)
                self.assertEqual((closed, [int(r[0].split()[1]) for r in got]), (True, [status]),
                                 f"{cls.__name__} {name}: {raw[:300]!r}")


@requires_rust
class OperatorFileTests(unittest.TestCase):
    """Both daemons refuse the same operator files at start, naming the file (docs/WIRE.md "Files")."""

    @classmethod
    def setUpClass(cls):
        d = cls.dir = make_tmpdir(cls, "files")
        cls.c = new_constellation(d, "files", 1)
        cls.token, cls.token_file = write_token(d)

    def start(self, kind, **flags):
        """``run`` with no store: a daemon that reads all its files gets as far as saying so."""
        args = {"key": self.c["keys"][0], "registry": self.c["registry"], "constellation": self.c["cid"],
                "store": os.path.join(self.dir, "absent"), "admin-token": self.token_file, **flags}
        cmd = [RUST_BIN] if kind == "rust" else [sys.executable, "-m", "sigil.witnessd"]
        cmd += ["run", "--port", "0"]
        for k, v in args.items():
            cmd += [f"--{k}"] + ([v] if v is not None else [])
        p = subprocess.run(cmd, env=env(), cwd=ROOT, capture_output=True, text=True, timeout=60,
                           stdin=subprocess.DEVNULL)
        return p.returncode, p.stdout + p.stderr

    def test_both_refuse_the_same_files(self):
        with open(self.c["keys"][0]) as f:
            key = json.load(f)
        with open(self.c["registry"]) as f:
            registry = f.read()
        desk = {"url": "http://127.0.0.1:9", "pk": key["pk"], "asset": "a", "amount": 1, "max_batch": 1}
        cases = [
            ("key", "key", json.dumps(key), True), ("key", "upper-case seed", json.dumps({**key, "seed": key["seed"].upper()}), False),
            ("key", "extra member", json.dumps({**key, "x": "y"}), False),
            ("key", "repeated member", json.dumps(key)[:-1] + ', "seed": "%s"}' % key["seed"], False),
            ("admin-token", "newline", "secret\n", True), ("admin-token", "leading blank", " secret\n", False),
            ("admin-token", "two lines", "secret\nsecret\n", False), ("admin-token", "non-ASCII", "s\u00e9same", False),
            ("admin-token", "unit separator", "secret\x1f", False),
            ("stamp-token", "trailing blank", "secret \n", False),
            ("registry", "as written", registry, True),
            ("registry", "repeated id", registry.rstrip()[:-1] + ', "x": [], "x": []}', False),
            ("registry", "NaN", registry.rstrip()[:-1] + ', "x": [NaN]}', False),
            ("desk-config", "plain", json.dumps(desk), True),
            ("desk-config", "trailing slash", json.dumps({**desk, "url": desk["url"] + "/"}), False),
            ("desk-config", "scheme only", json.dumps({**desk, "url": "http://"}), False),
            ("desk-config", "repeated member", json.dumps(desk)[:-1] + ', "amount": 1}', False),
        ]
        wrong = []
        path = os.path.join(self.dir, "case")
        for flag, name, text, good in cases:
            with open(path, "w", encoding="utf-8") as f:
                f.write(text)
            extra = {"stamps": None} if flag == "desk-config" else {}
            for kind in KINDS:
                code, out = self.start(kind, **{flag: path, **extra})
                taken = "no witness store exists here" in out
                if code == 0 or taken != good or (not good and path not in out):
                    wrong.append(f"{kind} {flag} {name}: {out.strip()[-200:]}")
        self.assertFalse(wrong, "\n".join(wrong))


if __name__ == "__main__":
    unittest.main()
