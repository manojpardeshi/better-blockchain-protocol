"""Red-team pass over the operator listeners of both daemons, as processes
(docs/AI_THREAT_MODEL.md "Pass 2", TLS-n).

An operator call (``freeze``, ``adopt``, ``settled``, ``sell_stamp``) must never be reachable by a request
that lacks the right token, nor on the public listener once an admin listener exists, however the path is
spelled. The scoped stamp token must open ``sell_stamp`` and nothing else. Every case runs against the
Python daemon and the Rust daemon.
"""

import json
import os
import socket
import unittest

from tests.integration.compat_harness import Daemon, free_port, http, make_tmpdir, new_constellation, requires_rust



def raw(port: int, request: bytes, timeout: float = 5.0) -> tuple[int | None, bytes]:
    """Send ``request`` verbatim; return ``(status, body)``. Status is None if the server just closed.

    A server may refuse an oversized body and close before the client has finished sending it, so the
    send can fail with EPIPE/ECONNRESET. That is not an error here: the reply the server already wrote is
    still read (it is queued ahead of the close)."""
    with socket.create_connection(("127.0.0.1", port), timeout=timeout) as s:
        try:
            s.sendall(request)
        except (BrokenPipeError, ConnectionResetError):
            pass
        s.settimeout(timeout)
        data = b""
        try:
            while chunk := s.recv(65536):
                data += chunk
        except (TimeoutError, ConnectionResetError):
            pass
    head, _, body = data.partition(b"\r\n\r\n")
    try:
        return int(head.split(b" ", 2)[1]), body
    except (IndexError, ValueError):
        return None, body


def post(port: int, path: str, body: bytes = b"{}", headers: dict | None = None, method: str = "POST",
         version: str = "HTTP/1.1") -> tuple[int | None, bytes]:
    h = {"Host": "x", "Content-Type": "application/json", "Content-Length": str(len(body)), "Connection": "close",
         **(headers or {})}
    return raw(port, f"{method} {path} {version}\r\n".encode() + b"".join(f"{k}: {v}\r\n".encode() for k, v in h.items())
               + b"\r\n" + body)


PATHS = [
    "/v0/{m}", "/v0/{m}/", "/v0/{m}?x=1", "/v0/{m}#frag", "/v0/{M}", "//v0/{m}", "/v0//{m}", "/./v0/{m}", "/v0/./{m}",
    "/v0/x/../{m}", "/v0/%{h}{r}", "/v0/{m}%00", "/v0/{m}%20", "/v0/{m};x", "/v0/{m}%2f", "/V0/{m}", "/v0/{m}.json",
    "http://127.0.0.1/v0/{m}", "/v0%2f{m}", "/%76%30/{m}",
]


def spellings(method: str) -> list[str]:
    out = []
    for p in PATHS:
        out.append(p.format(m=method, M=method.upper(), h=format(ord(method[0]), "02x"), r=method[1:]))
    return out


class ListenerRedTeam:
    kind = ""

    @classmethod
    def setUpClass(cls):
        d = cls.d = make_tmpdir(cls, f"listener-{cls.kind}")
        cls.admin_tok, cls.admin_file = "admin-" + os.urandom(8).hex(), os.path.join(d, "admin.token")
        cls.stamp_tok, cls.stamp_file = "stamp-" + os.urandom(8).hex(), os.path.join(d, "stamp.token")
        for f, t in ((cls.admin_file, cls.admin_tok), (cls.stamp_file, cls.stamp_tok)):
            with open(f, "w") as fh:
                fh.write(t + "\n")
        cls.c = new_constellation(d, "lst", 1)
        cls.admin_port = free_port()
        ext = "redb" if cls.kind == "rust" else "db"
        cls.dmn = Daemon(cls.kind, cls.c["keys"][0], cls.c["registry"], cls.c["cid"], os.path.join(d, f"s.{ext}"),
                         os.path.join(d, "log"),
                         args=["--stamps", "--init-stamps", "--admin-token", cls.admin_file, "--stamp-token",
                               cls.stamp_file, "--admin-port", str(cls.admin_port)])
        cls.dmn.start()
        cls.admin_port = cls.dmn.admin_port   # the daemon moves both ports if one was taken since it was picked
        cls.addClassCleanup(cls.dmn.stop)

    def frozen(self) -> bool:
        return http(self.dmn.url, "/v0/info")[1]["ok"]["frozen"]

    def test_operator_calls_never_work_on_the_public_listener(self):
        """With an admin listener configured, even the right token is refused on the public one."""
        for token in (self.admin_tok, self.stamp_tok, "nope", ""):
            for method in ("freeze", "adopt", "settled", "sell_stamp"):
                for path in spellings(method):
                    for headers in ({"Authorization": f"Bearer {token}"},
                                    {"Authorization": f"Bearer {token}", "X-HTTP-Method-Override": "POST",
                                     "X-Original-URL": f"/v0/{method}", "X-Rewrite-URL": f"/v0/{method}"},
                                    {"Authorization": f"bearer {token}"}, {}):
                        status, body = post(self.dmn.port, path, b'{"blinded": "2"}', headers)
                        self.assertNotEqual(status, 200, (path, headers, body))
        self.assertFalse(self.frozen())

    def test_the_scoped_stamp_token_opens_sell_stamp_alone_on_the_admin_listener(self):
        for method, body in (("freeze", {"charter": {}}), ("adopt", {}), ("settled", {})):
            for path in spellings(method):
                status, out = post(self.admin_port, path, json.dumps(body).encode(),
                                   {"Authorization": f"Bearer {self.stamp_tok}"})
                self.assertNotEqual(status, 200, (path, out))
        self.assertFalse(self.frozen())
        n = http(self.dmn.url, "/v0/info")[1]["ok"]["stamps"]["n"]
        status, out, _ = http(f"http://127.0.0.1:{self.admin_port}", "/v0/sell_stamp", {"blinded": "2"},
                              headers={"Authorization": f"Bearer {self.stamp_tok}"})
        self.assertEqual(status, 200, (out, n))

    def test_no_or_wrong_token_opens_nothing_on_the_admin_listener(self):
        for method in ("freeze", "adopt", "settled", "sell_stamp"):
            for path in spellings(method):
                for headers in ({}, {"Authorization": "Bearer wrong"}, {"Authorization": self.admin_tok},
                                {"Authorization": f"Bearer {self.admin_tok}x"},
                                {"Authorization": f"Bearer  {self.admin_tok}"},
                                {"Authorization": f"Basic {self.admin_tok}"}):
                    status, out = post(self.admin_port, path, b'{"blinded": "2"}', headers)
                    if status == 200:  # only the exact spelling with the exact token may succeed, and not here
                        self.fail((path, headers, out))
        self.assertFalse(self.frozen())

    def test_public_calls_are_not_served_by_the_admin_listener(self):
        for method in ("status", "spend", "release", "settle", "heartbeat", "gossip"):
            for path in spellings(method):
                status, out = post(self.admin_port, path, b"{}")
                self.assertNotEqual(status, 200, (path, out))
        for path in ("/v0/charters", "/v0/proofs", "/v0/bonds", "/v0/charters/x", "//v0/charters"):
            status, out = raw(self.admin_port, f"GET {path} HTTP/1.1\r\nHost: x\r\nConnection: close\r\n\r\n".encode())
            self.assertNotEqual(status, 200, path)

    def test_duplicate_and_folded_authorization_headers(self):
        """A second Authorization header must not let a wrong first one through (or the reverse)."""
        for first, second in ((f"Bearer {self.stamp_tok}", f"Bearer {self.admin_tok}"),
                              (f"Bearer {self.admin_tok}", "Bearer x")):
            req = (b"POST /v0/freeze HTTP/1.1\r\nHost: x\r\nConnection: close\r\nContent-Length: 2\r\n"
                   b"Authorization: " + first.encode() + b"\r\nAuthorization: " + second.encode() + b"\r\n\r\n{}")
            status, out = raw(self.dmn.port, req)
            self.assertNotEqual(status, 200, out)   # public listener: never
        self.assertFalse(self.frozen())


class PythonListenerRedTeam(ListenerRedTeam, unittest.TestCase):
    kind = "python"


@requires_rust
class RustListenerRedTeam(ListenerRedTeam, unittest.TestCase):
    kind = "rust"


class NoAdminListener:
    """Operator calls on the one listener (no ``--admin-port``): the token is the only gate."""
    kind = ""

    @classmethod
    def setUpClass(cls):
        d = make_tmpdir(cls, f"single-{cls.kind}")
        cls.admin_tok, cls.admin_file = "admin-" + os.urandom(8).hex(), os.path.join(d, "admin.token")
        cls.stamp_tok, cls.stamp_file = "stamp-" + os.urandom(8).hex(), os.path.join(d, "stamp.token")
        for f, t in ((cls.admin_file, cls.admin_tok), (cls.stamp_file, cls.stamp_tok)):
            with open(f, "w") as fh:
                fh.write(t + "\n")
        c = new_constellation(d, "one", 1)
        ext = "redb" if cls.kind == "rust" else "db"
        cls.dmn = Daemon(cls.kind, c["keys"][0], c["registry"], c["cid"], os.path.join(d, f"s.{ext}"),
                         os.path.join(d, "log"),
                         args=["--stamps", "--init-stamps", "--admin-token", cls.admin_file, "--stamp-token",
                               cls.stamp_file])
        cls.dmn.start()
        cls.addClassCleanup(cls.dmn.stop)

    def test_stamp_token_reaches_nothing_but_sell_stamp_under_any_spelling(self):
        for method in ("freeze", "adopt", "settled"):
            for path in spellings(method):
                for headers in ({"Authorization": f"Bearer {self.stamp_tok}"}, {}):
                    status, out = post(self.dmn.port, path, b'{"charter": {}}', headers)
                    self.assertNotEqual(status, 200, (path, out))
        self.assertFalse(http(self.dmn.url, "/v0/info")[1]["ok"]["frozen"])

    def test_sell_stamp_is_not_a_door_to_a_big_body(self):
        """The stamp token's one call is capped small, even when authorised."""
        big = b'{"blinded": "' + b"1" * (2 << 20) + b'"}'
        status, out = post(self.dmn.port, "/v0/sell_stamp", big, {"Authorization": f"Bearer {self.stamp_tok}"})
        # Refused, never processed: not a 200, and no stamp was sold on the strength of it.
        self.assertIn(status, (400, 413, None), out)
        self.assertNotIn(b'"ok"', out)
        # The daemon is unharmed and the same token still works for a normal request.
        self.assertTrue(http(self.dmn.url, "/v0/info")[1]["ok"]["pk"])
        status, out = post(self.dmn.port, "/v0/sell_stamp", b"{}", {"Authorization": f"Bearer {self.stamp_tok}"})
        self.assertNotEqual(status, 413, out)


class PythonNoAdmin(NoAdminListener, unittest.TestCase):
    kind = "python"


@requires_rust
class RustNoAdmin(NoAdminListener, unittest.TestCase):
    kind = "rust"


if __name__ == "__main__":
    unittest.main()
