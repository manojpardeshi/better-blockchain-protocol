"""A reverse proxy in front of the daemons (docs/OPERATOR_TESTNET.md "A reverse proxy in front").

nginx runs with the ``server`` block of that section, as written there (only addresses, ports and files
replaced), in front of Python and of Rust witnesses: a wallet payment end to end, the per-client budget
through ``X-Forwarded-For``, and the pitfalls the section names. Skipped without nginx, unless
``SIGIL_REQUIRE_NGINX=1`` (CI), where the tests then fail.
"""

import json
import os
import shutil
import socket
import ssl
import subprocess
import time
import unittest

from sigil.server import RemoteNetwork
from sigil.wallet import Wallet
from tests.integration.compat_harness import (ROOT, Daemon, free_port, make_tmpdir, new_constellation, requires_rust,
                                              write_token)
from tests.tls_pki import Pki

NGINX = shutil.which("nginx") or shutil.which("nginx", path="/usr/sbin:/sbin:/usr/local/sbin")


def documented_server_block() -> str:
    with open(os.path.join(ROOT, "docs", "OPERATOR_TESTNET.md"), encoding="utf-8") as f:
        section = f.read().split("## A reverse proxy in front", 1)[1]
    return section.split("```nginx\n", 1)[1].split("```", 1)[0]


def server_block(port: int, upstream: int, cert: str, key: str) -> str:
    block = documented_server_block()
    for old, new in (("listen 443 ssl;", f"listen 127.0.0.1:{port} ssl;"),
                     ("/etc/sigil/w1.chain.pem", cert), ("/etc/sigil/w1.key.pem", key),
                     ("http://127.0.0.1:7000", f"http://127.0.0.1:{upstream}")):
        assert block.count(old) == 1, old
        block = block.replace(old, new)
    return block


@unittest.skipUnless(NGINX or os.environ.get("SIGIL_REQUIRE_NGINX") == "1",
                     "nginx is not installed (apt-get install nginx-light)")
@requires_rust
class ReverseProxyTests(unittest.TestCase):
    def setUp(self):
        self.dir = make_tmpdir(self, "proxy")
        self.pki = Pki(self.dir, "proxy")
        self.cert, self.key = self.pki.issue()

    def daemons(self, kind, *args):
        c = new_constellation(self.dir, f"proxy-{kind}", 4)
        out = []
        for i, key in enumerate(c["keys"]):
            d = Daemon(kind, key, c["registry"], c["cid"],
                       os.path.join(self.dir, f"{kind}{i}.{'redb' if kind == 'rust' else 'db'}"),
                       os.path.join(self.dir, f"{kind}{i}.log"), args=["--trusted-proxy", "127.0.0.1/32", *args])
            d.start()
            self.addCleanup(d.stop)
            out.append(d)
        return c["cid"], out

    def nginx(self, blocks: list) -> None:
        prefix = os.path.join(self.dir, "nginx")
        os.makedirs(prefix, exist_ok=True)
        temp = "".join(f"    {k}_temp_path {prefix}/{k};\n"
                       for k in ("client_body", "proxy", "fastcgi", "uwsgi", "scgi"))
        conf = os.path.join(prefix, "nginx.conf")
        with open(conf, "w") as f:
            f.write(f"daemon off;\nmaster_process off;\npid {prefix}/pid;\nerror_log {prefix}/error.log;\n"
                    f"events {{}}\nhttp {{\n    access_log off;\n{temp}{''.join(blocks)}}}\n")
        proc = subprocess.Popen([NGINX, "-p", prefix, "-c", conf, "-e", f"{prefix}/error.log"],
                                stdout=subprocess.DEVNULL, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL)

        def stop():
            proc.terminate()
            proc.wait(15)

        self.addCleanup(stop)
        ports = [int(b.split("listen 127.0.0.1:")[1].split()[0]) for b in blocks]
        deadline = time.monotonic() + 30
        for port in ports:
            while True:
                try:
                    socket.create_connection(("127.0.0.1", port), timeout=1).close()
                    break
                except OSError:
                    self.assertIsNone(proc.poll(), "nginx exited")
                    self.assertLess(time.monotonic(), deadline, "nginx does not listen")
                    time.sleep(0.05)

    def raw(self, port: int, request: bytes, source: str = "127.0.0.1", later: bytes = b"") -> tuple:
        """``(status, body)`` of one request to nginx, from ``source``; ``later`` follows after a pause."""
        ctx = ssl.create_default_context(cafile=self.pki.ca_file)
        with socket.create_connection(("127.0.0.1", port), timeout=30, source_address=(source, 0)) as sock:
            with ctx.wrap_socket(sock, server_hostname="localhost") as s:
                s.sendall(request)
                if later:
                    time.sleep(0.5)
                    s.sendall(later)
                out = b""
                while True:
                    head, sep, body = out.partition(b"\r\n\r\n")
                    if sep:
                        fields = dict(line.lower().split(b": ", 1) for line in head.split(b"\r\n")[1:])
                        if request.startswith(b"HEAD") or len(body) >= int(fields.get(b"content-length", 1 << 30)):
                            break
                    chunk = s.recv(65536)
                    if not chunk:
                        break
                    out += chunk
        head, _, body = out.partition(b"\r\n\r\n")
        return int(head.split()[1]), body

    @staticmethod
    def chunked(body: bytes) -> tuple:
        """A chunked request: its head, and its body to send after it (nginx gives a body that came with
        the head its length even without request buffering)."""
        return (b"POST /v0/status HTTP/1.1\r\nHost: localhost\r\nTransfer-Encoding: chunked\r\n"
                b"Connection: close\r\n\r\n", b"%x\r\n" % len(body) + body + b"\r\n0\r\n\r\n")

    def test_a_payment_through_the_proxy(self):
        for kind in ("python", "rust"):
            with self.subTest(kind):
                cid, daemons = self.daemons(kind, "--rate-limit", "1000", "--rate-burst", "1000")
                ports = [free_port("127.0.0.1") for _ in daemons]
                self.nginx([server_block(p, d.port, self.cert, self.key) for p, d in zip(ports, daemons)])
                net = RemoteNetwork({cid: [f"https://127.0.0.1:{p}" for p in ports]}, cafile=self.pki.ca_file)
                self.assertEqual(len(net.witnesses(cid)), 4)
                alice, bob = Wallet("alice", net, cid), Wallet("bob", net, cid)
                coin = alice.issue("C", 10)
                alice.pay(bob, coin, 4)
                self.assertEqual((alice.balance(coin), bob.balance(coin)), (6, 4))
                # onward, so that what bob was given is good to the witnesses too
                carol = Wallet("carol", net, cid)
                bob.pay(carol, coin, 4)
                self.assertEqual(carol.balance(coin), 4)

    def test_the_budget_is_per_client_behind_the_proxy(self):
        for kind in ("python", "rust"):
            with self.subTest(kind):
                _, daemons = self.daemons(kind, "--rate-limit", "0.001", "--rate-burst", "3")
                port = free_port("127.0.0.1")
                self.nginx([server_block(port, daemons[0].port, self.cert, self.key)])
                ask = b"GET /v0/info HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n\r\n"
                self.assertEqual([self.raw(port, ask, "127.0.0.2")[0] for _ in range(4)], [200, 200, 200, 429])
                self.assertEqual(self.raw(port, ask, "127.0.0.3")[0], 200)

    def test_the_pitfalls(self):
        token, token_file = write_token(self.dir)
        for kind in ("python", "rust"):
            with self.subTest(kind):
                _, daemons = self.daemons(kind, "--admin-token", token_file)
                good, bad = free_port("127.0.0.1"), free_port("127.0.0.1")
                unbuffered = server_block(bad, daemons[0].port, self.cert, self.key).replace(
                    "proxy_request_buffering on;", "proxy_request_buffering off;\n    proxy_http_version 1.1;")
                self.nginx([server_block(good, daemons[0].port, self.cert, self.key), unbuffered])
                body = json.dumps({"sigil": "0" * 64}).encode()
                head, rest = self.chunked(body)
                status, reply = self.raw(good, head, later=rest)
                self.assertEqual(status, 200, reply)          # buffered: sent on with its length
                status, reply = self.raw(bad, head, later=rest)
                self.assertEqual(status, 400, reply)
                self.assertEqual(json.loads(reply)["message"], "Transfer-Encoding is not supported")
                self.assertEqual(self.raw(good, b"HEAD /v0/info HTTP/1.1\r\nHost: localhost\r\n"
                                                b"Connection: close\r\n\r\n")[0], 405)
                big = (b"POST /v0/adopt HTTP/1.1\r\nHost: localhost\r\nAuthorization: Bearer " + token.encode() +
                       b"\r\nContent-Length: 2000000\r\nConnection: close\r\n\r\n")
                self.assertEqual(self.raw(good, big)[0], 413)


if __name__ == "__main__":
    unittest.main()
