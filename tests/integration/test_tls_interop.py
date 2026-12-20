"""Transport security across implementations: mixed Rust+Python constellations over HTTPS,
the Rust daemon's certificate checks, insecure-exposure refusal and operator-only listener."""

import json
import os
import signal
import socket
import subprocess
import time
import urllib.error
import urllib.request

from sigil.server import RemoteNetwork, RemoteWitness, Unreachable, tls_client_context
from sigil.wallet import Wallet
from sigil.witness import Rejected
from tests.integration.compat_harness import free_port
from tests.integration.harness import MIXED, ROOT, Constellations, IntegrationCase, _env, poll
from tests.tls_pki import Pki


class TlsConstellations(Constellations):
    """A ``Constellations`` whose witnesses all speak HTTPS (``--tls-cert/--tls-key``)."""

    ca_file: str

    def url(self, i: int) -> str:
        return f"https://{self.host}:{self.witnesses[i]['port']}"

    def wait_ready(self, i: int, timeout: float = 30) -> None:
        deadline = time.monotonic() + timeout
        ctx = tls_client_context(self.ca_file)
        want = self.expected_pk(i)
        while True:
            p = self.procs.get(i)
            if p is not None and p.poll() is not None:
                with open(self.witnesses[i]["log"], errors="replace") as f:
                    raise RuntimeError(f"{self.witnesses[i]['name']} exited:\n{f.read()[-2000:]}")
            try:
                with urllib.request.urlopen(self.url(i) + "/v0/info", timeout=1, context=ctx) as r:
                    if json.loads(r.read())["ok"]["pk"] == want:
                        return
            except (OSError, ValueError, KeyError):
                pass
            if time.monotonic() > deadline:
                raise TimeoutError(f"{self.witnesses[i]['name']} did not come up")
            time.sleep(0.05)


def _listening(port: int) -> bool:
    try:
        with socket.create_connection(("127.0.0.1", port), timeout=1):
            return True
    except OSError:
        return False


def post(url, path, body, token=None, cafile=None):
    headers = {"Content-Type": "application/json"}
    if token:
        headers["Authorization"] = f"Bearer {token}"
    req = urllib.request.Request(url + path, json.dumps(body).encode(), headers)
    try:
        with urllib.request.urlopen(req, timeout=10, context=tls_client_context(cafile)) as r:
            return r.status, json.loads(r.read())
    except urllib.error.HTTPError as e:
        return e.code, json.loads(e.read())


class TlsInteropTests(IntegrationCase):
    def setUp(self):
        super().setUp()
        self.pki = Pki(self.tmp, "ca")
        self.cert, self.key = self.pki.issue()
        self.c = TlsConstellations(os.path.join(self.tmp, "net"))
        self.c.ca_file = self.pki.ca_file
        self.addCleanup(self.c.stop_all, signal.SIGKILL)
        self.tls = ["--tls-cert", self.cert, "--tls-key", self.key]

    def start(self, name="orion", kinds=MIXED, extra=None):
        args = {"rust": list(self.tls), "python": list(self.tls)}
        for k, v in (extra or {}).items():
            args[k] += list(v)
        return self.c.constellation(name, kinds, extra=args)

    def test_mixed_constellation_pays_over_https(self):
        cid, idx = self.start()
        for i in idx:
            self.assertTrue(self.c.url(i).startswith("https://"))
        net = self.net(cafile=self.pki.ca_file)
        self.assertEqual(len(net.witnesses(cid)), 4)
        alice, bob = Wallet("alice", net, cid), Wallet("bob", net, cid)
        coin = alice.issue("C", 10)
        alice.pay(bob, coin, 4)
        self.assertEqual(bob.balance(coin), 4)
        self.assertEqual(alice.balance(coin), 6)

    def test_clients_refuse_untrusted_and_misnamed_certificates(self):
        cid, idx = self.start(kinds=["rust", "python"])
        url = self.c.url(idx[0])  # Rust
        other = Pki(self.tmp, "evil")
        with self.assertRaises(Unreachable):
            RemoteWitness(url, timeout=1, cafile=other.ca_file)
        with self.assertRaises(Unreachable):
            RemoteWitness(url, timeout=1)  # system trust
        for i in idx:
            self.assertEqual(RemoteWitness(self.c.url(i), cafile=self.pki.ca_file).cid, cid)
        net = RemoteNetwork({cid: [self.c.url(i) for i in idx]}, timeout=1, cafile=other.ca_file)
        self.assertEqual(net.witnesses(cid), [])
        # A certificate from the trusted CA that does not name this host.
        wrong, wkey = self.pki.issue("wrong", dns=("witness.example",), ips=("10.9.8.7",))
        for kind in ("rust", "python"):
            cid2, idx2 = self.c.constellation(f"w-{kind}", [kind], start=False,
                                              extra={kind: ["--tls-cert", wrong, "--tls-key", wkey]})
            self.c.start(idx2[0])
            self.addCleanup(self.c.kill, idx2[0])
            port = self.c.witnesses[idx2[0]]["port"]
            poll(lambda: _listening(port), what=f"{kind} listening")
            with self.assertRaises(Unreachable) as e:
                RemoteWitness(self.c.url(idx2[0]), timeout=1, cafile=self.pki.ca_file)
            self.assertIn("mismatch", str(e.exception), kind)

    def test_both_daemons_refuse_a_client_that_offers_only_tls_1_0_or_1_1(self):
        import ssl
        import warnings
        cid, idx = self.start(kinds=["rust", "python"])
        for i, kind in zip(idx, ("rust", "python")):
            port = self.c.witnesses[i]["port"]
            for lo, hi in (("TLSv1", "TLSv1"), ("TLSv1_1", "TLSv1_1")):
                with self.subTest(kind=kind, offered=lo):
                    with warnings.catch_warnings():
                        warnings.simplefilter("ignore", DeprecationWarning)
                        ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_CLIENT)
                        ctx.set_ciphers("ALL:@SECLEVEL=0")
                        ctx.minimum_version = getattr(ssl.TLSVersion, lo)
                        ctx.maximum_version = getattr(ssl.TLSVersion, hi)
                    ctx.load_verify_locations(self.pki.ca_file)
                    with self.assertRaises((ssl.SSLError, ConnectionError, TimeoutError)):
                        with ctx.wrap_socket(socket.create_connection(("127.0.0.1", port), timeout=5),
                                             server_hostname="127.0.0.1"):
                            pass
            # ... and a modern client still works
            self.assertEqual(RemoteWitness(self.c.url(i), cafile=self.pki.ca_file).cid, cid)

    def test_rust_daemon_stalled_or_plain_clients_do_not_block_tls_clients(self):
        cid, idx = self.start(kinds=["rust"])
        port = self.c.witnesses[idx[0]]["port"]
        with socket.create_connection(("127.0.0.1", port)):
            self.assertEqual(RemoteWitness(self.c.url(idx[0]), cafile=self.pki.ca_file).cid, cid)
        # A plain-HTTP client of a TLS listener gets no answer, and the daemon carries on.
        with self.assertRaises(Unreachable):
            RemoteWitness(f"http://127.0.0.1:{port}", timeout=1)
        self.assertEqual(RemoteWitness(self.c.url(idx[0]), cafile=self.pki.ca_file).cid, cid)

    def test_admin_listener_on_both_implementations(self):
        for kind in ("rust", "python"):
            with self.subTest(kind=kind):
                admin_port = free_port()
                c = TlsConstellations(os.path.join(self.tmp, f"adm-{kind}"))
                c.ca_file = self.pki.ca_file
                self.addCleanup(c.stop_all, signal.SIGKILL)
                cid, idx = c.constellation("adm", [kind], extra={kind: [*self.tls, "--admin-port", str(admin_port)]})
                url, admin = c.url(idx[0]), f"https://127.0.0.1:{admin_port}"
                ca, token = self.pki.ca_file, c.token
                code, out = post(url, "/v0/settled", {}, token, ca)       # valid token, public listener
                self.assertEqual((code, out["error"]), (403, "rejected"))
                self.assertIn("admin listener", out["message"])
                self.assertEqual(post(admin, "/v0/settled", {}, token, ca)[0], 200)
                for bad in (None, "nope"):
                    code, out = post(admin, "/v0/settled", {}, bad, ca)   # no or wrong token
                    self.assertEqual((code, out["error"]), (403, "rejected"))
                self.assertEqual(post(admin, "/v0/status", {"sigil": "00" * 32}, token, ca)[0], 404)
                self.assertEqual(post(url, "/v0/status", {"sigil": "00" * 32}, None, ca)[0], 200)
                w = RemoteWitness(url, cafile=ca, admin_token=token, admin_url=admin)
                self.assertIn("settled", w.settled_records())
                with self.assertRaises(Rejected):
                    RemoteWitness(url, cafile=ca, admin_token=token).settled_records()

    def test_non_loopback_plain_http_is_refused_by_both_daemons(self):
        cid, idx = self.c.constellation("ref", ["rust", "python"], start=False)
        for i in idx:
            w = self.c.witnesses[i]
            for host in ("0.0.0.0", "192.0.2.1"):
                cmd = self.c.command(i)
                cmd[cmd.index("--host") + 1] = host
                p = subprocess.run(cmd, cwd=ROOT, env=_env(), capture_output=True, text=True, timeout=30)
                self.assertNotEqual(p.returncode, 0, (w["kind"], host))
                self.assertIn("--insecure-http", p.stderr, (w["kind"], host, p.stdout))
            # with the flag it is served as plain HTTP, and with TLS it needs no flag
            self.c.ensure_store(i)   # `run` never creates a store
            cmd = self.c.command(i)
            cmd[cmd.index("--host") + 1] = "0.0.0.0"
            for extra, scheme in ((["--insecure-http"], "http"), (self.tls, "https")):
                port = free_port()
                cmd2 = [*cmd]
                cmd2[cmd2.index("--port") + 1] = str(port)
                cmd2 += extra
                p = subprocess.Popen(cmd2, cwd=ROOT, env=_env(), stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
                self.addCleanup(lambda p=p: (p.poll() is None and p.kill(), p.wait(), p.stdout.close()))
                line = p.stdout.readline()
                self.assertIn(f"listening on {scheme}://0.0.0.0:{port}", line)
                p.send_signal(signal.SIGTERM)
                self.assertEqual(p.wait(15), 0, w["kind"])
