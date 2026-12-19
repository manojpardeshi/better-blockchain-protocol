"""Transport security (docs/WIRE.md "Transport security"): HTTPS, certificate verification,
refusal of insecure exposure and the operator-only listener, against the Python daemon."""

import json
import os
import signal
import subprocess
import sys
import tempfile
import unittest
import urllib.error
import urllib.request

from sigil import Network, Wallet
from sigil.server import (RemoteNetwork, RemoteStandby, RemoteWitness, StandbyServer, Unreachable, WitnessServer,
                          require_secure_exposure, tls_client_context)
from sigil.witness import Rejected
from tests.tls_pki import Pki

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def post(url: str, path: str, body: dict, token: str | None = None, cafile: str | None = None):
    """``(status, json)`` of a POST, certificate-verified when ``https``."""
    headers = {"Content-Type": "application/json"}
    if token:
        headers["Authorization"] = f"Bearer {token}"
    req = urllib.request.Request(url + path, json.dumps(body).encode(), headers)
    ctx = tls_client_context(cafile) if url.startswith("https") else None
    try:
        with urllib.request.urlopen(req, timeout=10, context=ctx) as r:
            return r.status, json.loads(r.read())
    except urllib.error.HTTPError as e:
        return e.code, json.loads(e.read())


class TlsCase(unittest.TestCase):
    def setUp(self):
        d = tempfile.TemporaryDirectory()
        self.addCleanup(d.cleanup)
        self.dir = d.name
        self.pki = Pki(self.dir, "good")
        self.cert, self.key = self.pki.issue()

    def serve(self, witness, **kw):
        srv = WitnessServer(witness, **kw).start()
        self.addCleanup(srv.stop)
        return srv


class HttpsPaymentTests(TlsCase):
    def test_payment_end_to_end_over_https(self):
        sim = Network()
        cid = sim.create_constellation("orion")
        servers = [self.serve(w, tls_cert=self.cert, tls_key=self.key) for w in sim.all_witnesses(cid)]
        for s in servers:
            self.assertTrue(s.url.startswith("https://127.0.0.1:"))
        net = RemoteNetwork({cid: [s.url for s in servers]}, cafile=self.pki.ca_file)
        self.assertEqual(len(net.witnesses(cid)), 4)
        alice, bob = Wallet("alice", net, cid), Wallet("bob", net, cid)
        coin = alice.issue("C", 10)
        alice.pay(bob, coin, 4)
        self.assertEqual(bob.balance(coin), 4)
        self.assertEqual(alice.balance(coin), 6)

    def test_ca_given_as_pem_text(self):
        sim = Network()
        cid = sim.create_constellation("pem", n=1)
        srv = self.serve(sim.all_witnesses(cid)[0], tls_cert=self.cert, tls_key=self.key)
        self.assertEqual(RemoteWitness(srv.url, cafile=self.pki.ca_pem).cid, cid)
        # ... and by hostname, which the certificate also covers
        self.assertEqual(RemoteWitness(srv.url.replace("127.0.0.1", "localhost"), cafile=self.pki.ca_file).cid, cid)

    def test_plain_http_clients_and_servers_do_not_mix(self):
        sim = Network()
        cid = sim.create_constellation("mix", n=1)
        tls = self.serve(sim.all_witnesses(cid)[0], tls_cert=self.cert, tls_key=self.key)
        with self.assertRaises(Unreachable):
            RemoteWitness(tls.url.replace("https", "http"), timeout=1)
        sim2 = Network()
        plain = self.serve(sim2.all_witnesses(sim2.create_constellation("p", n=1))[0])
        with self.assertRaises(Unreachable):
            RemoteWitness(plain.url.replace("http", "https"), timeout=1, cafile=self.pki.ca_file)

    def test_a_stalled_handshake_does_not_block_other_clients(self):
        import socket
        sim = Network()
        cid = sim.create_constellation("stall", n=1)
        srv = self.serve(sim.all_witnesses(cid)[0], tls_cert=self.cert, tls_key=self.key)
        port = srv.httpd.server_address[1]
        with socket.create_connection(("127.0.0.1", port)):  # connects, says nothing
            self.assertEqual(RemoteWitness(srv.url, cafile=self.pki.ca_file).cid, cid)

    def test_cert_and_key_go_together(self):
        sim = Network()
        cid = sim.create_constellation("half", n=1)
        with self.assertRaises(ValueError):
            WitnessServer(sim.all_witnesses(cid)[0], tls_cert=self.cert)


class VerificationTests(TlsCase):
    def setUp(self):
        super().setUp()
        self.sim = Network()
        self.cid = self.sim.create_constellation("verify", n=1)
        self.w = self.sim.all_witnesses(self.cid)[0]

    def test_a_certificate_from_an_untrusted_ca_is_refused(self):
        other = Pki(self.dir, "evil")
        cert, key = other.issue()
        srv = self.serve(self.w, tls_cert=cert, tls_key=key)
        with self.assertRaises(Unreachable) as e:
            RemoteWitness(srv.url, timeout=1, cafile=self.pki.ca_file)
        self.assertIn("CERTIFICATE_VERIFY_FAILED", str(e.exception))
        # System trust does not know the throwaway CA either.
        with self.assertRaises(Unreachable):
            RemoteWitness(srv.url, timeout=1)
        # The network treats such a witness like a crashed one.
        net = RemoteNetwork({self.cid: [srv.url]}, timeout=1, cafile=self.pki.ca_file)
        self.assertEqual(net.witnesses(self.cid), [])
        # Trusting the right CA works.
        self.assertEqual(RemoteWitness(srv.url, cafile=other.ca_file).cid, self.cid)

    def test_a_certificate_for_the_wrong_host_is_refused(self):
        cert, key = self.pki.issue("wrong", dns=("witness.example",), ips=("10.9.8.7",))
        srv = self.serve(self.w, tls_cert=cert, tls_key=key)
        with self.assertRaises(Unreachable) as e:
            RemoteWitness(srv.url, timeout=1, cafile=self.pki.ca_file)  # trusted CA, wrong names
        self.assertIn("mismatch", str(e.exception))

    def test_there_is_no_way_to_skip_verification(self):
        ctx = tls_client_context(self.pki.ca_file)
        self.assertEqual(ctx.verify_mode.name, "CERT_REQUIRED")
        self.assertTrue(ctx.check_hostname)
        import inspect
        for cls in (RemoteWitness, RemoteStandby, RemoteNetwork):
            self.assertFalse([p for p in inspect.signature(cls).parameters if "verify" in p or "insecure" in p])

    def test_a_standby_probes_https_members_with_its_ca(self):
        sim = Network()
        cid = sim.create_constellation("probe", n=1, successor={"n": 1, "dead_man": 10_000})
        member = self.serve(sim.all_witnesses(cid)[0], tls_cert=self.cert, tls_key=self.key)
        standby = sim.committee(cid)[0]
        sb = StandbyServer(standby, cafile=self.pki.ca_file, tls_cert=self.cert, tls_key=self.key,
                           admin_token="t").start()
        self.addCleanup(sb.stop)
        self.assertEqual(sb.probe([member.url]), 1)
        distrusting = StandbyServer(standby, admin_token="t").start()
        self.addCleanup(distrusting.stop)
        self.assertEqual(distrusting.probe([member.url]), 0)


class DirectoryTests(TlsCase):
    def test_ca_and_admin_entries(self):
        sim = Network()
        cid = sim.create_constellation("dir", n=1)
        srv = self.serve(sim.all_witnesses(cid)[0], tls_cert=self.cert, tls_key=self.key, admin_token="tok",
                         admin_port=0)
        for form in ({"constellations": {cid: [srv.url]}, "ca": os.path.basename(self.pki.ca_file),
                      "admin": {srv.url: srv.admin_url}},
                     {cid: [srv.url], "ca": os.path.basename(self.pki.ca_file), "admin": {srv.url: srv.admin_url}},
                     {cid: [srv.url], "ca": self.pki.ca_pem}):
            net = RemoteNetwork.from_directory(form, base=self.dir)
            self.assertEqual(len(net.witnesses(cid)), 1, form)
        with self.assertRaises(ValueError):
            RemoteNetwork.from_directory({cid: [srv.url], "ca": "missing.pem"}, base=self.dir)
        # No "ca": system trust, so the throwaway CA is not accepted.
        self.assertEqual(RemoteNetwork.from_directory({cid: [srv.url]}).witnesses(cid), [])

    def test_operator_calls_follow_the_admin_map(self):
        sim = Network()
        cid = sim.create_constellation("map", n=1)
        srv = self.serve(sim.all_witnesses(cid)[0], tls_cert=self.cert, tls_key=self.key, admin_token="tok",
                         admin_port=0)
        net = RemoteNetwork({cid: [srv.url]}, cafile=self.pki.ca_file, admin_urls={srv.url: srv.admin_url})
        w = net.witnesses(cid)[0]
        self.assertEqual(w.admin_url, srv.admin_url)
        w.admin_token = "tok"
        self.assertEqual(w.settled_records(), {"settled": [], "checkpointed": w.settled_records()["checkpointed"]})
        plain = RemoteWitness(srv.url, cafile=self.pki.ca_file, admin_token="tok")  # no admin_url
        with self.assertRaises(Rejected):
            plain.settled_records()


class AdminListenerTests(TlsCase):
    def setUp(self):
        super().setUp()
        sim = Network()
        self.cid = sim.create_constellation("adm", n=1)
        self.srv = self.serve(sim.all_witnesses(self.cid)[0], admin_token="s3cret", admin_port=0)

    def test_operator_call_is_refused_on_the_public_listener_even_with_the_token(self):
        code, out = post(self.srv.url, "/v0/settled", {}, "s3cret")
        self.assertEqual((code, out["error"]), (403, "rejected"))
        self.assertIn("admin listener", out["message"])
        code, out = post(self.srv.url, "/v0/freeze", {"charter": {}}, "s3cret")
        self.assertEqual(code, 403)

    def test_operator_call_is_served_on_the_admin_listener_with_the_token(self):
        code, out = post(self.srv.admin_url, "/v0/settled", {}, "s3cret")
        self.assertEqual(code, 200, out)
        self.assertIn("settled", out["ok"])

    def test_the_admin_listener_still_wants_the_token(self):
        for token in (None, "wrong"):
            code, out = post(self.srv.admin_url, "/v0/settled", {}, token)
            self.assertEqual((code, out["error"]), (403, "rejected"))
            self.assertIn("token", out["message"])

    def test_the_admin_listener_serves_only_operator_calls_and_info(self):
        with urllib.request.urlopen(self.srv.admin_url + "/v0/info", timeout=5) as r:
            self.assertEqual(json.loads(r.read())["ok"]["constellation"], self.cid)
        self.assertEqual(post(self.srv.admin_url, "/v0/status", {"sigil": "00" * 32}, "s3cret")[0], 404)
        with self.assertRaises(urllib.error.HTTPError) as e:
            urllib.request.urlopen(self.srv.admin_url + "/v0/charters", timeout=5)
        self.assertEqual(e.exception.code, 404)

    def test_the_public_listener_serves_everything_else(self):
        self.assertEqual(post(self.srv.url, "/v0/status", {"sigil": "00" * 32})[0], 200)

    def test_without_the_flag_the_token_works_on_the_main_listener(self):
        sim = Network()
        sim.create_constellation("plain", n=1)
        srv = self.serve(sim.all_witnesses(sim.registry.ids()[0])[0], admin_token="tok")
        self.assertIsNone(srv.admin_url)
        self.assertEqual(post(srv.url, "/v0/settled", {}, "tok")[0], 200)
        self.assertEqual(post(srv.url, "/v0/settled", {}, None)[0], 403)

    def test_an_admin_listener_needs_a_token(self):
        sim = Network()
        sim.create_constellation("notoken", n=1)
        with self.assertRaises(ValueError):
            WitnessServer(sim.all_witnesses(sim.registry.ids()[0])[0], admin_port=0)


class DaemonFlagTests(unittest.TestCase):
    """``python -m sigil.witnessd run`` with the transport flags (a real process)."""

    def setUp(self):
        d = tempfile.TemporaryDirectory()
        self.addCleanup(d.cleanup)
        self.dir = d.name
        env = dict(os.environ, PYTHONPATH=ROOT)
        self.env = env
        key = os.path.join(self.dir, "k.json")
        self.run_d("keygen", "--out", key)
        reg = os.path.join(self.dir, "reg.json")
        cid = self.run_d("genesis", "--name", "t", "--keys", key, "--out", reg).stdout.strip()
        self.base = ["run", "--key", key, "--registry", reg, "--constellation", cid,
                     "--store", os.path.join(self.dir, "s.db")]
        self.token = os.path.join(self.dir, "tok")
        with open(self.token, "w") as f:
            f.write("tok\n")

    def run_d(self, *args, timeout=30):
        return subprocess.run([sys.executable, "-m", "sigil.witnessd", *args], cwd=ROOT, env=self.env,
                              capture_output=True, text=True, timeout=timeout)

    def test_non_loopback_plain_http_is_refused(self):
        for host in ("0.0.0.0", "::", "192.0.2.1", "example.org"):
            p = self.run_d(*self.base, "--host", host, "--port", "0")
            self.assertNotEqual(p.returncode, 0, host)
            self.assertIn("--insecure-http", p.stderr)
            self.assertIn(host, p.stderr)
        self.assertFalse(os.path.exists(os.path.join(self.dir, "s.db")), "refused before opening the store")

    def test_an_exposed_admin_listener_is_refused_too(self):
        p = self.run_d(*self.base, "--port", "0", "--admin-token", self.token, "--admin-host", "0.0.0.0",
                       "--admin-port", "0")
        self.assertNotEqual(p.returncode, 0)
        self.assertIn("--admin-host 0.0.0.0", p.stderr)

    def test_flag_combinations_are_checked(self):
        cert, key = Pki(self.dir).issue()
        for args, want in ((["--tls-cert", cert], "go together"),
                           (["--admin-port", "0"], "--admin-token"),
                           (["--admin-host", "127.0.0.1"], "--admin-port")):
            p = self.run_d(*self.base, "--port", "0", *args)
            self.assertNotEqual(p.returncode, 0)
            self.assertIn(want, p.stderr)

    def spawn(self, *args):
        # A daemon starts only from an initialised store (the refusals above never get that far).
        self.assertEqual(self.run_d("init-store", *self.base[1:]).returncode, 0)
        p = subprocess.Popen([sys.executable, "-m", "sigil.witnessd", *self.base, *args], cwd=ROOT, env=self.env,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        self.addCleanup(lambda: (p.poll() is None and p.send_signal(signal.SIGKILL), p.wait(), p.stdout.close()))
        line = p.stdout.readline()
        self.assertIn("listening on", line, line)
        return p, line

    def test_insecure_http_flag_allows_it(self):
        p, line = self.spawn("--host", "0.0.0.0", "--port", "0", "--insecure-http")
        self.assertIn("http://0.0.0.0:", line)
        p.send_signal(signal.SIGTERM)
        self.assertEqual(p.wait(10), 0)

    def test_tls_and_admin_listener_in_a_real_daemon(self):
        pki = Pki(self.dir)
        cert, key = pki.issue()
        # A non-loopback bind is fine with TLS; the test reaches it over loopback.
        p, line = self.spawn("--host", "0.0.0.0", "--port", "0", "--tls-cert", cert, "--tls-key", key,
                             "--admin-token", self.token, "--admin-port", "0")
        self.assertIn("https://0.0.0.0:", line)
        url = "https://127.0.0.1:" + line.split("https://0.0.0.0:")[1].split()[0]
        admin = "https://" + line.split("operator calls on https://")[1].strip().rstrip(")")
        self.assertEqual(RemoteWitness(url, cafile=pki.ca_file).pk[:6], line.split()[1][:6])
        self.assertEqual(post(url, "/v0/settled", {}, "tok", pki.ca_file)[0], 403)
        self.assertEqual(post(admin, "/v0/settled", {}, "tok", pki.ca_file)[0], 200)
        p.send_signal(signal.SIGTERM)
        self.assertEqual(p.wait(10), 0)


class ExposurePolicyTests(unittest.TestCase):
    def test_policy(self):
        require_secure_exposure([("--host", "127.0.0.1"), ("--host", "localhost"), ("--host", "::1")], False)
        require_secure_exposure([("--host", "0.0.0.0")], True)
        require_secure_exposure([("--host", "0.0.0.0")], False, True)
        with self.assertRaises(ValueError):
            require_secure_exposure([("--host", "127.0.0.1"), ("--admin-host", "10.0.0.5")], False)


if __name__ == "__main__":
    unittest.main()
