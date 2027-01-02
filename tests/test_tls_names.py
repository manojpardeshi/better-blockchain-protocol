"""TLS name verification in every Python client, driven by ``tests/tls_name_cases.json``.

Each row is a hostile (or legitimate) certificate and the host the client dials; the verdict must
be the one in the table. The Rust prober gets the same table in
``rust/sigil-witness/tests/tls_names.rs``, so the two stacks cannot drift apart without a test
failing on one side. Connections are redirected to a loopback server through
``socket.create_connection`` so that any host name can be exercised, while URL parsing, the
context and the handshake are the product code's own.
"""

import json
import os
import socket
import ssl
import tempfile
import unittest
import warnings
from contextlib import nullcontext
from unittest import mock

from sigil import Network
from sigil.server import (RemoteNetwork, RemoteStandby, RemoteWitness, Unreachable, WitnessServer,
                          split_member_url, tls_client_context, tls_server_name)
from tests.tls_forge import forge

HERE = os.path.dirname(os.path.abspath(__file__))
with open(os.path.join(HERE, "tls_name_cases.json")) as _f:
    CASES = json.load(_f)["cases"]

VERIFY_WORDS = ("certificate", "hostname", "ip address mismatch", "null", "verify", "not valid", "name",
                "control characters", "idna", "invalid", "label empty", "plain http(s) url")


def redirected(port: int):
    """Patch ``socket.create_connection`` so every address reaches the loopback server at ``port``."""
    real = socket.create_connection

    def connect(address, timeout=socket._GLOBAL_DEFAULT_TIMEOUT, *a, **kw):
        return real(("127.0.0.1", port), timeout, *a, **kw)
    return mock.patch("socket.create_connection", connect)


class NameTable(unittest.TestCase):
    def setUp(self):
        d = tempfile.TemporaryDirectory()
        self.addCleanup(d.cleanup)
        self.dir = d.name
        self.sim = Network()
        self.cid = self.sim.create_constellation("names", n=1)
        self.w = self.sim.all_witnesses(self.cid)[0]

    def serve(self, case: dict):
        files = forge(self.dir, case["cert"], case["id"])
        # What is under test is the client: a daemon will not start with the expired server certificate
        # (tests/test_tls_files.py), so that one check is switched off to serve it.
        with mock.patch("sigil.configfiles.check_server_certificates") if case["id"] == "expired" else nullcontext():
            srv = WitnessServer(self.w, tls_cert=files["chain_file"], tls_key=files["key_file"]).start()
        self.addCleanup(srv.stop)
        return srv, files["ca_file"]

    def verdict(self, make, case, srv, ca):
        url = f"https://{case['host']}:{srv.httpd.server_address[1]}"
        try:
            with redirected(srv.httpd.server_address[1]):
                make(url, ca)
        except Unreachable as e:
            return "reject", str(e)
        return "accept", ""

    def clients(self):
        def network(url, ca):
            net = RemoteNetwork({self.cid: [url]}, timeout=3, cafile=ca)
            if not net.witnesses(self.cid):
                raise Unreachable(f"{url}: certificate verify failed (no witness reachable)")
        return {"RemoteWitness": lambda url, ca: RemoteWitness(url, timeout=3, cafile=ca),
                # A standby is the client of the operator calls: the same handshake, built without
                # contacting a member. The network treats an unverifiable member as a crashed one.
                "RemoteStandby": lambda url, ca: RemoteStandby(url, timeout=3, cafile=ca),
                "RemoteNetwork": network}

    def test_every_client_gives_the_tabled_verdict(self):
        for case in CASES:
            srv, ca = self.serve(case)
            for what, make in self.clients().items():
                with self.subTest(client=what, case=case["id"]):
                    got, why = self.verdict(make, case, srv, ca)
                    self.assertEqual(got, case.get("expect_py", case["expect"]), f"{case['note']} ({why})")
                    if got == "reject":
                        self.assertTrue(any(w in why.lower() for w in VERIFY_WORDS), why)

    def test_the_table_is_not_vacuous(self):
        verdicts = {c["expect"] for c in CASES}
        self.assertEqual(verdicts, {"accept", "reject"})
        self.assertGreater(sum(c["expect"] == "accept" for c in CASES), 8)


class ServerNameTable(unittest.TestCase):
    """``tls_server_name`` over the same table the Rust twin reads (IDN and trailing-dot policy)."""

    def test_table(self):
        with open(os.path.join(HERE, "tls_name_cases.json")) as f:
            rows = json.load(f)["server_names"]["cases"]
        for host, want in rows:
            with self.subTest(host=host):
                if want is None:
                    with self.assertRaises(ValueError):
                        tls_server_name(host)
                else:
                    self.assertEqual(tls_server_name(host), want)

    def test_urls_with_refused_hosts_do_not_parse(self):
        for url in ("https://b\u00fccher.example:1", "http://good.example..:1", "https://127.0.0.1.:1"):
            with self.subTest(url=url), self.assertRaises(ValueError):
                split_member_url(url)
        self.assertEqual(split_member_url("https://good.example.:8443").hostname, "good.example.")


class WeakCrypto(unittest.TestCase):
    """Python-only (rcgen cannot build these): the client context refuses weak keys and signatures.

    The server side is a bare ``ssl`` server at security level 0, because ``WitnessServer`` itself
    will not load a 1024-bit key."""

    def handshake(self, spec: dict) -> str:
        import threading
        with tempfile.TemporaryDirectory() as d:
            files = forge(d, {"dns": ["localhost"], **spec}, "w")
            sctx = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
            sctx.set_ciphers("ALL:@SECLEVEL=0")
            sctx.load_cert_chain(files["chain_file"], files["key_file"])
            lsock = socket.socket()
            lsock.bind(("127.0.0.1", 0))
            lsock.listen(1)

            def run():
                try:
                    conn, _ = lsock.accept()
                    with sctx.wrap_socket(conn, server_side=True) as t:
                        t.recv(1)
                except (OSError, ssl.SSLError):
                    pass
            th = threading.Thread(target=run, daemon=True)
            th.start()
            try:
                raw = socket.create_connection(("127.0.0.1", lsock.getsockname()[1]), 3)
                try:
                    with tls_client_context(files["ca_file"]).wrap_socket(raw, server_hostname="localhost"):
                        return "accept"
                except ssl.SSLCertVerificationError:
                    return "reject"
            finally:
                lsock.close()
                th.join(3)

    def test_the_control_handshakes(self):
        self.assertEqual(self.handshake({}), "accept")

    def test_a_weak_key_is_refused(self):
        # (``cryptography`` will not sign a certificate with SHA-1 or MD5, so those cannot be built.)
        self.assertEqual(self.handshake({"key": "rsa1024"}), "reject")


class ProtocolVersions(unittest.TestCase):
    """TLS 1.0 and 1.1 are never negotiated, in either direction."""

    def setUp(self):
        d = tempfile.TemporaryDirectory()
        self.addCleanup(d.cleanup)
        self.files = forge(d.name, {"dns": ["localhost"], "ip": ["127.0.0.1"]}, "v")

    @staticmethod
    def legacy(server: bool):
        with warnings.catch_warnings():
            warnings.simplefilter("ignore", DeprecationWarning)
            ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER if server else ssl.PROTOCOL_TLS_CLIENT)
            ctx.set_ciphers("ALL:@SECLEVEL=0")
            ctx.minimum_version, ctx.maximum_version = ssl.TLSVersion.TLSv1, ssl.TLSVersion.TLSv1_1
        return ctx

    def old_server(self):
        """A TLS 1.0/1.1-only server (a legacy ``ssl`` context), one connection at a time."""
        import threading
        ctx = self.legacy(True)
        ctx.load_cert_chain(self.files["chain_file"], self.files["key_file"])
        lsock = socket.socket()
        lsock.bind(("127.0.0.1", 0))
        lsock.listen(8)
        stop = threading.Event()

        def run():
            lsock.settimeout(0.2)
            while not stop.is_set():
                try:
                    conn, _ = lsock.accept()
                except OSError:
                    continue
                try:
                    with ctx.wrap_socket(conn, server_side=True) as t:
                        t.recv(1)
                        t.sendall(b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\n{}")
                except (OSError, ssl.SSLError):
                    pass
        th = threading.Thread(target=run, daemon=True)
        th.start()
        self.addCleanup(lambda: (stop.set(), th.join(), lsock.close()))
        return lsock.getsockname()[1]

    def test_the_legacy_pair_handshakes(self):
        """Control: a TLS 1.1 client reaches this test server, so the refusals below are the clients' doing."""
        port = self.old_server()
        ctx = self.legacy(False)
        ctx.load_verify_locations(self.files["ca_file"])
        with ctx.wrap_socket(socket.create_connection(("127.0.0.1", port)), server_hostname="localhost") as t:
            self.assertEqual(t.version(), "TLSv1.1")

    def test_a_client_refuses_a_server_that_offers_only_tls_1_1(self):
        port = self.old_server()
        with self.assertRaises(Unreachable) as e:
            RemoteWitness(f"https://localhost:{port}", timeout=3, cafile=self.files["ca_file"])
        self.assertTrue(any(w in str(e.exception).lower() for w in ("version", "protocol", "handshake", "alert")),
                        str(e.exception))

    def test_the_client_context_floor_is_tls_1_2(self):
        ctx = tls_client_context(self.files["ca_file"])
        self.assertGreaterEqual(ctx.minimum_version, ssl.TLSVersion.TLSv1_2)
        self.assertTrue(ctx.check_hostname)
        self.assertEqual(ctx.verify_mode, ssl.CERT_REQUIRED)

    def test_the_python_server_refuses_a_client_that_offers_only_tls_1_1(self):
        sim = Network()
        cid = sim.create_constellation("old", n=1)
        srv = WitnessServer(sim.all_witnesses(cid)[0], tls_cert=self.files["chain_file"],
                            tls_key=self.files["key_file"]).start()
        self.addCleanup(srv.stop)
        port = srv.httpd.server_address[1]
        ctx = self.legacy(False)
        ctx.load_verify_locations(self.files["ca_file"])
        with self.assertRaises(ssl.SSLError):
            with ctx.wrap_socket(socket.create_connection(("127.0.0.1", port)), server_hostname="localhost") as t:
                t.sendall(b"GET /v0/info HTTP/1.1\r\n\r\n")
                t.recv(1)


class ResumptionAcrossNames(unittest.TestCase):
    """Clients share one context per CA bundle. A TLS session established for one host name must not
    let a connection to another name skip name verification."""

    def test_a_session_is_not_resumed_for_another_name(self):
        with tempfile.TemporaryDirectory() as d:
            files = forge(d, {"dns": ["good.example"]}, "r")
            sim = Network()
            cid = sim.create_constellation("resume", n=1)
            srv = WitnessServer(sim.all_witnesses(cid)[0], tls_cert=files["chain_file"],
                                tls_key=files["key_file"]).start()
            try:
                port = srv.httpd.server_address[1]
                ctx = tls_client_context(files["ca_file"])
                with redirected(port):
                    first = ctx.wrap_socket(socket.create_connection(("good.example", port)),
                                            server_hostname="good.example")
                    first.recv(0)
                    session = first.session
                    first.close()
                    for name in ("evil.example", "good.example.evil.example"):
                        with self.assertRaises(ssl.SSLCertVerificationError):
                            ctx.wrap_socket(socket.create_connection((name, port)), server_hostname=name,
                                            session=session)
                    # and the client code path, which shares the cached context
                    with self.assertRaises(Unreachable):
                        RemoteWitness(f"https://evil.example:{port}", timeout=3, cafile=files["ca_file"])
                    self.assertEqual(RemoteWitness(f"https://good.example:{port}", timeout=3,
                                                   cafile=files["ca_file"]).cid, cid)
            finally:
                srv.stop()


if __name__ == "__main__":
    unittest.main()
