"""Red-team pass over how clients find and reach members (docs/AI_THREAT_MODEL.md section 3.2).

URL parsing, redirects and proxies, the directory file (``ca``, ``admin``) and mixed-scheme
directories, against the real clients and real servers. Each class is one finding (``NET-n``) or a
property that was attacked and holds.
"""

import json
import os
import socket
import tempfile
import threading
import unittest
from unittest import mock

from sigil import Network
from sigil.server import RemoteNetwork, RemoteStandby, RemoteWitness, Unreachable, WitnessServer, split_member_url
from sigil.stampdesk_client import DeskClient
from tests.tls_pki import Pki


class Listener:
    """A raw TCP listener that records connections and answers each with ``reply(request_bytes)``."""

    def __init__(self, reply=None):
        self.reply = reply or (lambda req: b"HTTP/1.1 404 Not Found\r\nContent-Length: 0\r\n\r\n")
        self.sock = socket.socket()
        self.sock.bind(("127.0.0.1", 0))
        self.sock.listen(16)
        self.port = self.sock.getsockname()[1]
        self.requests: list[bytes] = []
        self.connections = 0
        self._stop = False
        self._t = threading.Thread(target=self._run, daemon=True)
        self._t.start()

    @property
    def url(self) -> str:
        return f"http://127.0.0.1:{self.port}"

    def _run(self):
        self.sock.settimeout(0.1)
        while not self._stop:
            try:
                conn, _ = self.sock.accept()
            except OSError:
                continue
            self.connections += 1
            try:
                conn.settimeout(2)
                req = conn.recv(65536)
                self.requests.append(req)
                conn.sendall(self.reply(req))
            except OSError:
                pass
            finally:
                conn.close()

    def close(self):
        self._stop = True
        self._t.join(2)
        self.sock.close()


def info_for(w) -> dict:
    return {"pk": w.pk, "constellation": w.cid if hasattr(w, "cid") else None, "version": 0, "features": []}


class Net1UrlConfusion(unittest.TestCase):
    """NET-1: ``urlsplit`` reads ``http://good.example@evil.example/`` as host ``evil.example``, ``\\`` and a
    zone id as part of the host and ``:/`` as no port, while a human, a browser or another parser reads the
    URL differently. The clients now refuse every such spelling before any socket is opened."""

    HOSTILE = [
        "http://good.example@evil.example:80", "http://user:pw@127.0.0.1:80", "https://good.example:443@evil.example",
        "http://127.0.0.1:80\\@evil.example", "http://good.example\\.evil.example:80", "http://good.example\\@evil:80",
        "http://[fe80::1%25eth0]:80", "http://[fe80::1%eth0]:80", "http://127.0.0.1:0", "http://127.0.0.1:65536",
        "http://127.0.0.1:99999", "http://127.0.0.1:-1", "http://127.0.0.1:80abc", "http://127.0.0.1:",
        "http://127.0.0.1:80?x=@evil.example", "http://127.0.0.1:80#@evil.example", "http://evil.example#@good.example:80",
        " http://127.0.0.1:80", "http://127.0.0.1:80 ", "http://127.0.0.1:80\n", "http://good.example\t.evil.example:80",
        "http://good.example\x00.evil.example:80", "http://good.example\x7f:80", "http://good .example:80",
        "ftp://127.0.0.1:80", "file:///etc/passwd", "//127.0.0.1:80", "127.0.0.1:80", "http://", "https:///v0", "",
        "http://[::1:80", "http://::1:80",
    ]

    def test_no_client_connects_for_any_of_them(self):
        def refuse(*a, **kw):
            raise AssertionError(f"a connection was attempted to {a[:1]}")
        for url in self.HOSTILE:
            with self.subTest(url=url):
                with mock.patch("socket.create_connection", refuse), \
                        mock.patch("http.client.HTTPConnection.connect", refuse):
                    for make in (lambda: RemoteWitness(url, timeout=1), lambda: RemoteStandby(url, timeout=1),
                                 lambda: DeskClient(url, 1).info()):
                        with self.assertRaises((Unreachable, ValueError)):
                            make()
                    self.assertEqual(RemoteNetwork({"c": [url]}, timeout=1).witnesses("c"), [])
                self.assertRaises(ValueError, split_member_url, url)

    def test_the_legitimate_spellings_are_unchanged(self):
        for url, host, port in (("http://127.0.0.1:80", "127.0.0.1", 80), ("https://localhost:7000/", "localhost", 7000),
                                ("http://[::1]:7000", "::1", 7000), ("https://Example.COM", "example.com", None),
                                ("http://10.0.0.1:1/prefix", "10.0.0.1", 1)):
            u = split_member_url(url)
            self.assertEqual((u.hostname, u.port), (host, port))


class Net2NoRedirectNoProxyNoAltSvc(unittest.TestCase):
    """Property (CHECKED, HOLDS): a member's 3xx, ``Location`` and ``Alt-Svc`` are never followed or honoured,
    and the environment's proxies are not used. The clients use ``http.client`` directly; ``urllib``'s opener
    (which does both) is not involved. A witness client that quietly used ``HTTP_PROXY`` would send every
    vote request through a third party."""

    def setUp(self):
        self.evil = Listener()
        self.addCleanup(self.evil.close)
        self.proxy = Listener()
        self.addCleanup(self.proxy.close)

    def redirecting(self, status=302, **extra):
        headers = {"Location": self.evil.url + "/v0/info", "Alt-Svc": f'h2="127.0.0.1:{self.evil.port}"', **extra}
        head = "".join(f"{k}: {v}\r\n" for k, v in headers.items())
        return Listener(lambda req: f"HTTP/1.1 {status} Found\r\n{head}Content-Length: 0\r\n\r\n".encode())

    def test_redirects_are_not_followed(self):
        for status in (301, 302, 303, 307, 308):
            for loc in (self.evil.url + "/v0/info", "file:///etc/passwd", "http://127.0.0.1:1/", "//evil/"):
                member = self.redirecting(status, Location=loc)
                self.addCleanup(member.close)
                with self.subTest(status=status, location=loc):
                    with self.assertRaises(Unreachable):
                        RemoteWitness(member.url, timeout=1)
                    with self.assertRaises(Unreachable):
                        DeskClient(member.url, 1).call("quote", {})
        self.assertEqual(self.evil.connections, 0)

    def test_a_redirected_post_is_not_followed_either(self):
        def reply(req):
            if req.startswith(b"GET"):
                body = json.dumps({"ok": {"pk": "ab" * 32, "constellation": "c" * 64, "version": 0}}).encode()
                return b"HTTP/1.1 200 OK\r\nContent-Length: %d\r\n\r\n" % len(body) + body
            return (f"HTTP/1.1 307 Temporary Redirect\r\nLocation: {self.evil.url}/v0/spend\r\n"
                    "Content-Length: 0\r\n\r\n").encode()
        member = Listener(reply)
        self.addCleanup(member.close)
        w = RemoteWitness(member.url, timeout=1)
        with self.assertRaises(Unreachable):
            w.status("aa" * 32)
        self.assertEqual(self.evil.connections, 0)

    def test_proxy_environment_is_ignored(self):
        member = Listener(lambda req: b"HTTP/1.1 404 Not Found\r\nContent-Length: 0\r\n\r\n")
        self.addCleanup(member.close)
        env = {k: self.proxy.url for k in ("HTTP_PROXY", "http_proxy", "HTTPS_PROXY", "https_proxy", "ALL_PROXY",
                                           "all_proxy")}
        env["NO_PROXY"] = env["no_proxy"] = ""
        with mock.patch.dict(os.environ, env):
            for make in (lambda: RemoteWitness(member.url, timeout=1), lambda: DeskClient(member.url, 1).info(),
                         lambda: RemoteStandby(member.url, timeout=1)):
                with self.assertRaises(Unreachable):
                    make()
        self.assertEqual(self.proxy.connections, 0, "a request went to the environment's proxy")
        self.assertGreaterEqual(member.connections, 3)
        for req in member.requests:
            self.assertTrue(req.startswith((b"GET /v0/", b"POST /v0/")), req[:40])


class Net3DirectoryCa(unittest.TestCase):
    """The directory's ``"ca"`` entry (a path or PEM text)."""

    def setUp(self):
        d = tempfile.TemporaryDirectory()
        self.addCleanup(d.cleanup)
        self.dir = d.name
        self.pki = Pki(self.dir, "good")
        self.directory = {"c" * 64: ["http://127.0.0.1:1"]}

    def load(self, ca, base=None):
        return RemoteNetwork.from_directory(dict(self.directory, ca=ca), base=base or self.dir)

    def test_a_missing_path_a_directory_and_devices_are_refused(self):
        os.mkdir(os.path.join(self.dir, "adir"))
        for ca in ("nope.pem", "adir", "/dev/null", "/dev/zero", "/proc/self/mem", "../../../../../../nonexistent"):
            with self.subTest(ca=ca):
                with self.assertRaises(ValueError):
                    self.load(ca)

    def test_garbage_and_key_only_bundles_are_refused_at_load_not_later(self):
        # Before the fix these were accepted and every member then looked down ("unreachable").
        from cryptography.hazmat.primitives import serialization
        from cryptography.hazmat.primitives.asymmetric import ec
        key = ec.generate_private_key(ec.SECP256R1()).private_bytes(
            serialization.Encoding.PEM, serialization.PrivateFormat.PKCS8, serialization.NoEncryption()).decode()
        cases = {"garbage.pem": "this is not a certificate\n", "key.pem": key, "empty.pem": "",
                 "truncated.pem": self.pki.ca_pem[:80], "bad-b64.pem": "-----BEGIN CERTIFICATE-----\n!!!!\n-----END CERTIFICATE-----\n"}
        for name, text in cases.items():
            path = os.path.join(self.dir, name)
            with open(path, "w") as f:
                f.write(text)
            with self.subTest(file=name):
                with self.assertRaises(ValueError):
                    self.load(name)
            if "-----BEGIN" in text:
                with self.subTest(text=name):
                    with self.assertRaises(ValueError):
                        self.load(text)

    def test_a_bundle_with_a_private_key_in_it_uses_only_the_certificates(self):
        from cryptography.hazmat.primitives import serialization
        from cryptography.hazmat.primitives.asymmetric import ec
        key = ec.generate_private_key(ec.SECP256R1()).private_bytes(
            serialization.Encoding.PEM, serialization.PrivateFormat.PKCS8, serialization.NoEncryption()).decode()
        path = os.path.join(self.dir, "mixed.pem")
        with open(path, "w") as f:
            f.write(key + self.pki.ca_pem)
        self.assertEqual(self.load("mixed.pem").cafile, os.path.join(self.dir, "mixed.pem"))

    def test_pem_text_wins_over_a_file_named_like_it(self):
        weird = os.path.join(self.dir, "-----BEGIN CERTIFICATE-----")
        with open(weird, "w") as f:
            f.write(self.pki.ca_pem)
        # The string is PEM text (it contains the marker), so it is parsed as text, not opened as a path:
        # it is not a certificate, the load fails, and the file is never read.
        with self.assertRaises(ValueError):
            self.load("-----BEGIN CERTIFICATE-----")
        self.assertEqual(self.load(self.pki.ca_pem).cafile, self.pki.ca_pem)

    def test_relative_paths_resolve_against_the_directory_file_not_the_working_directory(self):
        sub = os.path.join(self.dir, "etc")
        os.mkdir(sub)
        with open(os.path.join(sub, "ca.pem"), "w") as f:
            f.write(self.pki.ca_pem)
        other = tempfile.TemporaryDirectory()
        self.addCleanup(other.cleanup)
        with open(os.path.join(other.name, "ca.pem"), "w") as f:
            f.write(Pki(other.name, "evil").ca_pem)
        cwd = os.getcwd()
        self.addCleanup(os.chdir, cwd)
        os.chdir(other.name)
        net = self.load("ca.pem", base=sub)
        self.assertEqual(net.cafile, os.path.join(sub, "ca.pem"))
        # through the CLI's loader too: the base is the directory file's own directory
        from sigil import cli
        path = os.path.join(sub, "dir.json")
        with open(path, "w") as f:
            json.dump(dict(self.directory, ca="ca.pem"), f)
        self.assertEqual(cli._network(path).cafile, os.path.join(sub, "ca.pem"))

    def test_symlink_and_dotdot_are_followed_as_the_operator_wrote_them(self):
        target = os.path.join(self.dir, "real.pem")
        with open(target, "w") as f:
            f.write(self.pki.ca_pem)
        os.symlink(target, os.path.join(self.dir, "link.pem"))
        os.mkdir(os.path.join(self.dir, "a"))
        self.assertTrue(self.load("link.pem").cafile.endswith("link.pem"))
        self.assertTrue(self.load("a/../real.pem").cafile.endswith("real.pem"))
        self.assertTrue(self.load(target, base="/nonexistent").cafile.endswith("real.pem"))  # absolute ignores base

    def test_an_enormous_file_does_not_hang_or_exhaust_memory(self):
        import resource
        import time
        big = os.path.join(self.dir, "big.pem")
        with open(big, "wb") as f:
            f.truncate(512 << 20)   # a sparse 512 MiB of NULs
        before = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
        t = time.monotonic()
        with self.assertRaises(ValueError):
            self.load("big.pem")
        self.assertLess(time.monotonic() - t, 30)
        self.assertLess(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss - before, 400 << 10)  # KiB


class Net4DirectoryAdmin(unittest.TestCase):
    """NET-2: the directory's ``"admin"`` map decides where the operator bearer token is sent."""

    C = "c" * 64

    def load(self, admin, urls=("https://127.0.0.1:7000",)):
        return RemoteNetwork.from_directory({self.C: list(urls), "admin": admin})

    def test_an_https_member_cannot_be_given_a_plain_http_admin_url(self):
        with self.assertRaises(ValueError):
            self.load({"https://127.0.0.1:7000": "http://127.0.0.1:7001"})
        net = self.load({"https://127.0.0.1:7000": "https://127.0.0.1:7001"})
        self.assertEqual(net.admin_urls, {"https://127.0.0.1:7000": "https://127.0.0.1:7001"})
        # a plain-http member may have a plain admin URL (loopback testnets)
        self.load({"http://127.0.0.1:7000": "http://127.0.0.1:7001"}, urls=("http://127.0.0.1:7000",))

    def test_credentials_and_odd_spellings_in_either_url_are_refused(self):
        for k, v in (("https://127.0.0.1:7000", "https://user:pw@127.0.0.1:7001"),
                     ("https://127.0.0.1:7000", "https://127.0.0.1:7001\\@evil.example"),
                     ("https://u@127.0.0.1:7000", "https://127.0.0.1:7001"),
                     ("https://127.0.0.1:7000", "https://127.0.0.1:0")):
            with self.subTest(k=k, v=v):
                with self.assertRaises(ValueError):
                    self.load({k: v}, urls=(k,))

    def test_an_entry_that_matches_no_listed_member_is_refused_not_ignored(self):
        # Before the fix: silently never applied, so the operator token went to the public URL.
        for k in ("https://127.0.0.1:7999", "HTTPS://127.0.0.1:7000", "https://127.0.0.1:7000/x"):
            with self.subTest(k=k), self.assertRaises(ValueError):
                self.load({k: "https://127.0.0.1:7001"})

    def test_duplicates_differing_by_a_trailing_slash_are_refused(self):
        with self.assertRaises(ValueError):
            self.load({"https://127.0.0.1:7000": "https://127.0.0.1:7001",
                       "https://127.0.0.1:7000/": "https://127.0.0.1:7002"})

    def test_the_token_goes_only_to_the_admin_url(self):
        member = Listener()
        admin = Listener()
        self.addCleanup(member.close)
        self.addCleanup(admin.close)
        w = RemoteWitness.__new__(RemoteWitness)
        w.url, w.timeout, w.cafile = member.url, 1, None
        w.admin_token, w.admin_url = "s3cret", admin.url
        for method in ("freeze", "adopt", "settled"):
            with self.assertRaises(Unreachable):
                w._call(method, {})
        with self.assertRaises(Unreachable):
            w._call("status", {"sigil": "aa" * 32})
        self.assertTrue(all(b"s3cret" not in r for r in member.requests), "the token reached the public URL")
        self.assertTrue(all(b"Bearer s3cret" in r for r in admin.requests) and len(admin.requests) == 3)


class Net5MixedSchemeDirectory(unittest.TestCase):
    """Property (CHECKED, HOLDS): one hostile member cannot downgrade, redirect or slow the others. Each member
    has its own client, scheme, deadline and (for https) verification; nothing a member says changes where
    another is reached."""

    def test_a_hostile_http_member_does_not_affect_a_verified_https_member(self):
        with tempfile.TemporaryDirectory() as d:
            pki = Pki(d, "good")
            cert, key = pki.issue()
            sim = Network()
            cid = sim.create_constellation("mixed", n=2)
            ws = sim.all_witnesses(cid)
            good = WitnessServer(ws[0], tls_cert=cert, tls_key=key).start()
            self.addCleanup(good.stop)
            evil = Listener(lambda req: b"HTTP/1.1 302 Found\r\nLocation: " + good.url.replace("https", "http").encode()
                            + b"\r\nContent-Length: 0\r\n\r\n")
            self.addCleanup(evil.close)
            net = RemoteNetwork({cid: [good.url, evil.url]}, timeout=1, cafile=pki.ca_file)
            members = net.witnesses(cid)
            self.assertEqual([w.pk for w in members], [ws[0].pk])
            self.assertTrue(all(w.url.startswith("https://") for w in members))
            # the https member was only ever reached with verification: a plain-http probe of it fails
            with self.assertRaises(Unreachable):
                RemoteWitness(good.url.replace("https", "http"), timeout=1)

    def test_a_plain_member_cannot_make_the_client_trust_the_https_ones_ca_for_http(self):
        # ``cafile`` is only ever used for https URLs; an http URL is never upgraded or probed over TLS.
        member = Listener()
        self.addCleanup(member.close)
        with self.assertRaises(Unreachable):
            RemoteWitness(member.url, timeout=1, cafile="-----BEGIN CERTIFICATE-----\nAAAA\n-----END CERTIFICATE-----\n")
        self.assertTrue(member.requests and member.requests[0].startswith(b"GET /v0/info"))


if __name__ == "__main__":
    unittest.main()
