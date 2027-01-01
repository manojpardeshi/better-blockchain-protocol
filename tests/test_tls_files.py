"""The TLS certificate, key and CA files the reference takes or refuses (docs/WIRE.md "Files"):
the cases of ``tests/tls_file_cases.json``, which ``rust/sigil-witness/tests/tls_files.rs`` runs too.
Both daemons at startup: ``tests/integration/test_tls_files_daemons.py``."""

import json
import os
import socket
import ssl
import tempfile
import threading
import unittest
import warnings
from unittest import mock

from cryptography.exceptions import UnsupportedAlgorithm
from cryptography.hazmat.primitives import serialization
from cryptography.utils import CryptographyDeprecationWarning

from sigil import configfiles
from sigil.server import tls_client_context, tls_server_context

with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "tls_file_cases.json"), encoding="utf-8") as f:
    ALL = json.load(f)


def write(directory: str, name: str, text: str) -> str:
    path = os.path.join(directory, name)
    with open(path, "wb") as f:
        f.write(text.encode())
    return path


class TlsFileTests(unittest.TestCase):
    def setUp(self):
        d = tempfile.TemporaryDirectory()
        self.addCleanup(d.cleanup)
        self.dir = d.name

    def trusts(self, client: ssl.SSLContext, which: str) -> bool:
        server = ALL["servers"][which]
        ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
        ctx.load_cert_chain(write(self.dir, "s.crt", server["cert"]), write(self.dir, "s.key", server["key"]))
        a, b = socket.socketpair()

        def serve():
            try:
                with ctx.wrap_socket(a, server_side=True) as s:
                    s.recv(1)
            except OSError:
                pass

        t = threading.Thread(target=serve, daemon=True)
        t.start()
        try:
            with client.wrap_socket(b, server_hostname="localhost") as c:
                c.send(b"x")
            return True
        except ssl.SSLError:
            return False
        finally:
            b.close()
            t.join(10)
            a.close()

    def test_certificate_and_key_files(self):
        cases = [c for c in ALL["cases"] if c["kind"] == "server"]
        self.assertGreaterEqual(len(cases), 50)
        for i, case in enumerate(cases):
            with self.subTest(case["name"]):
                cert = write(self.dir, f"{i}.crt", case["cert"])
                key = write(self.dir, f"{i}.key", case["key"])
                if case["ok"]:
                    tls_server_context(cert, key)
                else:
                    with self.assertRaises(ValueError) as e:
                        tls_server_context(cert, key)
                    self.assertIn(self.dir, str(e.exception))   # it names the file

    def test_ca_files(self):
        cases = [c for c in ALL["cases"] if c["kind"] == "ca"]
        self.assertGreaterEqual(len(cases), 25)
        for i, case in enumerate(cases):
            path = write(self.dir, f"{i}.ca", case["text"])
            # As a path and, where it looks like PEM, as the text itself (a directory's "ca").
            for form in [path] + ([case["text"]] if "-----BEGIN" in case["text"] else []):
                with self.subTest(case["name"], text=form != path):
                    if not case["ok"]:
                        with self.assertRaises(ValueError):
                            tls_client_context(form)
                        continue
                    ctx = tls_client_context(form)
                    self.assertEqual([w for w in sorted(ALL["servers"]) if self.trusts(ctx, w)], case["trusts"])

    def test_the_library_adds_nothing_to_a_verdict(self):
        """A daemon's stderr for a refused file is its one message, whatever ``cryptography`` warns of (a newer
        release deprecates DSA; every case is judged here with the one installed)."""
        with warnings.catch_warnings(record=True) as seen:
            warnings.simplefilter("always")
            for case in ALL["cases"]:
                calls = ([(configfiles.check_server_certificates, "cert"), (configfiles.check_server_key, "key")]
                         if case["kind"] == "server" else [(configfiles.ca_certificates, "text")])
                for check, field in calls:
                    try:
                        check(case[field].encode())
                    except ValueError:
                        pass
        self.assertEqual([str(w.message) for w in seen], [])

    def test_a_library_that_warns_or_no_longer_loads_the_key(self):
        """A future release may refuse a type outright, with its own exception: the same clear refusal."""
        def warns_then_refuses(*_args, **_kwargs):
            warnings.warn("this key type is deprecated", CryptographyDeprecationWarning, stacklevel=2)
            raise UnsupportedAlgorithm("no such key type here")

        with mock.patch.object(serialization, "load_der_private_key", warns_then_refuses), \
                warnings.catch_warnings(record=True) as seen:
            warnings.simplefilter("always")
            with self.assertRaisesRegex(ValueError, "^unsupported private key"):
                configfiles.check_server_key(ALL["servers"]["a"]["key"].encode())
        self.assertEqual(seen, [])

    def test_an_oversized_file(self):
        big = write(self.dir, "big.pem", ALL["servers"]["a"]["cert"] + "#" * (4 << 20))
        key = write(self.dir, "a.key", ALL["servers"]["a"]["key"])
        for call in (lambda: tls_client_context(big), lambda: tls_server_context(big, key)):
            with self.assertRaisesRegex(ValueError, "file too large"):
                call()


if __name__ == "__main__":
    unittest.main()
