"""The operator files both daemons read have one form each (docs/WIRE.md "Files").

``config_file_cases.json`` is the table: the Rust witness is tested with the same one
(``rust/sigil-witness/tests/config_files.rs``), so a case added here holds both to it. Each case is
read through the loader the daemon itself calls at start.
"""

import json
import os
import tempfile
import unittest

from cryptography.hazmat.primitives import serialization

from sigil import deskd, witnessd
from sigil.server import WitnessServer, tls_server_context
from tests.tls_pki import Pki

TABLE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "config_file_cases.json")


def cases() -> list:
    with open(TABLE, encoding="utf-8") as f:
        return json.load(f)


def content(case: dict) -> bytes:
    return bytes.fromhex(case["hex"]) if "hex" in case else case["text"].encode("utf-8", "surrogatepass")


def read(kind: str, path: str):
    if kind == "bonds":
        server = WitnessServer.__new__(WitnessServer)
        server.bonds_file = path
        if server.bonds_reply() == b'{"ok":null}':
            raise ValueError("not served")
        return
    {"token": witnessd.load_admin_token, "key": witnessd.load_key, "public_key": witnessd.read_pk,
     "stamp": lambda p: witnessd.load_mint(p, create=False), "registry": witnessd.load_registry,
     "desk": witnessd.load_desk_config}[kind](path)


class ConfigFileTests(unittest.TestCase):
    def test_every_case(self):
        wrong = []
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, "file")
            for case in cases():
                with open(path, "wb") as f:
                    f.write(content(case))
                try:
                    read(case["kind"], path)
                    took = True
                except (Exception, SystemExit) as e:  # noqa: BLE001 - any refusal counts, the old loaders' too
                    took = False
                    if not case["ok"] and case["kind"] not in ("bonds", "registry"):
                        self.assertIn(path, str(e), case)  # a refusal names the file
                if took != case["ok"]:
                    wrong.append(f"{case['kind']}: {case['name']}: {'taken' if took else 'refused'}")
        self.assertFalse(wrong, "\n".join(wrong))

    def test_no_refusal_quotes_the_secret(self):
        secret = "5ec7e7" * 8
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, "file")
            for text in (secret + " x", '{"seed": "%s", "%s": 1}' % (secret, secret), '{"seed": "%s"' % secret):
                for kind in ("token", "key", "stamp"):
                    with open(path, "w") as f:
                        f.write(text)
                    with self.assertRaises((ValueError, SystemExit)) as caught:
                        read(kind, path)
                    self.assertNotIn("5ec7e7", str(caught.exception))

    def test_the_desk_reads_its_token_by_the_same_rule(self):
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, "token")
            for case in cases():
                if case["kind"] != "token":
                    continue
                with open(path, "wb") as f:
                    f.write(content(case))
                try:
                    took = bool(deskd._read_token(path))
                except (Exception, SystemExit):  # noqa: BLE001
                    took = False
                self.assertEqual(took, case["ok"], case["name"])

    def test_tls_files(self):
        """An encrypted key is refused at once (never a passphrase prompt); a chain needs CERTIFICATE blocks."""
        with tempfile.TemporaryDirectory() as d:
            cert, key = Pki(d).issue()
            tls_server_context(cert, key)
            with open(key, "rb") as f:
                private = serialization.load_pem_private_key(f.read(), None)
            locked = os.path.join(d, "locked.key")
            with open(locked, "wb") as f:
                f.write(private.private_bytes(serialization.Encoding.PEM, serialization.PrivateFormat.PKCS8,
                                              serialization.BestAvailableEncryption(b"x")))
            with self.assertRaisesRegex(ValueError, "encrypted"):
                tls_server_context(cert, locked)
            trusted = os.path.join(d, "trusted.crt")
            with open(cert) as f, open(trusted, "w") as out:
                out.write(f.read().replace("CERTIFICATE-----", "TRUSTED CERTIFICATE-----"))
            with self.assertRaisesRegex(ValueError, "no PEM certificate"):
                tls_server_context(trusted, key)

    def test_what_keygen_writes_is_taken(self):
        with tempfile.TemporaryDirectory() as d:
            key = os.path.join(d, "w.json")
            kp = witnessd.generate_key(key)
            self.assertEqual(witnessd.load_key(key).pk, kp.pk)
            self.assertEqual(witnessd.read_pk(os.path.join(d, "w.pub")), kp.pk)
            self.assertEqual(witnessd.read_pk(key), kp.pk)


if __name__ == "__main__":
    unittest.main()
