"""``GET /v0/bonds`` and the bonds document on the wire (BW1-BW4, docs/design/BONDS.md 3)."""

import json
import os
import subprocess
import sys
import tempfile
import unittest
import urllib.request

from sigil import bonds as B
from sigil.crypto import verify
from sigil.server import RemoteNetwork, RemoteWitness, Unreachable, WitnessServer
from tests.bond_world import BondWorld

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
RUST_BIN = os.environ.get("SIGIL_WITNESS_BIN", os.path.join(ROOT, "rust", "target", "release", "sigil-witness"))


def get(url: str) -> bytes:
    with urllib.request.urlopen(f"{url}/v0/bonds", timeout=5) as r:
        return r.read()


class BondsEndpointTests(unittest.TestCase):
    def setUp(self):
        self.w = BondWorld()
        self.addCleanup(self.w.close)

    def test_bonds_endpoint_serves_the_file_and_rereads_it(self):
        w = self.w
        w.serve()
        server = next(s for s in w.servers if s.witness is w.byz)
        first = get(server.url)
        self.assertEqual(json.loads(first)["ok"]["manifest"]["seq"], 1)
        # The served bytes are the file's, inside {"ok": ...}.
        with open(w.bonds_file, "rb") as f:
            self.assertEqual(first, b'{"ok":' + f.read().strip() + b"}")
        with open(w.bonds_file, "w") as f:
            json.dump(w.manifest(seq=2), f)
        self.assertEqual(json.loads(get(server.url))["ok"]["manifest"]["seq"], 2)  # no restart
        # The client reads it back and the manifest verifies.
        rw = RemoteWitness(server.url)
        doc = rw.bonds()
        self.assertEqual(B.verify_manifest(doc, w.byz.pk, w.net.registry)["seq"], 2)
        # A witness that serves no file answers null, and the client says so.
        other = next(s for s in w.servers if s.witness is not w.byz)
        self.assertEqual(json.loads(get(other.url)), {"ok": None})
        self.assertIsNone(RemoteWitness(other.url).bonds())

    def test_manifest_signature_and_seq_rollback(self):
        w = self.w
        w.serve()
        net = RemoteNetwork(w.directory_dict["constellations"])
        server = next(s for s in w.servers if s.witness is w.byz)
        rw = RemoteWitness(server.url)
        B.verify_manifest(rw.bonds(), w.byz.pk, net.registry)
        # The operator (or an attacker with write access) puts an older document back: a client
        # that has seen seq 1 refuses seq 0.
        with open(w.bonds_file, "w") as f:
            json.dump(w.manifest(seq=0), f)
        with self.assertRaises(B.BondError):
            B.verify_manifest(rw.bonds(), w.byz.pk, net.registry, min_seq=1)
        # A document signed by another key is refused.
        with open(w.bonds_file, "w") as f:
            json.dump(w.manifest(key=w.net.witnesses(w.X)[0].kp, witness=w.byz.pk), f)
        with self.assertRaises(B.BondError):
            B.verify_manifest(rw.bonds(), w.byz.pk, net.registry)

    def test_missing_file_serves_null(self):
        w = self.w
        server = WitnessServer(w.byz, bonds_file=os.path.join(w.dir, "nope.json")).start()
        self.addCleanup(server.stop)
        self.assertEqual(get(server.url), b'{"ok":null}')
        for junk in (b"", b"not json", b"[1]", b"7"):
            with open(os.path.join(w.dir, "junk.json"), "wb") as f:
                f.write(junk)
            server.bonds_file = os.path.join(w.dir, "junk.json")
            self.assertEqual(get(server.url), b'{"ok":null}', junk)
        plain = WitnessServer(w.byz).start()
        self.addCleanup(plain.stop)
        self.assertEqual(get(plain.url), b'{"ok":null}')

    def test_a_malformed_document_from_a_witness_is_unreachable_not_trusted(self):
        w = self.w
        path = os.path.join(w.dir, "x.json")
        with open(path, "w") as f:
            json.dump({"manifest": 1}, f)
        server = WitnessServer(w.byz, bonds_file=path).start()
        self.addCleanup(server.stop)
        with self.assertRaises(Unreachable):
            RemoteWitness(server.url).bonds()

    def test_bonds_sign_writes_a_document_the_daemon_serves(self):
        w = self.w
        from sigil.witnessd import generate_key
        key = os.path.join(w.dir, "byz.json")
        kp = generate_key(key)
        # A bond on the generated key's witness.
        lock = w.lock(witness_pk=kp.pk)
        ref = w.post_bond(500, lock)
        d = w.operator.dossier.ancestry([ref["tx"]])
        dossier_file = os.path.join(w.dir, "d.json")
        with open(dossier_file, "w") as f:
            f.write(d.to_json())
        out = os.path.join(w.dir, "bonds.json")
        cmd = [sys.executable, "-m", "sigil.witnessd", "bonds-sign", "--key", key, "--constellation", w.X,
               "--bond", f"{ref['tx']}:{ref['i']}", "--dossier", dossier_file, "--out", out]
        r = subprocess.run(cmd, capture_output=True, text=True, cwd=ROOT, check=True)
        self.assertEqual(json.loads(r.stdout)["seq"], 1)
        subprocess.run(cmd, capture_output=True, text=True, cwd=ROOT, check=True)
        with open(out) as f:
            doc = json.load(f)
        self.assertEqual(doc["manifest"]["seq"], 2)  # raised from the file's
        self.assertEqual(doc["manifest"]["bonds"][0]["amount"], 500)
        self.assertEqual(doc["manifest"]["bonds"][0]["unbond_time"], w.T)
        self.assertTrue(verify(kp.pk, "bonds", doc["manifest"], doc["sig"]))
        # A bond on another witness's key is refused.
        bad = subprocess.run([*cmd[:-4], "--bond", f"{w.ref['tx']}:0", "--dossier", dossier_file, "--out", out + "2"],
                             capture_output=True, text=True, cwd=ROOT)
        self.assertNotEqual(bad.returncode, 0)


@unittest.skipUnless(os.path.exists(RUST_BIN), "Rust witness not built (cargo build --release --locked --manifest-path rust/Cargo.toml)")
class RustBondsTests(unittest.TestCase):
    def test_python_and_rust_serve_identical_bytes(self):
        sys.path.insert(0, os.path.join(ROOT, "bench"))
        import common
        w = BondWorld()
        self.addCleanup(w.close)
        with tempfile.TemporaryDirectory() as d:
            doc = os.path.join(d, "bonds.json")
            with open(doc, "w") as f:
                json.dump(w.manifest(), f, indent=1)  # whitespace the daemons must pass through
            c = common.Cluster(os.path.join(d, "net"))
            c.create("orion", ["rust", "python"], extra_args={"rust": ["--bonds", doc], "python": ["--bonds", doc]})
            c.create("vega", ["rust", "python"])
            self.addCleanup(c.stop_all)
            c.start_all()
            rust, py = get(c.url(0)), get(c.url(1))
            self.assertEqual(rust, py)
            self.assertEqual(json.loads(rust)["ok"]["manifest"]["witness"], w.byz.pk)
            # No file: both say null.
            self.assertEqual(get(c.url(2)), b'{"ok":null}')
            self.assertEqual(get(c.url(3)), b'{"ok":null}')
            # Rewritten file: the Rust daemon re-reads it too.
            with open(doc, "w") as f:
                json.dump(w.manifest(seq=9), f)
            self.assertEqual(get(c.url(0)), get(c.url(1)))
            self.assertEqual(json.loads(get(c.url(0)))["ok"]["manifest"]["seq"], 9)
            # A document over the cap, or not JSON, is null in both.
            with open(doc, "w") as f:
                f.write("{" + " " * (4 << 20))
            self.assertEqual(get(c.url(0)), b'{"ok":null}')
            self.assertEqual(get(c.url(1)), b'{"ok":null}')


if __name__ == "__main__":
    unittest.main()
