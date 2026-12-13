"""Offline verification of public testnet payment files."""

import io
import json
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path

from sigil import Network, Wallet, model
from testnet import verify_payment


class VerifyPaymentTests(unittest.TestCase):
    def setUp(self):
        net = Network()
        self.x = net.create_constellation("sender")
        self.y = net.create_constellation("recipient")
        alice, bob = Wallet("alice", net, self.x), Wallet("bob", net, self.y)
        self.asset = alice.issue("test", 10)
        tid = alice.pay(bob, self.asset, 3)
        self.refs = [model.ref(tid, i) for i in (0, 1)]
        self.payment = {"dossier": json.loads(bob.dossier.ancestry([tid]).to_json()), "refs": self.refs}
        self.chains = {c: net.registry.chain(c) for c in (self.x, self.y)}

    def cli(self, registry, payment):
        with tempfile.TemporaryDirectory() as tmp:
            registry_path = Path(tmp, "registry.json")
            payment_path = Path(tmp, "payment.json")
            registry_path.write_text(json.dumps(registry))
            payment_path.write_text(payment)
            out, err = io.StringIO(), io.StringIO()
            with redirect_stdout(out), redirect_stderr(err):
                code = verify_payment.main(["--registry", str(registry_path), str(payment_path)])
            return code, out.getvalue(), err.getvalue()

    def test_cross_constellation_complete_payment(self):
        code, out, err = self.cli(self.chains, json.dumps(self.payment))
        self.assertEqual((code, err), (0, ""))
        self.assertEqual(json.loads(out), {"verified": [
            {"ref": self.refs[0], "asset": self.asset, "amount": 3, "home": self.y},
            {"ref": self.refs[1], "asset": self.asset, "amount": 7, "home": self.x},
        ]})

    def test_dossier_cannot_add_a_trusted_input_or_output_home(self):
        for cid in (self.x, self.y):
            with self.subTest(registry_includes=cid):
                code, out, err = self.cli({cid: self.chains[cid]}, json.dumps(self.payment))
                self.assertEqual((code, out), (1, ""))
                self.assertIn("payment verification failed", err)

    def test_bad_refs_produce_no_partial_receipt(self):
        first = self.refs[0]
        for refs in ([], [first, first], [first, {**first, "i": True}], [first, {**first, "i": -1}],
                     [first, {**first, "i": 99}]):
            with self.subTest(refs=refs):
                code, out, err = self.cli(self.chains, json.dumps({**self.payment, "refs": refs}))
                self.assertEqual((code, out), (1, ""))
                self.assertIn("payment verification failed", err)

    def test_incomplete_history_and_ambiguous_file_fail(self):
        del self.payment["dossier"]["transitions"][self.asset]
        code, out, err = self.cli(self.chains, json.dumps(self.payment))
        self.assertEqual((code, out), (1, ""))
        self.assertIn("missing transition", err)
        code, out, err = self.cli(self.chains, '{"refs": [], "refs": []}')
        self.assertEqual((code, out), (1, ""))
        self.assertIn("duplicate JSON key", err)
