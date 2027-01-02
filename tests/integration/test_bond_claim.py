"""End to end: an equivocating witness's bond is collected by a third party (docs/design/BONDS.md 9).

Constellation X has one equivocating witness; constellation Y homes its bond. Both are served over
real HTTP (the Python ``WitnessServer`` in front of the same witnesses), as are the auditors; every
actor is a CLI wallet (``sigil.cli.main``) except Mallory, who double-spends by hand.
"""

import json
import os
import unittest

from sigil import SealFailed
from sigil.auditor import RemoteAuditor
from sigil.server import RemoteNetwork
from sigil.witness import Rejected
from tests.bond_world import BondWorld, fake_votes


class BondClaimTests(unittest.TestCase):
    def setUp(self):
        self.w = BondWorld()
        self.addCleanup(self.w.close)
        self.w.serve()
        self.remote = RemoteNetwork(self.w.directory_dict["constellations"])
        for who in ("bob", "carol", "dave"):
            self.w.cli_init(who)
        self.urls = self.w.start_auditors(network=self.remote, require_real_conflict=True)

    def state(self, who):
        with open(os.path.join(self.w.wallet_dir(who), "state.json")) as f:
            return json.load(f)

    def bond_report(self, who="dave"):
        rep = self.w.cli(who, "bonds", self.w.X)
        return next(x for x in rep["witnesses"] if x["witness"] == self.w.byz.pk)["bonds"][0]

    def test_equivocating_witness_bond_is_collected_by_a_third_party(self):
        w = self.w
        # 2. A holder's `cli bonds X` verifies the bond.
        rep = w.cli("dave", "bonds", w.X, "--export-dir", os.path.join(w.dir, "bond"))
        bond = next(x for x in rep["witnesses"] if x["witness"] == w.byz.pk)["bonds"][0]
        self.assertTrue(bond["ok"], bond)
        self.assertEqual((bond["value"], bond["unspent"], bond["asset"]), (1000, True, w.stake))
        bond_file = os.path.join(w.dir, "bond", os.listdir(os.path.join(w.dir, "bond"))[0])

        # 3. Alice (Mallory here) double-spends one coin at X, to Bob and to Carol; the byzantine
        # witness votes both. Bob, who holds the paid coin, looks for conflicting votes and
        # gossips what he finds; Carol, who got nothing, learns it by gossip.
        w.double_spend(bob_addr=w.address_of("bob"), carol_addr=w.address_of("carol"))
        pay = w.write("payment.json", w.payment)
        w.cli("bob", "receive", pay)
        found = w.cli("bob", "gossip", "--scan", "10")
        self.assertEqual(found["new_proofs"], [w.byz.pk])
        self.assertEqual(w.cli("carol", "gossip")["new_proofs"], [w.byz.pk])

        # 4. Two of the three auditors (HTTP, claimer_bps = 1000) sign for Dave, who has no stake.
        receipt_file = os.path.join(w.dir, "receipt.json")
        receipt = w.cli("dave", "claim-bond", "--bond", bond_file, "--gossip", "--out", receipt_file,
                        "--auditor", self.urls[0], "--auditor", self.urls[1])

        # 5. The claim is sealed at Y: Dave holds 10%, the beneficiary's output holds 90%.
        self.assertEqual(w.cli("dave", "balance", w.stake), {w.stake: 100})
        self.assertEqual((receipt["claimer"]["amount"], receipt["beneficiary"]["amount"]), (100, 900))
        self.assertEqual(receipt["accused"], w.byz.pk)
        with open(receipt["beneficiary"]["payment"]) as f:
            pay = json.load(f)
        from sigil.validate import Dossier
        out = Dossier.from_json(json.dumps(pay["dossier"])).output(pay["refs"][0])
        self.assertEqual((out["amount"], out["asset"], out["home"]), (900, w.stake, w.Y))
        spent = self.bond_report()
        self.assertIs(spent["unspent"], False)
        self.assertEqual(spent["value"], 0)
        err = w.cli("dave", "claim-bond", "--bond", bond_file, "--gossip", "--out", os.path.join(w.dir, "r2.json"),
                    "--auditor", self.urls[0], "--auditor", self.urls[1], ok=False)
        self.assertIn("bond already spent", err["message"])
        with self.assertRaises(SealFailed):  # the operator's unbond path: the sigil is consumed
            w.unbond()
        for who in ("bob", "carol", "dave"):
            self.assertEqual(self.state(who)["convicted"], [w.byz.pk], who)

    def test_an_operator_made_proof_on_an_invented_constellation_is_refused_by_every_auditor(self):
        w = self.w
        votes = fake_votes(w.byz, "ff" * 32)
        proof = {"a": votes[0], "b": votes[1]}
        hunter = w.holder("hunter")
        req = w.claim_request(hunter, proof)[0]
        for url in self.urls:
            with self.assertRaises(Rejected) as ctx:
                RemoteAuditor(url).sign(req)
            self.assertIn("known charter", str(ctx.exception))
        # The CLI gets no signatures and spends nothing.
        w.cli("dave", "bonds", w.X, "--export-dir", os.path.join(w.dir, "bond"))
        bond_file = os.path.join(w.dir, "bond", os.listdir(os.path.join(w.dir, "bond"))[0])
        err = w.cli("dave", "claim-bond", "--bond", bond_file, "--proof", w.write("fake.json", proof),
                    "--out", os.path.join(w.dir, "r.json"), "--auditor", self.urls[0], "--auditor", self.urls[1], ok=False)
        self.assertIn("only 0 of the 2", err["message"])
        self.assertTrue(self.bond_report()["ok"])

    def test_one_auditor_online_spends_nothing(self):
        w = self.w
        w.cli("dave", "bonds", w.X, "--export-dir", os.path.join(w.dir, "bond"))
        bond_file = os.path.join(w.dir, "bond", os.listdir(os.path.join(w.dir, "bond"))[0])
        w.double_spend(bob_addr=w.address_of("bob"))
        w.cli("bob", "receive", w.write("payment.json", w.payment))
        w.cli("bob", "gossip", "--scan", "10")
        err = w.cli("dave", "claim-bond", "--bond", bond_file, "--gossip", "--out", os.path.join(w.dir, "r.json"),
                    "--auditor", self.urls[0], "--auditor", "http://127.0.0.1:1", ok=False)
        self.assertIn("only 1 of the 2", err["message"])
        self.assertTrue(self.bond_report()["ok"])
        self.assertEqual(self.state("dave")["pending"], {})

    def test_the_operator_unbonds_after_T_before_any_claim(self):
        w = self.w
        w.cli("dave", "bonds", w.X, "--export-dir", os.path.join(w.dir, "bond"))
        bond_file = os.path.join(w.dir, "bond", os.listdir(os.path.join(w.dir, "bond"))[0])
        w.double_spend(bob_addr=w.address_of("bob"))
        w.cli("bob", "receive", w.write("payment.json", w.payment))
        w.cli("bob", "gossip", "--scan", "10")
        w.unbond()  # the clock passes T and the operator takes the bond back
        err = w.cli("dave", "claim-bond", "--bond", bond_file, "--gossip", "--out", os.path.join(w.dir, "r.json"),
                    "--auditor", self.urls[0], "--auditor", self.urls[1], ok=False)
        self.assertIn("bond already spent", err["message"])
        self.assertIs(self.bond_report()["unspent"], False)


if __name__ == "__main__":
    unittest.main()
