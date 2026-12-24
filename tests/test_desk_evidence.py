"""Evidence that a stamp desk was paid and owes signatures (sigil/desk_evidence.py, PAID_STAMPS 15.3).

A desk takes payment and delivers nothing. The buyer exports what it holds: the desk's signed quote, the sealed
payment to the quote's address, the blinded values the payment commits to, and the witness's signed
advertisement. A third party checks it with its own registry, and a delivery by the desk answers it.
"""

import copy
import io
import json
import os
import tempfile
import unittest
from unittest import mock

from sigil import cli, desk_evidence, wallet_store
from sigil.stampdesk_client import DeskClient, buy_stamps
from tests.desk_support import MultiDeskWorld


class EvidenceCase(unittest.TestCase):
    def setUp(self):
        self.w = MultiDeskWorld(self, 2)
        self.bob = self.w.buyer()
        self.bob.network = self.net()
        real = DeskClient.call

        def call(client, method, body):
            if method == "purchase":                    # the desks take the payment and never deliver
                raise ValueError("no answer")
            return real(client, method, body)
        with mock.patch.object(DeskClient, "call", call):
            out = buy_stamps(self.bob, lambda: None, self.w.S, 3)
        self.assertEqual(len(out["payments"]), 1)
        self.bundles = desk_evidence.export(self.bob)
        self.registry = {cid: self.w.sim.registry.chain(cid) for cid in (self.w.H, self.w.S)}

    def net(self):
        world, clients = self.w, self.w.remote_witnesses()

        class Net:
            def __getattr__(self, name):
                return getattr(world.sim, name)

            def all_witnesses(self, cid):
                return list(clients) if cid == world.S else world.sim.all_witnesses(cid)
        return Net()

    def check(self, bundle, **kw):
        return desk_evidence.verify(self.registry, json.loads(json.dumps(bundle)), **kw)


class Honest(EvidenceCase):
    def test_a_third_party_verifies_that_the_desk_was_paid_and_owes(self):
        self.assertEqual(len(self.bundles), 2)
        for b in self.bundles:
            r = self.check(b)
            self.assertEqual((r["paid"]["amount"], r["owes"]["count"]), (3 * 5, 3))
            self.assertTrue(r["commits_to_blinded"])
            self.assertTrue(r["paid_before_quote_expiry"])
            self.assertTrue(r["vouched_by_witness"])
            self.assertFalse(r["discharged"])
            self.assertIn("did not deliver", " ".join(r["does_not_prove"]))

    def test_nothing_in_the_bundle_lets_its_holder_use_the_stamps(self):
        text = json.dumps(self.bundles)
        for o in self.bob.stamp_orders.values():
            for secret in o["serials"] + o["rs"]:
                self.assertNotIn(secret, text)

    def test_the_desk_answers_by_signing(self):
        b = self.bundles[0]
        i = next(i for i, w in enumerate(self.w.witnesses) if w.pk == b["advert"]["witness"])
        sigs = [format(self.w.witnesses[i].sell_stamp(int(x, 16)), "x") for x in b["blinded"]]
        self.assertTrue(self.check(b, signatures=sigs)["discharged"])
        self.assertFalse(self.check(b, signatures=sigs[:2])["discharged"])
        self.assertFalse(self.check(b, signatures=["1"] * 3)["discharged"])


class Forged(EvidenceCase):
    def refused(self, edit, message):
        b = copy.deepcopy(self.bundles[0])
        edit(b)
        with self.assertRaisesRegex(desk_evidence.BadEvidence, message):
            self.check(b)

    def test_altered_terms_are_refused(self):
        self.refused(lambda b: b["quote"].update(count=64), "quote")
        self.refused(lambda b: b["quote"].update(amount=1), "quote")
        self.refused(lambda b: b["quote"]["address"].update(salt="00"), "quote")

    def test_other_blinded_values_are_refused(self):
        self.refused(lambda b: b.update(blinded=self.bundles[1]["blinded"]), "commit")

    def test_a_payment_to_another_quote_is_refused(self):
        self.refused(lambda b: b["payment"].update(refs=self.bundles[1]["payment"]["refs"]), "pay")

    def test_a_payment_without_its_seals_is_refused(self):
        self.refused(lambda b: b["payment"]["dossier"].update(seals={}), "payment")

    def test_a_forged_advertisement_is_refused(self):
        self.refused(lambda b: b["advert"]["desk"].update(amount=1), "advertisement")

    def test_the_verifier_trusts_only_its_own_registry(self):
        with self.assertRaises(desk_evidence.BadEvidence):
            desk_evidence.verify({self.w.S: self.registry[self.w.S]}, self.bundles[0])


class Cli(EvidenceCase):
    def test_export_and_verify_commands(self):
        d = tempfile.mkdtemp()
        wallet_store.save(self.bob, os.path.join(d, "bob"))
        out, reg = os.path.join(d, "evidence.json"), os.path.join(d, "registry.json")
        with open(reg, "w") as f:
            json.dump(self.registry, f)
        sink = io.StringIO()
        self.assertEqual(cli.main(["--wallet", os.path.join(d, "bob"), "export-desk-evidence", "--out", out], sink), 0)
        sink = io.StringIO()
        self.assertEqual(cli.main(["--wallet", os.path.join(d, "none"), "verify-desk-evidence", "--registry", reg, out], sink), 0)
        reports = json.loads(sink.getvalue())["evidence"]
        self.assertEqual([r["owes"]["count"] for r in reports], [3, 3])


if __name__ == "__main__":
    unittest.main()
