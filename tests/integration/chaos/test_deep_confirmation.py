"""Chaos run 43 (seed 3, ``payment-undelivered``: ``deep confirmation failed``), proven and pinned.

Run 43's stores showed a home that a dead-man succession had taken over, a dead swap whose abort was never
mirrored to the standby members, and the payment's coins held as *contested* by the new members. Its
wallets were gone, so the cause was an inference. These tests build the same state deterministically
(``tests/test_represent_releases.World``: alice's swap dies, she aborts it while her standby members are
unreachable and spends the coin to bob, the home dies, the committee takes over) and drive the harness's own
delivery step (``ChaosRun._deliver``) over it:

* the payee's refusal is correct: the new members' record of the coin is CONTESTED between the dead swap's
  binding (generation 0) and the payment (generation 1), and a payee that skipped deep confirmation would
  accept a payment it cannot show is the live one (SPEC §5.4, §9);
* it heals only by the death proof, which only the wallet that aborted the swap holds: the payer who merely
  received the coin cannot show it;
* the harness's delivery asks the current payer and then every other wallet that holds proofs, so with the
  aborter among the wallets the payment is delivered, and without it the payment stays undelivered
  (reported as ``payment-undelivered``, not as the residual of ``test_undelivered_class``).

What stays inferred: that run 43 itself was this state (three of four members held the coins contested, one
bound to the payment's seal: a mixed state this construction does not produce; the construction gives four
contested members). The mechanism, the refusal and the healing are proven.
"""

import unittest
from collections import Counter
from types import SimpleNamespace

from sigil import InvalidDossier, Wallet, model
from sigil.witness import CONTESTED
from tests.integration.chaos.run import ChaosRun, classify_undelivered
from tests.test_represent_releases import World


def harness(wallets):
    return SimpleNamespace(kept={}, ops=Counter(), wallets=wallets, undelivered=[], why_undelivered={},
                           anomaly=lambda *a, **k: None)


class Run43(unittest.TestCase):
    def setUp(self):
        self.w = w = World()
        tid = w.pay_and_take_over()
        w.bob.receive(w.alice.dossier.ancestry([tid]), [model.ref(tid, 0)], deep=False)  # bob did not confirm deeply
        self.carol = Wallet("carol", w.net, w.X)
        refs, outs = w.bob.payment_outputs(w.usd, 100, self.carol.address())
        self.tid2 = w.bob.transact(refs, outs)
        self.refs = [model.ref(self.tid2, 0)]

    def deliver(self, run):
        return ChaosRun._deliver(run, self.w.bob, self.carol, self.tid2, self.refs)

    def test_the_new_members_hold_the_coin_contested(self):
        w = self.w
        self.assertTrue(all(m.records[w.sigil].tid == CONTESTED for m in w.net.witnesses(w.X)))

    def test_the_refusal_is_correct_and_the_only_barrier(self):
        dossier = self.w.bob.dossier.ancestry([self.tid2])
        with self.assertRaisesRegex(InvalidDossier, "deep confirmation failed"):
            self.carol.receive(dossier, self.refs)
        # Mutation: a payee that does not deep-confirm accepts a payment whose coin the home holds contested.
        self.carol.receive(dossier, self.refs, deep=False)
        self.assertEqual(self.carol.balance(self.w.usd), 100)

    def test_the_harness_cannot_deliver_without_the_aborter_and_says_why(self):
        run = harness({"bob": self.w.bob, "carol": self.carol})
        self.assertFalse(self.deliver(run))
        err = run.why_undelivered[self.tid2]
        self.assertIn("deep confirmation failed", err)
        self.assertEqual(run.ops["releases-represented-by-earlier-payer"], 0)
        self.assertEqual(classify_undelivered(err, []), "payment-undelivered")   # not the quorum residual

    def test_the_harness_delivers_when_the_aborter_is_among_the_wallets(self):
        run = harness({"alice": self.w.alice, "bob": self.w.bob, "carol": self.carol})
        self.assertTrue(self.deliver(run))
        self.assertEqual(run.ops["releases-represented-by-earlier-payer"], 1)
        self.assertEqual(self.carol.balance(self.w.usd), 100)

    def test_the_payer_who_did_not_abort_cannot_show_the_proof(self):
        dossier = self.w.bob.dossier.ancestry([self.tid2])
        self.assertEqual(self.w.bob.represent_releases([self.tid2], dossier), 0)
        self.assertEqual(self.w.alice.represent_releases([self.tid2], dossier), 1)


if __name__ == "__main__":
    unittest.main()
