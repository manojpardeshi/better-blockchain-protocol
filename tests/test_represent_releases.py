"""A release the standby members never saw leaves a successor with a contested record (chaos seed 3).

Alice's swap dies, she aborts it while her home's standby members are unreachable (so none
mirrors the release, SPEC §5.5) and spends the freed coin. After a dead-man takeover the new
members hold the coin's record as *contested* (the swap at generation 0, the payment at 1).
A payee that deep-confirms the payment (SPEC §9) is refused for good: only Alice holds the
death proof. She keeps it after spending and shows it again (``Wallet.represent_releases``);
the payee's deep confirmation then settles the record with the payment's seal.
"""

import os
import tempfile
import unittest
from unittest.mock import patch

from sigil import InvalidDossier, KeyPair, Network, SealFailed, Wallet, model, wallet_store
from sigil.succession import Standby
from sigil.swap import propose_swap
from sigil.wallet import request_seal
from sigil.witness import CONTESTED, Rejected
from tests.test_security import manual_spend

DEAD = 3600


def release_lost():
    """The wallet tells the standby members of an abort again before it spends the coin (SPEC §4
    rule 2, issue #85): here that is lost too, so they never see the release."""
    return patch.object(Standby, "note_release", side_effect=Rejected("lost in flight"))


class World:
    def __init__(self):
        self.net = Network()
        self.X = self.net.create_constellation("orion", 4, successor={"n": 4, "dead_man": DEAD})
        self.Y = self.net.create_constellation("lyra")
        self.alice = Wallet("alice", self.net, self.X)
        self.mallory = Wallet("mallory", self.net, self.Y)
        self.bob = Wallet("bob", self.net, self.X)
        self.usd = self.alice.issue("USD", 100)
        gold = self.mallory.issue("GOLD", 10)
        header, body, _ = propose_swap(self.alice, self.usd, 100, self.mallory, gold, 10)
        unlocks = {**self.alice.authorise(header, body, release_kill=True),
                   **self.mallory.authorise(header, body, release_kill=True)}
        me = self.mallory.address()
        betrayal = manual_spend(self.mallory, [body["inputs"][1]], [model.parcel(self.Y, gold, 10, me["lock"], me["salt"])])
        request_seal(self.net, betrayal[3][0])          # Mallory seals her input elsewhere first
        try:
            self.alice.seal(header, body, unlocks)
        except SealFailed:
            pass
        else:
            raise AssertionError("the swap must be dead")
        standby = [m.pk for m in self.net.committee(self.X)]
        self.net.down.update(standby)                   # nobody mirrors the release
        self.alice.abort(header)
        self.net.down.difference_update(standby)
        self.sigil = header["inputs"][0][0]

    def pay_and_take_over(self):
        refs, outs = self.alice.payment_outputs(self.usd, 100, self.bob.address())
        with release_lost():
            tid = self.alice.transact(refs, outs)
        for w in self.net.all_witnesses(self.X):        # the home dies; the committee takes over
            self.net.down.add(w.pk)
        self.net.clock.advance(DEAD + 1)
        self.net.probe(self.X)
        self.net.succeed(self.X, [KeyPair.generate() for _ in range(4)])
        return tid


class RepresentReleases(unittest.TestCase):
    def test_the_successor_holds_the_record_contested_and_deep_confirmation_fails(self):
        w = World()
        tid = w.pay_and_take_over()
        dossier = w.alice.dossier.ancestry([tid])
        self.assertTrue(all(m.records[w.sigil].tid == CONTESTED for m in w.net.witnesses(w.X)))
        with self.assertRaisesRegex(InvalidDossier, "deep confirmation failed"):
            Wallet("erin", w.net, w.X).deep_confirm(dossier, [tid])

    def test_showing_the_death_proof_again_lets_the_payee_confirm(self):
        w = World()
        tid = w.pay_and_take_over()
        dossier = w.alice.dossier.ancestry([tid])
        self.assertEqual(w.alice.represent_releases([tid], dossier), 1)
        Wallet("erin", w.net, w.X).deep_confirm(dossier, [tid])   # the payment's seal settles the lone candidate
        w.bob.receive(dossier, [model.ref(tid, 0)], deep=True)
        self.assertEqual(w.bob.balance(w.usd), 100)

    def test_an_unsealed_payment_is_voted_again_once_the_proof_is_shown(self):
        """The payment was still pending at the takeover (mirrored, no vote yet): once the
        proof kills the swap, the lone live binding is the payment's and the record is bound
        to it again, so the wallet's retry gets it sealed. Without the proof it is stuck."""
        w = World()
        refs, outs = w.alice.payment_outputs(w.usd, 100, w.bob.address())
        header, body, tid = w.alice.prepare(refs, outs)
        unlocks = w.alice.authorise(header, body)
        for x in w.net.all_witnesses(w.X):
            w.net.down.add(x.pk)                        # the home is gone: the committee alone acks it
        with release_lost(), self.assertRaises(SealFailed):
            w.alice.seal(header, body, unlocks)
        w.net.clock.advance(DEAD + 1)
        w.net.probe(w.X)
        w.net.succeed(w.X, [KeyPair.generate() for _ in range(4)])
        self.assertTrue(all(m.records[w.sigil].tid == CONTESTED for m in w.net.witnesses(w.X)))
        proof = w.alice.aborted[w.sigil]["proof"]
        saved = w.alice.aborted.pop(w.sigil)
        with self.assertRaises(SealFailed):             # the swap's binding is alive as far as they know
            w.alice.seal(header, body, unlocks)
        w.alice.aborted[w.sigil] = saved
        seals = w.alice.seal(header, body, unlocks)     # ``seal`` shows the proof again first
        self.assertEqual(len(seals), 1)
        self.assertEqual(proof, saved["proof"])

    def test_a_wallet_without_the_proof_cannot_help(self):
        w = World()
        tid = w.pay_and_take_over()
        dossier = w.alice.dossier.ancestry([tid])
        self.assertEqual(Wallet("zed", w.net, w.X).represent_releases([tid], dossier), 0)
        with self.assertRaisesRegex(InvalidDossier, "deep confirmation failed"):
            Wallet("erin", w.net, w.X).deep_confirm(dossier, [tid])

    def test_an_intermediate_payer_cannot_help_but_the_original_aborter_can(self):
        """Chaos run-43's shape: alice aborted and spent the coin to bob, bob pays carol. Carol's deep
        confirmation of bob's payment fails on alice's old record; bob holds no proof for it (he
        never aborted), alice does, and she can show it against bob's dossier."""
        w = World()
        tid = w.pay_and_take_over()
        w.bob.receive(w.alice.dossier.ancestry([tid]), [model.ref(tid, 0)], deep=False)  # bob did not confirm deeply
        carol = Wallet("carol", w.net, w.X)
        refs, outs = w.bob.payment_outputs(w.usd, 100, carol.address())
        tid2 = w.bob.transact(refs, outs)
        dossier = w.bob.dossier.ancestry([tid2])
        with self.assertRaisesRegex(InvalidDossier, "deep confirmation failed"):
            carol.receive(dossier, [model.ref(tid2, 0)], deep=True)
        self.assertEqual(w.bob.represent_releases([tid2], dossier), 0)
        with self.assertRaisesRegex(InvalidDossier, "deep confirmation failed"):
            carol.receive(dossier, [model.ref(tid2, 0)], deep=True)
        self.assertEqual(w.alice.represent_releases([tid2], dossier), 1)
        carol.receive(dossier, [model.ref(tid2, 0)], deep=True)
        self.assertEqual(carol.balance(w.usd), 100)

    def test_the_proof_survives_spending_and_a_saved_wallet(self):
        w = World()
        w.pay_and_take_over()
        self.assertTrue(w.alice.aborted[w.sigil]["spent"])
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, "wallet")
            wallet_store.save(w.alice, path)
            again = wallet_store.load(path, w.net)
        self.assertIn(w.sigil, again.aborted)

    def test_only_a_bounded_number_of_spent_proofs_is_kept(self):
        w = World()
        w.alice.ABORTED_KEPT = 0
        w.pay_and_take_over()
        self.assertNotIn(w.sigil, w.alice.aborted)


if __name__ == "__main__":
    unittest.main()
