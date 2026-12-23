"""A seal that reached its quorum through a witness convicted since (chaos seed 3).

A payer seals while one honest member is away: the seal is exactly a quorum, and one of its
votes is a Byzantine member's. Later a holder learns that member equivocated (SPEC §3.8) and
stops counting its votes (§3.6): the seal no longer has a quorum for that holder, and the payment
was refused for good. The remedy is a fresh seal from the members of the home's current version,
which hold the binding (they adopted it); ``Wallet.receive`` now asks for it by itself
(``Wallet.reinforce_seals``).
"""

import unittest
from unittest import mock

from sigil import InvalidDossier, KeyPair, Network, SealFailed, Wallet, model
from sigil.proofs import verify_seal
from tests.adversary import Equivocator


class World:
    def __init__(self):
        self.net = Network()
        self.X = self.net.create_constellation("x", 5, byzantine={0: Equivocator})
        self.byz = self.net.all_witnesses(self.X)[0]
        self.away = self.net.all_witnesses(self.X)[4]
        self.alice = Wallet("alice", self.net, self.X)
        self.bob = Wallet("bob", self.net, self.X)
        self.usd = self.alice.issue("USD", 100)
        self.sigil = next(h["sigil"] for h in self.alice.holdings.values())

    def weak_payment(self, pays=None):
        """Alice pays while one honest member is away: exactly a quorum, the Byzantine vote included."""
        self.net.down.add(self.away.pk)
        refs, outs = self.alice.payment_outputs_many(self.usd, pays or [(self.bob.address(), 10)])
        tid = self.alice.transact(refs, outs)
        self.net.down.discard(self.away.pk)
        (seal,) = self.alice.dossier.ancestry([tid]).seals.values()
        assert len(seal["votes"]) == 4 and self.byz.pk in {v["witness"] for v in seal["votes"]}
        return tid

    def convict(self, *wallets):
        proof = {"a": self.byz.forge(self.sigil, 0, "aa" * 32), "b": self.byz.forge(self.sigil, 0, "bb" * 32)}
        for w in wallets:
            assert w.add_proof(proof)

    def rotate(self):
        self.net.clock.advance(10_000)        # every authorisation has expired
        self.net.rotate(self.X, [KeyPair.generate() for _ in range(5)])


class SealReinforcement(unittest.TestCase):
    def test_a_payee_that_convicted_a_signer_asks_for_a_fresh_seal_itself(self):
        w = World()
        tid = w.weak_payment()
        w.convict(w.bob)
        w.bob.receive(w.alice.dossier.ancestry([tid]), [model.ref(tid, 0)])    # the member is back: it votes now
        self.assertEqual(w.bob.balance(w.usd), 10)
        self.assertTrue(verify_seal(w.bob.dossier.seals[model.seal_key(w.sigil, tid)], w.net.registry,
                                    w.bob.policy.convicted))

    def test_after_the_authorisation_expired_the_missing_member_binds_on_the_seal(self):
        """Was ``test_after_the_authorisation_expired_the_home_must_have_rotated``: past the expiry the missing
        member could not bind, so the payee had to wait for a rotation. Now the short seal is itself the evidence
        for a late bind (SPEC §5.1 step 4a, tests/test_late_bind.py) and no rotation is needed."""
        w = World()
        tid = w.weak_payment()
        w.convict(w.bob)
        w.net.clock.advance(10_000)            # the missing member can no longer bind on the authorisation alone
        self.assertIsNone(w.away.status(w.sigil).get("tid"))
        w.bob.receive(w.alice.dossier.ancestry([tid]), [model.ref(tid, 0)])
        self.assertEqual(w.bob.balance(w.usd), 10)
        self.assertEqual(w.away.status(w.sigil).get("tid"), tid)

    def test_a_rotation_still_heals_the_payment_too(self):
        w = World()
        tid = w.weak_payment()
        w.convict(w.bob)
        w.rotate()                             # the members of the new version adopted the binding
        w.bob.receive(w.alice.dossier.ancestry([tid]), [model.ref(tid, 0)])
        self.assertEqual(w.bob.balance(w.usd), 10)

    def test_reinforce_seals_replaces_only_what_verifies_under_our_policy(self):
        w = World()
        tid = w.weak_payment()
        w.convict(w.alice)
        w.net.clock.advance(10_000)
        w.net.down.add(w.away.pk)              # the member that never bound it is unreachable: nothing to fix yet
        before = dict(w.alice.dossier.seals)
        self.assertEqual(w.alice.reinforce_seals([tid]), set())
        self.assertEqual(w.alice.dossier.seals, before)
        w.net.down.discard(w.away.pk)          # eventual delivery: it binds on the seal and votes
        key = model.seal_key(w.sigil, tid)
        self.assertEqual(w.alice.reinforce_seals([tid]), {key})
        self.assertTrue(verify_seal(w.alice.dossier.seals[key], w.net.registry, w.alice.policy.convicted))
        self.assertEqual(w.alice.reinforce_seals([tid]), set())        # nothing left to do

    def test_a_weak_seal_we_hold_does_not_shadow_a_good_one_we_are_sent(self):
        """Carol holds the weak seal herself (she was paid by it before the conviction) and
        later receives a coin whose history carries the same transition: ``Dossier.merge``
        keeps her own seal, which no longer counts, so a fresh seal must replace it."""
        w = World()
        carol = Wallet("carol", w.net, w.X)
        tid = w.weak_payment([(carol.address(), 10), (w.bob.address(), 20)])
        carol.receive(w.alice.dossier.ancestry([tid]), [model.ref(tid, 0)])        # accepted: not yet convicted
        w.bob.receive(w.alice.dossier.ancestry([tid]), [model.ref(tid, 1)])
        w.convict(carol, w.bob)
        w.rotate()
        refs, outs = w.bob.payment_outputs(w.usd, 5, carol.address())
        tid2 = w.bob.transact(refs, outs)
        carol.receive(w.bob.dossier.ancestry([tid2]), [model.ref(tid2, 0)])
        self.assertEqual(carol.balance(w.usd), 15)
        self.assertTrue(verify_seal(carol.dossier.seals[model.seal_key(w.sigil, tid)],
                                    w.net.registry, carol.policy.convicted))

    def test_a_forged_seal_costs_the_witnesses_no_request(self):
        w = World()
        tid = w.weak_payment()
        w.convict(w.bob)
        dossier = w.alice.dossier.ancestry([tid])
        key = model.seal_key(w.sigil, tid)
        dossier.seals[key] = dict(dossier.seals[key], votes=dossier.seals[key]["votes"][:2])   # short of any quorum
        w.net.clock.advance(10_000)
        with mock.patch("sigil.wallet.request_seal") as asked:
            with self.assertRaises(InvalidDossier):
                w.bob.receive(dossier, [model.ref(tid, 0)])
        asked.assert_not_called()

    def test_a_wallet_that_knows_the_proof_does_not_seal_through_the_convicted_vote(self):
        w = World()
        w.convict(w.alice)
        w.net.down.add(w.away.pk)
        refs, outs = w.alice.payment_outputs(w.usd, 10, w.bob.address())
        with self.assertRaises(SealFailed):
            w.alice.transact(refs, outs)
        w.net.down.discard(w.away.pk)
        tid = w.alice.transact(refs, outs)      # with the member back, a clean quorum is possible
        w.bob.receive(w.alice.dossier.ancestry([tid]), [model.ref(tid, 0)])
        self.assertEqual(w.bob.balance(w.usd), 10)


if __name__ == "__main__":
    unittest.main()
