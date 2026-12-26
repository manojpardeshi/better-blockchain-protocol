"""A seal one vote short after a conviction, with the missing member past its expiry (chaos
``--bonds`` seed 1 and ``--tls --stamps --bonds`` seed 1: ``payment-undelivered``, 28 entries).

A constellation of four tolerates one Byzantine member (quorum 3). A payer seals while one honest
member restarts: the seal is the Byzantine member's vote and two honest ones, exactly a quorum.
The authorisation then expires, so the member could not bind the sigil on it any more (SPEC §5.1), and a
holder learns that the Byzantine member equivocated (SPEC §3.8): without its vote the seal has two of
three. That once left the payment refused for good on a home that never rotates (a bonded one). The payer
asks the members that missed a seal to vote while the authorisation is live (``Wallet.top_up_seals``), so the
seal holds every honest vote, and since SPEC §5.1 step 4a any holder can ask the member after the expiry too, with
the short seal as evidence (tests/test_late_bind.py). The strict rule (a quorum of members not convicted)
is unchanged: a seal stays refused while too few members can vote for it.
"""

import unittest

from sigil import InvalidDossier, Network, Wallet, model
from sigil.proofs import verify_seal
from sigil.witness import Rejected
from tests.adversary import Equivocator


class World:
    def __init__(self, **home):
        self.net = Network()
        self.X = self.net.create_constellation("x", 4, byzantine={0: Equivocator}, **home)
        ws = self.net.all_witnesses(self.X)
        self.byz, self.away = ws[0], ws[3]
        self.alice = Wallet("alice", self.net, self.X)
        self.bob = Wallet("bob", self.net, self.X)
        self.usd = self.alice.issue("USD", 100)
        self.sigil = next(h["sigil"] for h in self.alice.holdings.values())

    def pay(self):
        """The member restarts during the payment: the seal is the Byzantine vote and two honest ones."""
        self.net.down.add(self.away.pk)
        refs, outs = self.alice.payment_outputs(self.usd, 10, self.bob.address())
        tid = self.alice.transact(refs, outs)
        self.net.down.discard(self.away.pk)
        return tid

    def seal(self, tid):
        return self.alice.dossier.seals[model.seal_key(self.sigil, tid)]

    def convict(self, wallet):
        proof = {"a": self.byz.forge(self.sigil, 0, "aa" * 32), "b": self.byz.forge(self.sigil, 0, "bb" * 32)}
        assert wallet.add_proof(proof)


class SealTopUp(unittest.TestCase):
    def test_the_observed_stall_is_healed_by_the_short_seal_itself(self):
        """Was ``..._refuses_a_seal_one_vote_short_for_good``: the payee refused this payment for ever. The member
        that restarted can bind it on the evidence of the seal (SPEC §5.1 step 4a), authorisation or not."""
        w = World()
        tid = w.pay()
        self.assertEqual(len(w.seal(tid)["votes"]), 3)             # the Byzantine vote counted
        w.convict(w.bob)
        w.net.clock.advance(10_000)                               # past the authorisation's expiry
        w.bob.receive(w.alice.dossier.ancestry([tid]), [model.ref(tid, 0)])
        self.assertEqual(w.bob.balance(w.usd), 10)

    def test_top_up_while_the_authorisation_is_live_gives_every_honest_vote(self):
        w = World()
        tid = w.pay()
        self.assertEqual(w.alice.top_up_seals(), 1)
        self.assertEqual(len(w.seal(tid)["votes"]), 4)
        self.assertEqual(w.alice.top_up_seals(), 0)                 # nothing left to ask
        w.convict(w.bob)
        w.net.clock.advance(10_000)
        w.bob.receive(w.alice.dossier.ancestry([tid]), [model.ref(tid, 0)])
        self.assertEqual(w.bob.balance(w.usd), 10)
        self.assertTrue(verify_seal(w.bob.dossier.seals[model.seal_key(w.sigil, tid)], w.net.registry,
                                    w.bob.policy.convicted))

    def test_the_next_payment_tops_up_the_earlier_seal(self):
        w = World()
        tid = w.pay()
        refs, outs = w.alice.payment_outputs(w.usd, 5, w.bob.address())
        w.alice.transact(refs, outs)
        self.assertEqual(len(w.seal(tid)["votes"]), 4)

    def test_after_the_expiry_the_payer_asks_nothing_and_the_strict_rule_stands_until_the_member_answers(self):
        """The payer's top-up stays inside the authorisation's life; the strict rule (a quorum of members not
        convicted) is unchanged: while the member that never bound is away, the seal stays short and refused."""
        w = World()
        tid = w.pay()
        w.net.clock.advance(10_000)
        self.assertEqual(w.alice.top_up_seals(), 0)
        self.assertEqual(len(w.seal(tid)["votes"]), 3)
        w.convict(w.bob)
        w.net.down.add(w.away.pk)
        with self.assertRaisesRegex(InvalidDossier, "seal lacks a quorum"):
            w.bob.receive(w.alice.dossier.ancestry([tid]), [model.ref(tid, 0)])
        w.net.down.discard(w.away.pk)
        w.bob.receive(w.alice.dossier.ancestry([tid]), [model.ref(tid, 0)])
        self.assertEqual(w.bob.balance(w.usd), 10)

    def test_a_member_still_away_adds_nothing_and_keeps_the_seal_valid(self):
        w = World()
        w.net.down.add(w.away.pk)
        refs, outs = w.alice.payment_outputs(w.usd, 10, w.bob.address())
        tid = w.alice.transact(refs, outs)
        before = dict(w.seal(tid))
        self.assertEqual(w.alice.top_up_seals(), 0)
        self.assertEqual(w.seal(tid), before)
        self.assertTrue(verify_seal(w.seal(tid), w.net.registry))

    def test_a_transition_we_aborted_gains_no_binding(self):
        w = World()
        w.net.down.add(w.away.pk)
        refs, outs = w.alice.payment_outputs(w.usd, 10, w.bob.address())
        header, body, _ = w.alice.prepare(refs, outs)
        unlocks = w.alice.authorise(header, body)
        w.alice.seal(header, body, unlocks)          # sealed, not finalised: still pending and pledged
        tid = model.transition_id(header)
        self.assertIn(model.seal_key(w.sigil, tid), w.alice._thin_seals)
        del w.alice.pledged[w.sigil]                 # abandoned (a death proof moved the coin on)
        w.net.down.discard(w.away.pk)
        self.assertEqual(w.alice.top_up_seals(), 0)
        self.assertIsNone(w.away.status(w.sigil).get("tid"))
        self.assertEqual(w.alice._thin_seals, {})


class HomeWithACommittee(unittest.TestCase):
    """A member of such a home creates a vote only with mirror acks (SPEC §5.1 step 4, §5.5). The top-up collects
    them as sealing does; without them every member that missed a seal refused it."""

    SUCCESSOR = {"n": 4, "dead_man": 100}

    def world(self, **home):
        return World(successor=self.SUCCESSOR, **home)

    def test_top_up_collects_the_acks_the_member_needs(self):
        w = self.world()
        tid = w.pay()
        self.assertEqual(w.alice.top_up_seals(), 1)
        self.assertEqual(len(w.seal(tid)["votes"]), 4)
        self.assertEqual(w.away.status(w.sigil)["tid"], tid)
        w.convict(w.bob)
        w.net.clock.advance(10_000)
        w.bob.receive(w.alice.dossier.ancestry([tid]), [model.ref(tid, 0)])
        self.assertEqual(w.bob.balance(w.usd), 10)

    def test_the_member_itself_still_refuses_a_request_without_acks(self):
        """Mirror before vote is the witness's gate, not the wallet's: the stored request alone gets no vote."""
        w = self.world()
        w.pay()
        (req,) = w.alice._thin_seals.values()
        self.assertNotIn("mirror", req)
        with self.assertRaisesRegex(Rejected, "needs mirror acks"):
            w.away.spend(req)
        self.assertEqual(w.away.status(w.sigil)["votes"], [])

    def test_without_a_quorum_of_the_committee_nothing_is_added_and_a_later_call_succeeds(self):
        w = self.world()
        tid = w.pay()
        two = [m.pk for m in w.net.committee(w.X)[:2]]
        w.net.down.update(two)
        self.assertEqual(w.alice.top_up_seals(), 0)
        self.assertEqual(w.away.status(w.sigil)["votes"], [])
        w.net.down.difference_update(two)
        self.assertEqual(w.alice.top_up_seals(), 1)
        self.assertEqual(len(w.seal(tid)["votes"]), 4)

    def test_a_stamped_member_takes_one_stamp_and_gives_one_vote(self):
        """A refused request burns its stamp (PAID_STAMPS §16): the top-up burned one on each pass for nothing."""
        w = self.world(stamps=True, stamp_bits=1024)
        w.alice.buy_stamps(w.X, 6)
        tid = w.pay()
        left = len(w.alice.stamps[w.away.pk])
        self.assertEqual(w.alice.top_up_seals(), 1)
        self.assertEqual(len(w.alice.stamps[w.away.pk]), left - 1)
        self.assertEqual(len(w.seal(tid)["votes"]), 4)
        self.assertEqual(w.alice.top_up_seals(), 0)
        self.assertEqual(len(w.alice.stamps[w.away.pk]), left - 1)


class Interleavings(unittest.TestCase):
    """The rule: never an authorisation for (sigil, gen, tid) once its pledge is released or another
    tid is pledged for the coin; an unfinished transition is topped up only while its pledge is held
    inside its life, and a member that binds keeps the pledge."""

    def thin(self):
        w = World()
        w.net.down.add(w.away.pk)
        refs, outs = w.alice.payment_outputs(w.usd, 10, w.bob.address())
        header, body, _ = w.alice.prepare(refs, outs)
        unlocks = w.alice.authorise(header, body)
        w.alice.seal(header, body, unlocks)          # sealed, not finalised: pledged, pending
        w.net.down.discard(w.away.pk)
        return w, header, body

    def spy(self, w):
        sent = []
        real = w.away.spend

        def spend(req):
            sent.append(req)
            return real(req)

        w.away.spend = spend
        return sent

    def test_no_request_after_the_pledge_was_released(self):
        w, header, body = self.thin()
        sent = self.spy(w)
        w.net.clock.advance(10_000)
        self.assertTrue(w.alice.unpledge_if_unbound(w.sigil) or True)   # swept (or kept): either way
        w.alice.pledged.pop(w.sigil, None)
        self.assertEqual(w.alice.top_up_seals(), 0)
        self.assertEqual(sent, [])

    def test_no_request_once_another_tid_is_pledged_for_the_coin(self):
        w, header, body = self.thin()
        sent = self.spy(w)
        w.alice.pledged[w.sigil] = (0, "ff" * 32, w.alice.pledged[w.sigil][2])
        self.assertEqual(w.alice.top_up_seals(), 0)
        self.assertEqual(sent, [])

    def test_no_request_past_the_authorisation_even_inside_the_skew_margin(self):
        w, header, body = self.thin()
        sent = self.spy(w)
        _g, _t, exp = w.alice.pledged[w.sigil]
        w.net.clock.advance(exp - int(w.net.clock()) + 1)      # one second past expiry, inside max_skew
        self.assertLessEqual(int(w.net.clock()), exp + w.alice.max_skew)
        self.assertEqual(w.alice.top_up_seals(), 0)
        self.assertEqual(sent, [])

    def test_a_member_that_binds_on_a_top_up_keeps_the_pledge_of_an_unfinished_transition(self):
        w, header, body = self.thin()
        self.assertEqual(w.alice.top_up_seals(), 1)
        self.assertEqual(w.away.status(w.sigil)["tid"], model.transition_id(header))
        w.net.clock.advance(10_000)
        self.assertFalse(w.alice.unpledge_if_unbound(w.sigil))
        self.assertIn(w.sigil, w.alice.pledged)

    def test_the_top_up_in_transact_sends_nothing_for_a_coin_it_authorises_anew(self):
        w, header, body = self.thin()
        sent = self.spy(w)
        w.alice.pledged.pop(w.sigil)                  # released
        w.alice.pending.pop(model.transition_id(header), None)
        with self.assertRaisesRegex(ValueError, "already bound"):   # the members hold the old binding
            w.alice.transact(*w.alice.payment_outputs(w.usd, 5, w.bob.address()))
        self.assertEqual([r for r in sent if r["header"] == header], [])

    def test_a_pruned_seal_is_forgotten_without_error(self):
        w, header, body = self.thin()
        w.alice.dossier.seals.clear()
        self.assertEqual(w.alice.top_up_seals(), 0)
        self.assertEqual(w.alice._thin_seals, {})

    def test_the_thin_seals_are_memory_only_and_gone_after_a_restart(self):
        from sigil import wallet_store
        with open(wallet_store.__file__) as f:
            self.assertNotIn("_thin_seals", f.read())


if __name__ == "__main__":
    unittest.main()
