"""A seal one vote short after a conviction, with the missing member past its expiry (chaos
``--bonds`` seed 1 and ``--tls --stamps --bonds`` seed 1: ``payment-undelivered``, 28 entries).

A constellation of four tolerates one Byzantine member (quorum 3). A payer seals while one honest
member restarts: the seal is the Byzantine member's vote and two honest ones, exactly a quorum.
The authorisation then expires, so the member can never bind the sigil (SPEC §5.1), and a holder
learns that the Byzantine member equivocated (SPEC §3.8): without its vote the seal has two of
three, for ever, and on a home that never rotates (a bonded one) every payment descending from it
was refused by that holder. The payer now asks the members that missed a seal to vote while the
authorisation is live (``Wallet.top_up_seals``), so the seal holds every honest vote. The strict
rule (a quorum of members not convicted) is unchanged: a seal that stays short stays refused.
"""

import unittest

from sigil import InvalidDossier, Network, Wallet, model
from sigil.proofs import verify_seal
from tests.adversary import Equivocator


class World:
    def __init__(self):
        self.net = Network()
        self.X = self.net.create_constellation("x", 4, byzantine={0: Equivocator})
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
    def test_the_observed_stall_the_payee_refuses_a_seal_one_vote_short_for_good(self):
        w = World()
        tid = w.pay()
        self.assertEqual(len(w.seal(tid)["votes"]), 3)             # the Byzantine vote counted
        w.convict(w.bob)
        w.net.clock.advance(10_000)                               # the member can no longer bind
        with self.assertRaisesRegex(InvalidDossier, "seal lacks a quorum"):
            w.bob.receive(w.alice.dossier.ancestry([tid]), [model.ref(tid, 0)])
        self.assertEqual(w.bob.balance(w.usd), 0)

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

    def test_after_the_expiry_nothing_is_asked_and_the_strict_rule_stands(self):
        w = World()
        tid = w.pay()
        w.net.clock.advance(10_000)
        self.assertEqual(w.alice.top_up_seals(), 0)
        self.assertEqual(len(w.seal(tid)["votes"]), 3)
        w.convict(w.bob)
        with self.assertRaisesRegex(InvalidDossier, "seal lacks a quorum"):
            w.bob.receive(w.alice.dossier.ancestry([tid]), [model.ref(tid, 0)])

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
