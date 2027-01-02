"""A Byzantine member's late vote must not freeze a coin (chaos ``--bonds`` seed 1 ``final-payment-failed``).

The chaos ``delayed_expiry`` scenario holds a payment's requests in flight past their expiry and
delivers them right after the payer released the pledge (SPEC §4 rule 3). Honest members refuse (the
authorisation expired); a Byzantine member that votes for anything (``equivocate``) answers, and its
STATUS then shows a vote for the abandoned transition. Before SPEC §4 rule 3a the wallet's own check
before it authorised that coin again (``Wallet._bound_elsewhere``) refused on that single report, for
good: "refusing to equivocate: sigil is already bound to another transition". Safe (a lone vote can
never make a seal) but one faulty member, inside the fault budget, froze the coin.

Rule 3a: a report of a transition the wallet itself released is set aside when the home's charter is
the one the release was made under, every reported transition is a released one, and the members that
reported plus the members that did not answer number at most f. Every other report still blocks. The
tests pin both halves: what no longer freezes, and each case that must still refuse.
"""

import json
import os
import tempfile
import unittest

from sigil import KeyPair, Network, Wallet, wallet_store
from sigil.charter import charter_hash, quorum
from sigil.witness import CONTESTED
from tests.adversary import Equivocator


class Scene:
    """A home of ``n`` members (``byz`` Equivocators), alice with one coin, an authorisation held back."""

    def __init__(self, n=4, byz=(0,)):
        self.net = Network()
        self.X = self.net.create_constellation("x", n, byzantine={i: Equivocator for i in byz})
        self.members = self.net.all_witnesses(self.X)
        self.alice, self.bob = Wallet("alice", self.net, self.X), Wallet("bob", self.net, self.X)
        self.usd = self.alice.issue("USD", 100)
        self.sigil = next(h["sigil"] for h in self.alice.holdings.values())
        self.refs = [h["ref"] for h in self.alice.holdings.values()]

    def authorise(self, amount=10, w=None):
        """Authorise a payment and keep its requests in flight. Returns ``(tid, deliver)``."""
        w = w or self.alice
        refs, outs = w.payment_outputs(self.usd, amount, self.bob.address())
        header, body, tid = w.prepare(refs, outs)
        unlocks = w.authorise(header, body)
        req = {"sigil": self.sigil, "header": header, "home": self.X, "unlock": unlocks[self.sigil],
               **{k: w.dossier.output(refs[0])[k] for k in ("lock", "salt")}}

        def deliver(members):
            for m in members:
                try:
                    m.spend(req)
                except Exception:  # noqa: BLE001
                    pass   # honest members: the authorisation expired
        return tid, deliver

    def expire(self):
        self.net.clock.advance(10_000)

    def next_payment(self, w=None, amount=5):
        w = w or self.alice
        refs = self.refs
        return w.prepare(*w.payment_outputs_many(self.usd, [(self.bob.address(), amount)], refs=refs))[:2]

    def votes_for(self, tid):
        return [m.pk for m in self.members if any(v["tid"] == tid for v in m.status(self.sigil)["votes"])]


class LateVote(unittest.TestCase):
    def test_a_late_vote_of_one_byzantine_member_no_longer_freezes_the_coin(self):
        sc = Scene()
        byz = sc.members[0]
        tid, deliver = sc.authorise()
        sc.expire()
        self.assertTrue(sc.alice.unpledge_if_unbound(sc.sigil))    # nobody holds anything: released
        deliver(sc.members)                                        # the held requests arrive late
        self.assertEqual(byz.status(sc.sigil)["votes"][0]["tid"], tid)
        self.assertEqual([m.status(sc.sigil)["tid"] for m in sc.members[1:]], [None] * 3)
        sc.alice.authorise(*sc.next_payment())                     # was: "already bound to another transition"
        self.assertEqual(len(sc.alice.pledged), 1)

    def test_and_the_coin_is_then_paid_end_to_end(self):
        sc = Scene()
        _tid, deliver = sc.authorise()
        sc.expire()
        self.assertTrue(sc.alice.unpledge_if_unbound(sc.sigil))
        deliver(sc.members)
        sc.alice.pay(sc.bob, sc.usd, 5)
        self.assertEqual(sum(h["parcel"]["amount"] for h in sc.bob.holdings.values()), 5)

    def test_the_release_record_survives_a_save_and_a_load(self):
        sc = Scene()
        _tid, deliver = sc.authorise()
        sc.expire()
        self.assertTrue(sc.alice.unpledge_if_unbound(sc.sigil))
        deliver(sc.members)
        with tempfile.TemporaryDirectory() as d:
            wallet_store.save(sc.alice, d)
            again = wallet_store.load(d, sc.net)
            self.assertEqual(again.released, sc.alice.released)
            again.authorise(*sc.next_payment(again))               # the CLI loads the wallet for every command
            self.assertEqual(len(again.pledged), 1)

    def test_a_malformed_release_record_in_the_file_is_forgotten_and_the_coin_blocks(self):
        sc = Scene()
        _tid, deliver = sc.authorise()
        sc.expire()
        self.assertTrue(sc.alice.unpledge_if_unbound(sc.sigil))
        deliver(sc.members)
        with tempfile.TemporaryDirectory() as d:
            wallet_store.save(sc.alice, d)
            p = os.path.join(d, "state.json")
            with open(p) as f:
                st = json.load(f)
            st["released"] = {sc.sigil: ["junk"], "x": {"a": {"b": 1}}}
            with open(p, "w") as f:
                json.dump(st, f)
            again = wallet_store.load(d, sc.net)
            self.assertEqual(again.released, {})
            with self.assertRaisesRegex(ValueError, "already bound to another transition"):
                again.authorise(*sc.next_payment(again))


class StillBlocks(unittest.TestCase):
    """Each case in which a report may be honest and the transition may still seal."""

    def test_a_live_pledge_blocks_whatever_the_reports(self):
        sc = Scene()
        _tid, deliver = sc.authorise()
        deliver(sc.members)                                        # not expired: honest members bind it
        with self.assertRaisesRegex(ValueError, "already pledged"):
            sc.alice.authorise(*sc.next_payment())

    def test_a_single_report_of_a_transition_the_wallet_has_no_record_of_blocks(self):
        sc = Scene()
        tid, deliver = sc.authorise()
        sc.expire()
        deliver(sc.members)
        sc.alice.pledged.clear()                                   # a pledge lost: no release, no record
        sc.alice.pending.clear()
        with self.assertRaisesRegex(ValueError, "already bound to another transition"):
            sc.alice.authorise(*sc.next_payment())
        self.assertIn(tid, [v["tid"] for v in sc.members[0].status(sc.sigil)["votes"]])

    def test_a_wallet_restored_from_a_backup_taken_before_the_authorisation_blocks(self):
        sc = Scene()
        with tempfile.TemporaryDirectory() as d:
            wallet_store.save(sc.alice, d)                         # the backup: no pledge, no record
            _tid, deliver = sc.authorise()
            deliver(sc.members)
            sc.expire()
            restored = wallet_store.load(d, sc.net)
            self.assertNotIn(sc.sigil, restored.pledged)
            with self.assertRaisesRegex(ValueError, "already bound to another transition"):
                restored.authorise(*sc.next_payment(restored))

    def test_a_backup_taken_before_the_release_still_holds_the_pledge(self):
        sc = Scene()
        with tempfile.TemporaryDirectory() as d:
            _tid, deliver = sc.authorise()
            wallet_store.save(sc.alice, d)                         # backup with the pledge
            sc.expire()
            self.assertTrue(sc.alice.unpledge_if_unbound(sc.sigil))
            deliver(sc.members)
            restored = wallet_store.load(d, sc.net)
            self.assertIn(sc.sigil, restored.pledged)              # forgetting a release is the safe direction
            with self.assertRaisesRegex(ValueError, "already pledged"):
                restored.authorise(*sc.next_payment(restored))

    def test_more_than_f_reports_block(self):
        # Two Equivocators in a home of 4 (f = 1): outside the fault budget, so a release is no
        # longer evidence that the reporters are all faulty.
        sc = Scene(4, byz=(0, 1))
        _tid, deliver = sc.authorise()
        sc.expire()
        self.assertTrue(sc.alice.unpledge_if_unbound(sc.sigil))
        deliver(sc.members)
        with self.assertRaisesRegex(ValueError, "already bound to another transition"):
            sc.alice.authorise(*sc.next_payment())

    def test_f_reports_and_one_unreachable_member_block(self):
        sc = Scene()
        _tid, deliver = sc.authorise()
        sc.expire()
        self.assertTrue(sc.alice.unpledge_if_unbound(sc.sigil))
        deliver(sc.members)
        sc.net.down.add(sc.members[3].pk)                          # the silent one might be bound
        with self.assertRaisesRegex(ValueError, "already bound to another transition"):
            sc.alice.authorise(*sc.next_payment())
        sc.net.down.discard(sc.members[3].pk)                      # back: f reports, everyone answered
        sc.alice.authorise(*sc.next_payment())

    def test_a_report_of_a_second_transition_the_wallet_has_no_record_of_blocks(self):
        sc = Scene()
        _t1, deliver1 = sc.authorise()
        sc.expire()
        self.assertTrue(sc.alice.unpledge_if_unbound(sc.sigil))
        deliver1(sc.members)                                       # a released one, reported
        t2, deliver2 = sc.authorise(7)                             # a second one, then its pledge is lost
        deliver2(sc.members)
        sc.alice.pledged.clear()
        sc.alice.pending.clear()
        self.assertIn(t2, [v["tid"] for v in sc.members[0].status(sc.sigil)["votes"]])
        with self.assertRaisesRegex(ValueError, "already bound to another transition"):
            sc.alice.authorise(*sc.next_payment())

    def test_a_release_survives_a_rotation_a_lone_late_report_is_set_aside(self):
        # SPEC §4 rule 3a across a charter change: what the new members inherited by ADOPT is in their own
        # reports, so the count decides. Here no honest new member holds the released transition; one
        # faulty new member shows it (a late vote), and that is set aside as before the rotation.
        sc = Scene()
        tid, deliver = sc.authorise()
        sc.expire()
        self.assertTrue(sc.alice.unpledge_if_unbound(sc.sigil))
        sc.net.rotate(sc.X, [KeyPair.generate() for _ in range(4)])
        members = sc.net.all_witnesses(sc.X)
        members[0].__class__ = Equivocator                         # a new member votes whatever it is asked
        deliver(members)                                           # (a member of the version after the release)
        self.assertEqual([v["tid"] for v in members[0].status(sc.sigil)["votes"]][-1:], [tid])
        self.assertTrue(sc.alice.released)
        sc.alice.authorise(*sc.next_payment())                     # not frozen

    def test_a_release_does_not_hide_a_binding_the_new_members_inherited(self):
        # A faulty OLD member that bound the released transition late hands that binding to every new member
        # by ADOPT (SPEC §5.4), whatever the expiry: now more than f members show it, so it blocks.
        # The release is an older wallet's, which leaves no release certificate: with one, the handover drops
        # the late binding (the next test).
        sc = Scene(byz=())
        sc.alice._certify = lambda *a: True
        tid, deliver = sc.authorise()
        sc.expire()
        self.assertTrue(sc.alice.unpledge_if_unbound(sc.sigil))
        sc.members[0].clock = lambda: 0                            # a faulty member that binds after expiry
        deliver(sc.members[:1])                                    # only member 0 binds it, late (and logs it)
        sc.net.rotate(sc.X, [KeyPair.generate() for _ in range(4)])
        new = sc.net.all_witnesses(sc.X)
        self.assertGreater(sum(1 for m in new if m.status(sc.sigil)["tid"] == tid), 1)
        with self.assertRaisesRegex(ValueError, "already bound to another transition"):
            sc.alice.authorise(*sc.next_payment())

    def test_with_a_release_certificate_the_late_binding_is_not_inherited(self):
        sc = Scene(byz=())
        tid, deliver = sc.authorise()
        sc.expire()
        self.assertTrue(sc.alice.unpledge_if_unbound(sc.sigil))
        sc.members[0].clock = lambda: 0                            # the same faulty member
        deliver(sc.members[:1])
        sc.net.rotate(sc.X, [KeyPair.generate() for _ in range(4)])
        new = sc.net.all_witnesses(sc.X)
        self.assertEqual([m.status(sc.sigil)["tid"] for m in new], [None] * 4)
        sc.alice.authorise(*sc.next_payment())

    def test_a_contested_record_blocks(self):
        sc = Scene()
        _tid, _deliver = sc.authorise()
        sc.expire()
        self.assertTrue(sc.alice.unpledge_if_unbound(sc.sigil))
        honest = sc.members[1]
        real = honest.status
        honest.status = lambda s: {**real(s), "tid": CONTESTED}    # one honest member holds candidates
        with self.assertRaisesRegex(ValueError, "already bound to another transition"):
            sc.alice.authorise(*sc.next_payment())

    def test_signing_a_released_transition_again_forgets_its_release(self):
        sc = Scene()
        refs, outs = sc.alice.payment_outputs(sc.usd, 10, sc.bob.address())
        header, body, tid = sc.alice.prepare(refs, outs)
        sc.alice.authorise(header, body)
        sc.expire()
        self.assertTrue(sc.alice.unpledge_if_unbound(sc.sigil))
        self.assertTrue(sc.alice.released)
        sc.alice.authorise(header, body)                           # the same transition, signed again
        self.assertFalse(sc.alice.released)

    def test_a_spent_coin_leaves_no_record(self):
        sc = Scene()
        _tid, deliver = sc.authorise()
        sc.expire()
        self.assertTrue(sc.alice.unpledge_if_unbound(sc.sigil))
        deliver(sc.members)
        sc.alice.pay(sc.bob, sc.usd, 100)
        self.assertEqual(sc.alice.released, {})


class RedTeam(unittest.TestCase):
    """An adversary with f members and control of the network cannot get two transitions sealed."""

    @staticmethod
    def seals(sc, tids):
        """The tids that hold a quorum of votes at the coin's generation (what a valid seal needs)."""
        q = quorum(len(sc.members))
        return [t for t in tids if len(sc.votes_for(t)) >= q]

    def test_f_byzantine_members_and_late_delivery_make_no_second_seal(self):
        for n, byz in ((4, (0,)), (7, (0, 1)), (10, (2, 5, 8))):
            with self.subTest(n=n):
                sc = Scene(n, byz)
                t1, deliver1 = sc.authorise()
                sc.expire()
                self.assertTrue(sc.alice.unpledge_if_unbound(sc.sigil))
                deliver1(sc.members)                               # f faulty members vote the released tid
                self.assertEqual(len(sc.votes_for(t1)), len(byz))
                refs, outs = sc.alice.payment_outputs(sc.usd, 5, sc.bob.address())
                header, body, t2 = sc.alice.prepare(refs, outs)
                unlocks = sc.alice.authorise(header, body)         # accepted: only f reports of a released one
                sc.alice.seal(header, body, unlocks)               # and it seals, whatever the f vote
                deliver1(sc.members)                               # the adversary re-delivers the old request
                for m in reversed(sc.members):                     # and asks every member again, in any order
                    deliver1([m])
                self.assertEqual(self.seals(sc, [t1, t2]), [t2])
                self.assertLessEqual(len(sc.votes_for(t1)), len(byz))

    def test_the_relaxed_check_never_lets_a_sealed_coin_be_signed_over(self):
        # The count rule alone: a transition that holds a seal has at least f + 1 honest voters, so
        # they cannot be set aside even if the wallet's record of it were wrong. Forge such a record.
        sc = Scene()
        refs, outs = sc.alice.payment_outputs(sc.usd, 10, sc.bob.address())
        header, body, t1 = sc.alice.prepare(refs, outs)
        sc.alice.seal(header, body, sc.alice.authorise(header, body))
        self.assertIn(t1, self.seals(sc, [t1]))
        sc.alice.pledged.clear()
        sc.alice.pending.clear()
        charter = sc.net.registry.latest(sc.X)
        sc.alice.released[sc.sigil] = {0: {t1: charter_hash(charter)}}   # a wrong record of a sealed one
        with self.assertRaisesRegex(ValueError, "already bound to another transition"):
            sc.alice.authorise(*sc.next_payment())

    def test_requests_delivered_after_the_second_authorisation_still_bind_nobody_honest(self):
        sc = Scene()
        t1, deliver1 = sc.authorise()
        sc.expire()
        self.assertTrue(sc.alice.unpledge_if_unbound(sc.sigil))
        refs, outs = sc.alice.payment_outputs(sc.usd, 5, sc.bob.address())
        header, body, t2 = sc.alice.prepare(refs, outs)
        unlocks = sc.alice.authorise(header, body)
        deliver1(sc.members)                                       # late, after the second was signed
        self.assertEqual(sorted(sc.votes_for(t1)), [sc.members[0].pk])
        sc.alice.seal(header, body, unlocks)
        self.assertEqual(self.seals(sc, [t1, t2]), [t2])


if __name__ == "__main__":
    unittest.main()
