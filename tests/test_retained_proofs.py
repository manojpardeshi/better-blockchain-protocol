"""The death proofs of a coin outlive its payment (issue #85, the payer's side).

A is aborted at generation 0 and some member or standby member misses the release. The next
payment B, at generation 1, seals and is final. A later handover whose signers bring A's binding
but not its release finds the coin contested between A and B. B's seal does not settle that (it
kills nothing at generation 0), so the payee cannot deep-confirm B, nor anyone a payment built on
it. Only A's death proof does, and only the owner who aborted A has it.
"""

import json
import os
import tempfile
import time
import unittest
from unittest.mock import patch

from sigil import model, wallet_store
from sigil.crypto import KeyPair
from sigil.succession import Standby
from sigil.swap import propose_swap
from sigil.validate import InvalidDossier
from sigil.wallet import Wallet
from sigil.witness import CONTESTED, Rejected, Witness
from tests.test_contested_recovery import AbortedCoin, _lost


class SealedThenContested(AbortedCoin):
    """Fixtures: B is final, and then the home hands over without A's release."""

    def setUp(self):
        self.home(committee=False)

    def members(self):
        return self.net.witnesses(self.X)

    def complete(self, amount=50) -> str:
        """alice's payment to carol, sealed and final but not received yet."""
        a = self.carol.address()
        refs, outs = self.alice.payment_outputs(self.usd, amount, a)
        self.assertEqual(self.coin()["gen"], 1)
        tid = self.alice.transact(refs, outs)
        self.alice.completed.append(tid)  # not handed over yet, as the CLI records it
        return tid

    def one_member_missed_it(self, amount=50) -> tuple:
        """Only one member bound A, and it is offline across the abort and the payment."""
        ws = self.members()
        a = self.bind_swap(ws[:1])
        self.net.down.add(ws[0].pk)
        self.abort_swap(gen=1)
        b = self.complete(amount)
        self.net.down.clear()
        return a, b

    def rotate(self):
        self.net.rotate(self.X, [KeyPair.generate() for _ in range(4)])

    def rotated(self, amount=50) -> tuple:
        a, b = self.one_member_missed_it(amount)
        self.rotate()
        self.assert_contested((0, a), (1, b))
        return a, b

    def taken_over(self, between=lambda: None) -> tuple:
        """The committee missed A's release, at the abort and again at the payment."""
        self.home(committee=True)
        with patch.object(Standby, "note_release", _lost):
            a = self.bind_swap(self.members())
            self.abort_swap(gen=1)
            b = self.complete()
        between()
        self.net.clock.advance(11)
        self.net.succeed(self.X, [KeyPair.generate() for _ in range(4)], successor={"n": 4, "dead_man": 10})
        self.assert_contested((0, a), (1, b))
        return a, b

    def receive(self, payee, dossier, tid, deep=True):
        payee.receive(dossier, [model.ref(tid, 0)], deep=deep)

    def assert_bound(self, tid):
        for w in self.members():
            self.assertEqual((w.records[self.s].gen, w.records[self.s].tid), (1, tid))

    def reload(self, wallet, edit=None) -> Wallet:
        with tempfile.TemporaryDirectory() as d:
            wallet_store.save(wallet, d)
            if edit:
                path = os.path.join(d, wallet_store.STATE)
                with open(path) as f:
                    state = json.load(f)
                edit(state)
                with open(path, "w") as f:
                    json.dump(state, f)
            return wallet_store.load(d, self.net)


class Resend(SealedThenContested):
    def test_after_a_rotation_without_a_committee(self):
        _a, b = self.rotated()
        with self.assertRaisesRegex(InvalidDossier, "deep confirmation failed"):
            self.receive(self.carol, self.alice.dossier.ancestry([b]), b)
        self.receive(self.carol, self.alice.hand_over(b, again=True), b)
        self.assertEqual(self.carol.balance(self.usd), 50)
        self.assert_bound(b)

    def test_after_a_takeover_with_a_committee(self):
        _a, b = self.taken_over()
        with self.assertRaisesRegex(InvalidDossier, "deep confirmation failed"):
            self.receive(self.carol, self.alice.dossier.ancestry([b]), b, deep=None)  # the default after a takeover
        self.receive(self.carol, self.alice.hand_over(b, again=True), b, deep=None)
        self.assertEqual(self.carol.balance(self.usd), 50)
        self.assert_bound(b)
        # The new committee has the release as well, so the next takeover is clean without alice.
        self.net.clock.advance(11)
        self.net.succeed(self.X, [KeyPair.generate() for _ in range(4)])
        self.assert_bound(b)

    def test_after_a_reload_between_completion_and_resend(self):
        _a, b = self.one_member_missed_it()
        self.alice = self.reload(self.alice)
        self.rotate()
        self.alice = self.reload(self.alice)
        self.receive(self.carol, self.alice.hand_over(b), b)
        self.assertEqual(self.carol.balance(self.usd), 50)

    def test_the_payers_next_payment_from_the_change(self):
        """Public API only: bob is paid from B's change, so his deep confirmation covers B."""
        _a, b = self.rotated(amount=20)
        self.bob.deep_threshold = 1
        self.alice.pay(self.bob, self.usd, 10)
        self.assertEqual(self.bob.balance(self.usd), 10)
        self.assert_bound(b)

    def test_a_payment_the_payee_built_on_the_stuck_coin(self):
        """carol took B before the handover and pays dave after it. Only alice can help: carol
        gives her the payment file, after both alice's wallet and her history have moved on."""
        _a, b = self.one_member_missed_it()
        self.receive(self.carol, self.alice.hand_over(b), b)
        self.alice.completed.remove(b)
        self.alice.prune()
        self.assertNotIn(b, self.alice.dossier.transitions)
        self.rotate()
        dave = Wallet("dave", self.net, self.X)
        c = self.carol.transact(*self.carol.payment_outputs(self.usd, 50, dave.address()))
        dossier = self.carol.hand_over(c, again=True)
        with self.assertRaisesRegex(InvalidDossier, "contested: the owner who spent it"):
            self.receive(dave, dossier, c)
        self.assertEqual(self.carol.present_releases(dossier, again=True), {})
        self.assertEqual(self.reload(self.alice).present_releases(dossier, again=True), {self.s: True})
        self.receive(dave, dossier, c)
        self.assertEqual(dave.balance(self.usd), 50)

    def test_every_earlier_abort_is_kept(self):
        self.home(committee=True)
        with patch.object(Standby, "note_release", _lost):
            a0 = self.bind_swap(self.members())
            self.abort_swap(gen=1)
            a1 = self.bind_swap(self.members())
            self.abort_swap(gen=2)
            b = self.alice.transact(*self.alice.payment_outputs(self.usd, 50, self.carol.address()))
        self.net.clock.advance(11)
        self.net.succeed(self.X, [KeyPair.generate() for _ in range(4)])
        self.assert_contested((0, a0), (1, a1), (2, b))
        self.receive(self.carol, self.alice.hand_over(b), b)

    def test_a_payment_the_payee_refused_can_be_handed_over_later(self):
        """``pay`` completes B, the payee refuses it, and the wallet goes on paying: the history
        must still be there to hand over again."""
        self.alice.issue("USD2", 50)
        with patch.object(Wallet, "receive", side_effect=InvalidDossier("not now")), \
                self.assertRaises(InvalidDossier):
            self.alice.pay(self.carol, self.usd, 50)
        (b,) = self.alice.completed
        self.alice.prune()
        self.receive(self.carol, self.alice.hand_over(b, again=True), b)

    def test_our_own_coin_coming_back_to_us(self):
        """alice receives a payment built on B: her deep confirmation uses her own proof."""
        _a, b = self.one_member_missed_it()
        self.receive(self.carol, self.alice.hand_over(b), b)
        self.rotate()
        c = self.carol.transact(*self.carol.payment_outputs(self.usd, 50, self.alice.address()))
        self.receive(self.alice, self.carol.hand_over(c), c)
        self.assertEqual(self.alice.balance(self.usd), 50)


class MultiParty(SealedThenContested):
    def swap_after_an_abort(self):
        """alice's coin, aborted once and missed by one member, goes into a completed swap."""
        ws = self.members()
        a = self.bind_swap(ws[:1])
        self.net.down.add(ws[0].pk)
        self.abort_swap(gen=1)
        # The release freed bob's input of the first swap too, or his pledge does.
        self.bob.release_expired_pledges()
        header, body, _ = propose_swap(self.alice, self.usd, 50, self.bob, self.eur, 50)
        unlocks = {**self.alice.authorise(header, body, release_kill=True),
                   **self.bob.authorise(header, body, release_kill=True)}
        self.bob.seal(header, body, unlocks)
        t = self.bob.finalise(header, body, unlocks)
        self.net.down.clear()
        return a, t, (header, body, unlocks)

    def test_each_party_keeps_the_proofs_of_its_own_coins(self):
        _a, t, tx = self.swap_after_an_abort()
        self.assertNotIn(self.s, self.bob.retained)
        for seal in self.bob.dossier.ancestry([t]).seals.values():
            self.alice.dossier.add_seal(seal)
        self.alice.finalise(*tx)
        self.assertEqual(self.alice.retained[self.s]["tid"], t)
        self.assertNotIn(self.s, self.alice.aborted)

    def test_a_swap_completed_by_the_other_party_after_a_handover(self):
        """``accept_completed`` deep-confirms our own input, whose proof is still that of a held coin."""
        a, t, _ = self.swap_after_an_abort()
        self.rotate()
        self.assert_contested((0, a), (1, t))
        self.alice.deep_threshold = 1
        self.alice.accept_completed(self.bob.dossier, t)
        self.assertEqual(self.alice.balance(self.eur), 50)
        self.assertEqual(self.alice.retained[self.s]["tid"], t)


class Retention(SealedThenContested):
    """What is kept, and what shows that it is not needed any more."""

    def test_nothing_is_kept_of_an_ordinary_payment(self):
        self.alice.pay(self.carol, self.usd, 50)
        self.assertEqual(self.alice.retained, {})

    def test_dropped_on_completion_once_every_later_version_must_inherit_the_release(self):
        for committee in (False, True):
            with self.subTest(committee=committee):
                self.home(committee)
                a = self.bind_swap(self.members())
                lagging = self.members()[0]
                with patch.object(lagging, "release", _lost):
                    self.abort_swap(gen=1)
                self.assertTrue(self.alice.aborted[self.s]["durable"])
                b = self.complete()
                self.assertEqual(self.alice.retained, {})
                # The worst later handover: the signers are as few as allowed, with the lagging one.
                self.net.down.add(self.members()[1].pk)
                self.rotate()
                self.net.down.clear()
                self.assert_bound(b)
                self.assertNotEqual(a, b)

    def test_kept_while_fewer_than_a_quorum_hold_the_release(self):
        """A member bound to B says nothing about A: it may never have seen it."""
        ws = self.members()
        a = self.bind_swap(ws[:2])
        self.abort_swap(gen=1)
        self.assertEqual(sorted(self.alice.aborted[self.s]["held"]["members"]), sorted(w.pk for w in ws[:2]))
        b = self.complete()
        self.assertEqual({w.records[self.s].tid for w in ws}, {b})
        self.assertEqual(self.alice.present_releases(again=True), {self.s: True})
        self.assertIn(self.s, self.alice.retained)
        # Why: a Byzantine member that was sent A hands it over next to two that never saw it.
        auth = next(e for e in ws[0].records[self.s].log if e["kind"] == "bind")
        real = ws[0].freeze

        def without_the_release(*args):
            sig, snap = real(*args)
            return sig, {**snap, self.s: [auth]}
        self.net.down.add(ws[1].pk)
        with patch.object(ws[0], "freeze", without_the_release):
            self.net.rotate(self.X, [KeyPair.generate() for _ in range(4)], compact=False)
        self.net.down.clear()
        self.assert_contested((0, a), (1, b))
        self.receive(self.carol, self.alice.hand_over(b), b)

    def test_a_settled_record_is_no_reason_to_drop(self):
        """Every member holds B settled, yet the committee's logs still make it contested."""
        def settled():
            self.assertEqual({w.records[self.s].settled for w in self.members()}, {1})
            self.assertEqual(self.alice.present_releases(), {})      # nothing changed: nothing to ask
            self.assertIn(self.s, self.alice.retained)
        _a, b = self.taken_over(between=settled)
        self.receive(self.carol, self.alice.hand_over(b), b)

    def test_a_checkpoint_makes_the_aborted_binding_irrelevant(self):
        """...but a holder cannot see it: STATUS and RELEASE answer as for a settled record."""
        self.home(committee=True)
        with patch.object(Standby, "note_release", _lost):
            self.bind_swap(self.members())
            self.abort_swap(gen=1)
            b = self.complete()
        self.net.rotate(self.X, [KeyPair.generate() for _ in range(4)], successor={"n": 4, "dead_man": 10})
        self.assertEqual({w.records[self.s].settled for w in self.members()}, {2})
        self.net.clock.advance(11)
        self.net.succeed(self.X, [KeyPair.generate() for _ in range(4)])
        self.assert_bound(b)
        self.assertEqual(self.alice.present_releases(again=True), {self.s: True})

    def test_told_standby_members_complete_the_quorum(self):
        """The members all released A but the committee missed it: telling it later is enough, and
        then the proof goes."""
        self.home(committee=True)
        with patch.object(Standby, "note_release", _lost):
            self.bind_swap(self.members())
            self.abort_swap(gen=1)
            b = self.complete()
        self.assertIn(self.s, self.alice.retained)
        self.assertEqual(self.alice.present_releases(again=True), {self.s: True})
        self.assertEqual(self.alice.retained, {})
        self.net.clock.advance(11)
        self.net.succeed(self.X, [KeyPair.generate() for _ in range(4)])
        self.assert_bound(b)

    def test_evidence_of_another_home_is_kept(self):
        """An adopter that does not know that home's charters drops the release it cannot verify."""
        Y = self.net.create_constellation("lyra")
        self.bob.home = Y
        self.eur = self.bob.issue("EUR2", 50)
        header, body, _ = propose_swap(self.alice, self.usd, 50, self.bob, self.eur, 50)
        unlocks = {**self.alice.authorise(header, body), **self.bob.authorise(header, body)}
        self.alice.seal(header, body, unlocks, only={self.s})
        # bob's input is spent elsewhere: that seal, from bob's home, is the death proof.
        thief = Wallet("thief", self.net, Y)
        thief.keys.update(self.bob.keys)
        thief.dossier.merge(self.bob.dossier)
        ref = next(r for r, (s, _g) in zip(body["inputs"], header["inputs"]) if s in self.bob.pledged)
        h = next(h for h in self.bob.holdings.values() if h["ref"] == ref)
        thief.holdings[model.parcel_id(ref)] = dict(h)
        o = thief.address()
        thief.transact([ref], [model.parcel(Y, self.eur, 50, o["lock"], o["salt"])])
        self.alice.abort(header)
        self.assertEqual(self.alice.aborted[self.s]["proof"]["parcel"]["home"], Y)
        self.assertEqual(len(self.alice.aborted[self.s]["held"]["members"]), 4)
        self.complete()
        self.assertIn(self.s, self.alice.retained)
        self.assertIn(Y, self.reload(self.alice).dossier.charters)   # to show the evidence after a restart

    def test_what_shows_that_a_member_holds_the_release(self):
        """Its own vote for A at this version, and a record past A. An accepted RELEASE shows less:
        one proof can kill several transitions, and it may have been another one."""
        ws = self.members()
        a = self.bind_swap(ws[:1])
        bound = ws[0].status(self.s)
        self.abort_swap(gen=1)
        st, pk = ws[0].status(self.s), ws[0].pk
        entry = {k: v for k, v in self.alice.aborted[self.s].items() if k not in ("earlier", "held")}
        self.assertEqual(entry["tid"], a)
        vote = st["votes"][0]
        for name, no in {
            "still bound to it": bound,
            "contested": {**st, "tid": CONTESTED},
            "never voted for it": {**st, "votes": []},
            "voted for another": {**st, "votes": [{**vote, "tid": "f" * 64}]},
            "voted at an earlier version": {**st, "votes": [{**vote, "version": -1}]},
            "another version": {**st, "version": 1, "votes": [{**vote, "version": 1}]},
            "another member's vote": {**st, "votes": [{**vote, "witness": ws[1].pk}]},
        }.items():
            with self.subTest(name):
                self.alice._note_released(entry, self.X, pk, no)
                self.assertNotIn("held", entry)
        self.alice._note_released(entry, self.X, pk, st)
        self.assertEqual(entry["held"], {"version": 0, "members": [pk], "standby": []})

    def test_members_of_different_versions_do_not_add_up(self):
        self.bind_swap(self.members()[:2])
        self.abort_swap(gen=1)
        entry = self.alice.aborted[self.s]
        self.assertEqual(len(entry["held"]["members"]), 2)
        self.rotate()
        pk = self.members()[0].pk
        self.alice._note_held(entry, self.X, "members", pk, 0)
        self.assertEqual(len(entry["held"]["members"]), 2)
        self.alice._note_held(entry, self.X, "members", pk, 1)
        self.assertEqual(entry["held"], {"version": 1, "members": [pk], "standby": []})

    def test_presenting_again_and_again_stores_nothing_more(self):
        _a, _b = self.one_member_missed_it()
        size = None
        for _ in range(4):
            self.rotate()
            for _ in range(2):
                self.assertEqual(self.alice.present_releases(again=True), {self.s: True})
                now = len(json.dumps(self.alice.retained))
                self.assertLessEqual(now, size or now)
                size = now
        self.assertEqual(len(self.alice.retained[self.s]["aborts"]), 1)

    def test_old_wallet_files_load(self):
        """Files without ``retained``, and aborts saved without what was added since."""
        _a, b = self.rotated()

        def older(state):
            del state["retained"]
            state["aborted"]["ab" * 32] = {"gen": 0, "tid": "cd" * 32}
        old = self.reload(self.alice, older)
        self.assertEqual(old.retained, {})
        self.assertEqual(old.present_releases(again=True), {})
        self.assertIn("ab" * 32, old.aborted)
        with self.assertRaises(InvalidDossier):       # finalised by an older wallet: its proof is gone
            self.receive(self.carol, old.hand_over(b, again=True), b)

    def test_an_abort_saved_by_an_older_wallet_is_kept_on_completion(self):
        ws = self.members()
        self.bind_swap(ws[:1])
        self.net.down.add(ws[0].pk)
        self.abort_swap(gen=1)

        def older(state):
            for k in ("held", "durable"):
                state["aborted"][self.s].pop(k, None)
            del state["retained"]
        self.alice = self.reload(self.alice, older)
        b = self.complete()
        self.net.down.clear()
        self.rotate()
        self.receive(self.carol, self.alice.hand_over(b), b)


class Traffic(SealedThenContested):
    def counting(self):
        calls, real = [], Witness.status

        def status(w, sigil):
            calls.append(w.pk)
            return real(w, sigil)
        return calls, patch.object(Witness, "status", status)

    def test_a_coin_is_asked_about_once_per_version(self):
        _a, b = self.one_member_missed_it()
        calls, count = self.counting()
        with count:
            self.alice.hand_over(b)
            self.assertEqual(calls, [], "no handover since B sealed: nothing can be contested")
            self.rotate()
            self.alice.hand_over(b)
            self.assertEqual(len(set(calls)), 4)
            del calls[:]
            self.alice.hand_over(b)
            self.assertEqual(calls, [])
            self.alice.hand_over(b, again=True)
            self.assertEqual(len(calls), 4)

    def test_asked_again_while_no_quorum_confirmed(self):
        _a, b = self.rotated()
        down = [w.pk for w in self.members()[:2]]
        self.net.down.update(down)
        self.assertEqual(self.alice.present_releases(), {self.s: True})    # two of four vouch: more than f
        self.net.down.clear()
        self.assertEqual(self.alice.present_releases(), {self.s: True})
        self.assert_bound(b)
        self.assertEqual(self.alice.present_releases(), {})

    def test_offline_it_does_nothing(self):
        from sigil.network import Network
        _a, b = self.rotated()
        before = json.dumps(self.alice.retained)
        self.alice.network = Network()
        self.assertEqual(self.alice.present_releases(again=True), {})
        self.assertEqual(json.dumps(self.alice.retained), before)
        self.assertIn(b, self.alice.hand_over(b).transitions)


class Faults(SealedThenContested):
    """One bad member (f = 1) cannot make a resend fail, raise or hang."""

    def check(self, **behaviour):
        _a, b = self.rotated()
        bad = self.members()[0]
        with patch.multiple(bad, **behaviour):
            self.receive(self.carol, self.alice.hand_over(b, again=True), b)
        self.assertEqual(self.carol.balance(self.usd), 50)

    def test_silent(self):
        self.check(status=_lost, release=_lost)

    def test_refuses_the_proof(self):
        self.check(release=_lost)

    def test_claims_to_be_contested_for_ever(self):
        real = self.net.members[self.X][0].status
        self.check(release=lambda *_a: 2, status=lambda s: {**real(s), "gen": 9, "tid": CONTESTED, "version": 1})

    def test_claims_the_payment_is_bound_without_taking_the_release(self):
        """It vouches falsely; the coin stays kept and the honest members are still told."""
        _a, b = self.rotated()
        bad = self.members()[0]
        lie = {"gen": 1, "tid": b, "votes": [], "version": 1, "frozen": False}
        with patch.multiple(bad, status=lambda _s: dict(lie)):
            self.alice.present_releases()
        self.assertIn(self.s, self.alice.retained)
        self.assertEqual([w.records[self.s].tid for w in self.members()[1:]], [b] * 3)

    def test_a_silent_member_is_tried_once_for_all_coins(self):
        _a, b = self.rotated()
        e = self.alice.retained[self.s]
        self.alice.retained.update({f"{i:064x}": dict(e) for i in range(5)})
        bad, calls = self.members()[0], []

        def silent(sigil):
            calls.append(sigil)
            raise Rejected("timed out")
        with patch.multiple(bad, status=silent):
            self.alice.present_releases(again=True)
        self.assertEqual(len(calls), 1)

    def test_a_slow_member_has_a_budget_for_the_whole_call(self):
        self.rotated()
        e = self.alice.retained[self.s]
        self.alice.retained.update({f"{i:064x}": dict(e) for i in range(20)})
        bad, calls = self.members()[0], []
        real, now = bad.status, [0.0]

        def slow(sigil):
            calls.append(sigil)
            now[0] += 19.0     # within one reply's deadline (4 timeouts of 5 s)
            return real(sigil)
        with patch.multiple(bad, status=slow), patch.object(time, "monotonic", lambda: now[0]):
            self.alice.present_releases(again=True)
        self.assertLessEqual(len(calls), 2)


if __name__ == "__main__":
    unittest.main()
