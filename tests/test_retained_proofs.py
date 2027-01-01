"""The death proofs of a coin outlive its payment (issue #85, the payer's side).

A is aborted at generation 0 and some member or standby member misses the release. The next
payment B, at generation 1, seals and is final. A later handover whose signers bring A's binding
but not its release finds the coin contested between A and B. B's seal does not settle that (it
kills nothing at generation 0), so the payee cannot deep-confirm B, nor anyone a payment built on
it. Only A's death proof does, and only the owner who aborted A has it.
"""

import json
import os
import random
import tempfile
import time
import unittest
from types import SimpleNamespace
from unittest.mock import Mock, patch

from sigil import cli, model, wallet_store
from sigil.charter import Registry
from sigil.crypto import KeyPair
from sigil.succession import Standby
from sigil.swap import propose_swap
from sigil.validate import InvalidDossier
from sigil.wallet import Wallet, _Patience, find_death_proof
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
        self.alice.handed_over(b)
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

    def refused_pay(self, amount=50) -> str:
        with patch.object(Wallet, "receive", side_effect=InvalidDossier("not now")), \
                self.assertRaises(InvalidDossier):
            self.alice.pay(self.carol, self.usd, amount)
        return self.alice.completed[-1]

    def test_a_payment_the_payee_refused_can_be_handed_over_later(self):
        """``pay`` completes B, the payee refuses it, and the wallet goes on paying: the history
        stays until ``handed_over`` ends the matter, and not for good."""
        self.alice.issue("USD2", 50)
        b = self.refused_pay()
        self.alice.prune()
        self.alice = self.reload(self.alice)
        self.alice.prune()
        self.receive(self.carol, self.alice.hand_over(b, again=True), b)
        self.alice.prune()
        self.assertIn(b, self.alice.dossier.transitions, "the wallet cannot know yet that it was accepted")
        self.alice.handed_over(b)
        self.assertEqual(self.alice.completed, [])
        self.assertNotIn(b, self.alice.dossier.transitions)
        self.alice.handed_over(b)       # safe to repeat

    def test_handing_one_refused_payment_over_keeps_the_others(self):
        self.alice.issue("USD", 50)
        b1 = self.refused_pay()
        self.alice.auto_prune = False
        self.usd = self.alice.issue("USD2", 50)
        b2 = self.refused_pay()
        self.alice.handed_over(b1)
        self.assertEqual(self.alice.completed, [b2])
        self.assertIn(b1, self.alice.dossier.transitions, "auto_prune is off")
        self.alice.prune()
        self.assertNotIn(b1, self.alice.dossier.transitions)
        self.receive(self.carol, self.alice.hand_over(b2), b2)

    def test_hand_over_after_the_history_was_pruned_says_so(self):
        _a, b = self.one_member_missed_it()
        dossier = self.alice.hand_over(b)
        self.receive(self.carol, dossier, b)
        self.alice.handed_over(b)
        for again in (False, True):
            with self.assertRaisesRegex(ValueError, "pruned.*present_releases"):
                self.alice.hand_over(b, again=again)
        self.assertEqual(self.alice.present_releases(dossier, again=True), {self.s: True})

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

    def test_a_resend_before_accepting_the_completed_swap(self):
        """bob completed the swap and paid on with it. alice has not accepted it, so her proof is
        still that of a held coin, and only the file shows that the coin is spent."""
        a, t, _ = self.swap_after_an_abort()
        self.rotate()
        self.assert_contested((0, a), (1, t))
        dossier = self.bob.dossier.ancestry([t])
        self.assertIn(t, self.alice.pending)
        self.assertEqual(self.alice.present_releases(again=True), {})           # no file, no evidence
        self.assertEqual(self.alice.present_releases(self.alice.dossier, again=True), {})
        before = json.dumps(self.alice.aborted)
        self.assertEqual(self.reload(self.alice).present_releases(dossier, again=True), {self.s: True})
        self.assert_bound(t)
        self.assertEqual((json.dumps(self.alice.aborted), self.alice.retained), (before, {}))
        self.alice.accept_completed(dossier, t)
        self.assertEqual(self.alice.balance(self.eur), 50)

    def test_the_cli_resends_before_accepting_the_completed_swap(self):
        _a, t, _ = self.swap_after_an_abort()
        self.rotate()
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, "swap.json")
            with open(path, "w") as f:
                json.dump({"dossier": json.loads(self.bob.dossier.ancestry([t]).to_json()), "refs": []}, f)
            with patch.object(cli, "_load", return_value=self.alice):
                out = cli.cmd_resend(SimpleNamespace(payment=path, wallet=os.path.join(d, "alice")))
        self.assertEqual(out, {"coins": [{"sigil": self.s, "tid": t, "confirmed": True}]})

    def test_what_a_file_may_make_us_present(self):
        """Nothing at or above the consuming generation, and no proof that kills what is still
        pending for us, whatever the file claims."""
        _a, t, _ = self.swap_after_an_abort()
        own = self.alice.aborted[self.s]

        def claims(gen):
            return SimpleNamespace(transitions={"f" * 64: {"header": {"inputs": [[self.s, gen]]}}})
        self.assertEqual(self.alice.kept_proofs(claims(1))[self.s]["aborts"][0]["tid"], own["tid"])
        for gen in (0, -1, "1", None, True):
            with self.subTest(gen=gen):
                self.assertEqual(self.alice.kept_proofs(claims(gen)), {})
        dead = {"header": own["header"], "body": {"inputs": []}}
        with self.subTest("the aborted transition itself is pending (another input is not free yet)"), \
                patch.dict(self.alice.pending, {own["tid"]: dead}):
            self.assertEqual(self.alice.kept_proofs(claims(1)), {})
        other = {**own["header"], "body": "ab" * 32}
        with self.subTest("another transition the same proof kills"), \
                patch.dict(self.alice.pending, {model.transition_id(other): {**dead, "header": other}}):
            self.assertEqual(self.alice.kept_proofs(claims(1)), {})
        self.assertIn(t, self.alice.pending)


class Retention(SealedThenContested):
    """A proof is kept for good, and only of our own aborts."""

    def test_nothing_is_kept_of_an_ordinary_payment(self):
        for _ in range(5):
            self.alice.pay(self.carol, self.usd, 10)
        self.assertEqual(self.alice.retained, {})

    def test_growth_is_one_entry_per_abort_whatever_is_paid_since(self):
        """Every member took each release, and the proofs are kept all the same."""
        for gen in (1, 2, 3):
            self.bind_swap(self.members())
            self.abort_swap(gen)
        b = self.alice.pay(self.carol, self.usd, 10)
        self.assertEqual([a["gen"] for a in self.alice.retained[self.s]["aborts"]], [0, 1, 2])
        size = len(json.dumps(self.alice.retained))
        for _ in range(4):
            self.alice.pay(self.carol, self.usd, 10)
            self.carol.pay(self.alice, self.usd, 5)
        self.rotate()
        self.alice.present_releases(again=True)
        self.assertEqual(len(json.dumps(self.alice.retained)), size)
        self.assertEqual((list(self.alice.retained), self.alice.retained[self.s]["tid"]), ([self.s], b))
        self.assertEqual((self.carol.retained, self.alice.aborted), ({}, {}))

    def test_kept_after_a_resend_that_settled_it(self):
        """Settled at this version does not mean settled at the next: nothing is forgotten."""
        _a, b = self.rotated()
        self.receive(self.carol, self.alice.hand_over(b, again=True), b)
        self.alice.handed_over(b)
        self.assertEqual([a["gen"] for a in self.alice.retained[self.s]["aborts"]], [0])
        self.assertEqual(len(self.reload(self.alice).retained[self.s]["aborts"]), 1)

    def test_a_counterpartys_proof_at_the_members_is_not_ours(self):
        """Why no answer of a member is a reason to forget a proof. A Byzantine counterparty kills
        the swap in its own home and releases alice's coin with that proof. Every member has
        released it, for reasons that the next members cannot check: they do not know that
        home's charters, drop the release, and find the coin contested."""
        X, Y = self.X, self.net.create_constellation("lyra")
        self.bob.home = Y
        self.eur = self.bob.issue("EUR2", 50)
        header, body, _ = propose_swap(self.alice, self.usd, 50, self.bob, self.eur, 50)
        unlocks = {**self.alice.authorise(header, body), **self.bob.authorise(header, body)}
        self.alice.seal(header, body, unlocks, only={self.s})
        a = model.transition_id(header)
        thief = Wallet("thief", self.net, Y)
        thief.keys.update(self.bob.keys)
        thief.dossier.merge(self.bob.dossier)
        ref = next(r for r, (s, _g) in zip(body["inputs"], header["inputs"]) if s in self.bob.pledged)
        h = next(h for h in self.bob.holdings.values() if h["ref"] == ref)
        thief.holdings[model.parcel_id(ref)] = dict(h)
        o = thief.address()
        thief.transact([ref], [model.parcel(Y, self.eur, 50, o["lock"], o["salt"])])
        foreign = find_death_proof(self.net, header, a, {h["sigil"]: h["parcel"]})
        self.assertEqual(foreign["parcel"]["home"], Y)
        for w in self.members():
            self.assertEqual(w.release(self.s, foreign), 1)
        self.expire()
        self.net.down.update(w.pk for w in self.net.members[Y])     # alice finds her own proof, at X
        self.assertIn(self.s, self.alice.release_expired_pledges())
        self.net.down.clear()
        self.assertEqual(self.alice.aborted[self.s]["proof"]["parcel"]["home"], X)
        b = self.complete()

        class KnowsItsHomeOnly(Witness):
            def __init__(self, kp, registry, clock, **kw):
                own = Registry()
                own.add_chain(X, registry.chain(X))
                super().__init__(kp, own, clock, **kw)
        self.net.rotate(X, [KeyPair.generate() for _ in range(4)], witness_cls=KnowsItsHomeOnly, compact=False)
        self.assert_contested((0, a), (1, b))
        with self.assertRaisesRegex(InvalidDossier, "contested"):
            self.receive(self.carol, self.alice.dossier.ancestry([b]), b)
        self.receive(self.carol, self.alice.hand_over(b, again=True), b)
        self.assertEqual(self.carol.balance(self.usd), 50)
        self.assert_bound(b)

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

    def test_a_committee_that_missed_it_is_told_before_the_takeover(self):
        self.home(committee=True)
        with patch.object(Standby, "note_release", _lost):
            self.bind_swap(self.members())
            self.abort_swap(gen=1)
            b = self.complete()
        self.assertEqual(self.alice.present_releases(again=True), {self.s: True})
        self.assertIn(self.s, self.alice.retained)
        self.net.clock.advance(11)
        self.net.succeed(self.X, [KeyPair.generate() for _ in range(4)])
        self.assert_bound(b)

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
        """Older wallets saved the proof without the transition's header: RELEASE needs no more."""
        for lacking in ((), ("header",)):
            with self.subTest(lacking=lacking):
                self.home(committee=True)
                with patch.object(Standby, "note_release", _lost):
                    self.bind_swap(self.members())
                    self.abort_swap(gen=1)

                    def older(state):
                        for k in lacking:
                            del state["aborted"][self.s][k]
                        del state["retained"]
                    self.alice = self.reload(self.alice, older)
                    b = self.complete()
                self.net.clock.advance(11)
                self.net.succeed(self.X, [KeyPair.generate() for _ in range(4)])
                self.receive(self.carol, self.alice.hand_over(b), b, deep=None)
                self.assert_bound(b)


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

    def slowly(self, *processes, seconds=19.9):
        """Each call at ``processes`` takes ``seconds`` on a fake clock, which is returned; a reply
        may take 20 s over HTTP (4 timeouts of 5 s)."""
        now = [0.0]

        def slow(real):
            def call(*args):
                now[0] += seconds
                return real(*args)
            return call
        patches = [patch.object(time, "monotonic", lambda: now[0])]
        for p in processes:
            patches += [patch.object(p, name, slow(getattr(p, name)))
                        for name in ("status", "release", "note_release") if hasattr(p, name)]
            patches.append(patch.object(p, "gossip", slow(lambda _chains: None), create=True))
        for p in patches:
            p.start()
            self.addCleanup(p.stop)
        return now

    def many_coins(self, n=20):
        e = self.alice.retained[self.s]
        self.alice.retained.update({f"{i:064x}": dict(e) for i in range(n)})

    def test_slow_processes_bound_the_time_of_a_resend(self):
        """One slow member and one slow standby member: the budget and one exchange for each, for
        any number of coins, and the others are told everything."""
        _a, b = self.taken_over()
        self.many_coins()
        now = self.slowly(self.members()[0], self.net.committee(self.X)[0])
        out = self.alice.present_releases(again=True)
        self.assertGreater(now[0], 0)
        self.assertLessEqual(now[0], 2 * (10 + 20))
        self.assertTrue(out[self.s])
        self.assertEqual([w.records[self.s].tid for w in self.members()[1:]], [b] * 3)

    def test_slow_members_get_further_with_every_call(self):
        """All are slow, so one call cannot finish: coins not confirmed yet go first next time."""
        _a, b = self.rotated()
        self.many_coins(3)
        real = self.alice.retained[self.s]
        self.alice.retained = {**{k: {**v, "checked": 1} for k, v in self.alice.retained.items()}, self.s: real}
        self.slowly(*self.members(), seconds=4.0)
        calls = 0
        while real["checked"] < 1 and calls < 5:
            self.alice.present_releases(again=True)
            calls += 1
        self.assertEqual(calls, 2)
        self.assert_bound(b)

    def aborted_twice(self) -> str:
        """A new committee's home where the coin is contested between two aborts and B."""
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
        return b

    def test_slow_members_get_every_proof_of_a_coin_in_time(self):
        """With 4 s for an exchange one call gets one proof to a member (STATUS, gossip, RELEASE),
        and with 2.6 s two only if the charters are sent once."""
        for seconds, limit in ((2.6, 1), (4.0, 10), (4.9, 10)):
            with self.subTest(seconds=seconds), patch.object(_Patience, "rng", random.Random(1)):
                b = self.aborted_twice()
                self.slowly(*self.members(), seconds=seconds)
                calls = 0
                while any(w.records[self.s].tid != b for w in self.members()) and calls < limit:
                    self.alice.present_releases(again=True)
                    calls += 1
                self.assertEqual({w.records[self.s].tid for w in self.members()}, {b})
                self.doCleanups()

    def test_charters_lost_on_the_way_are_sent_with_the_next_proof(self):
        """A member refuses a proof citing charters it was never given, so a lost gossip must not
        count as done for the coin's other proofs."""
        for replies, sent in (([None], 1), ([Rejected("lost"), None], 2)):
            with self.subTest(sent=sent):
                self.aborted_twice()
                with patch.object(self.members()[0], "gossip", create=True, side_effect=replies) as gossip:
                    self.alice.present_releases(again=True)
                self.assertEqual(gossip.call_count, sent)

    def test_a_slow_member_gets_to_every_coin_in_time(self):
        """The others confirmed every coin, so none is first for that reason."""
        _a, b = self.rotated()
        self.many_coins(10)
        bad = self.members()[0]
        self.slowly(bad, seconds=4.0)
        self.alice.retained = {s: {**e, "checked": 1} for s, e in sorted(self.alice.retained.items())}
        last = {f"{i:064x}" for i in range(10)}
        self.assertEqual(max(last | {self.s}), self.s)
        with patch.object(_Patience, "rng", random.Random(1)):
            for _ in range(60):
                self.alice.present_releases(again=True)
        self.assertEqual(bad.records[self.s].tid, b)

    def test_a_dead_entry_does_not_silence_the_member_whose_key_it_shows(self):
        for kind, home in (("member", self.rotated), ("standby", self.committee_to_tell)):
            with self.subTest(kind):
                home()
                listed = (self.net.members if kind == "member" else self.net.committees)[self.X]
                live = listed[0]
                listed.insert(0, Mock(pk=live.pk, status=_lost))
                self.alice.present_releases(again=True)
                if kind == "member":
                    self.assertNotEqual(live.records[self.s].tid, CONTESTED)
                else:
                    self.assertTrue(any(e["kind"] == "release" for e in live.mirror[self.s]))

    def committee_to_tell(self):
        self.home(committee=True)
        with patch.object(Standby, "note_release", _lost):
            self.bind_swap(self.members())
            self.abort_swap(gen=1)
            self.complete()

    def test_a_slow_member_bounds_the_time_deep_confirm_presents_proofs(self):
        """The coin came back to alice, whose deep confirmation presents her own proof. Asking the
        slow member STATUS is the confirmation's own cost, as it was; presenting is bounded."""
        _a, b = self.rotated()
        bad = self.members()[0]
        now, real = self.slowly(bad), Wallet._release_at
        spent = []

        def release_at(wallet, w, *args):
            began = now[0]
            real(wallet, w, *args)
            if w is bad:
                spent.append(now[0] - began)
        with patch.object(Wallet, "_release_at", release_at):
            self.alice.deep_confirm(self.alice.dossier, [b])
        self.assertEqual(spent, [19.9], "one exchange was running when the budget ran out")
        self.assertEqual([w.records[self.s].tid for w in self.members()[1:]], [b] * 3)


if __name__ == "__main__":
    unittest.main()
