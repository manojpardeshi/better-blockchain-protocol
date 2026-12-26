"""A seal short by a conviction is repaired, and the refusal that survives that has a narrow class.

SPEC §3.6: a seal counts the votes of witnesses its holder has not convicted. A home of four (quorum 3)
with one Byzantine member (it votes for anything) can seal a payment with exactly three votes, the
Byzantine member's and two honest ones, when the third honest member never saw the request. Once the
payee learns the proof of equivocation, the seal has two counted votes of three. That used to be refused
for good (``known:seal-short-by-conviction``): the member that never bound the transition could not do so once
the authorisation had expired, and the two that did were short of the quorum. Since SPEC §5.1 step 4a the member
binds on the evidence of the short seal itself and ``Wallet.reinforce_seals`` asks it (tests/test_late_bind.py).

These tests build the mechanism for real (``Network``, ``Equivocator``), read it with the harness's own seal
view, and pin the classifier: the old residual shape is now a failing ``payment-undelivered``, and the one refusal
that cannot be repaired (the owner authorised a later generation at the member, so fewer than a quorum of
non-convicted members can carry the transition) is ``known:seal-short-no-binder``. Every deviation from its exact
shape stays a failing ``payment-undelivered``.
"""

import copy
import time
import unittest
from types import SimpleNamespace

from sigil import Network, Wallet, model
from sigil.locks import empty_unlock, sign_unlock
from sigil.witness import Rejected
from sigil.validate import InvalidDossier
from tests.adversary import Equivocator
from tests.integration.chaos.test_chaos import ChaosCase
from tests.integration.chaos.invariants import Observer, check
from tests.integration.chaos.run import SEAL_SHORT_NO_BINDER, ChaosRun, classify_undelivered


class Residual:
    """Alice pays Bob; the seal is the Byzantine member's and two honest members' votes only."""

    def __init__(self, bound_by_all_honest=False):
        self.net = Network()
        self.X = self.net.create_constellation("x", 4, byzantine={0: Equivocator})
        self.members = self.net.all_witnesses(self.X)
        self.alice, self.bob = Wallet("alice", self.net, self.X), Wallet("bob", self.net, self.X)
        usd = self.usd = self.alice.issue("USD", 100)
        self.sigil = next(h["sigil"] for h in self.alice.holdings.values())
        refs, outs = self.alice.payment_outputs(usd, 10, self.bob.address())
        header, body, self.tid = self.alice.prepare(refs, outs)
        unlocks = self.alice.authorise(header, body)
        last = self.members[3]
        if not bound_by_all_honest:       # the third honest member never saw the request
            def away(req):
                raise Rejected("away")
            last.spend = away
        self.alice.seal(header, body, unlocks)
        self.alice.finalise(header, body, unlocks)
        if not bound_by_all_honest:
            del last.spend
        self.refs = [model.ref(self.tid, 0)]
        self.byz = self.members[0]

    def conviction(self):
        """Bob learns the proof: the Byzantine member votes for another transition at the same generation."""
        seal = next(iter(self.alice.dossier.seals.values()))
        mine = next(v for v in model.votes_of_seal(seal) if v["witness"] == self.byz.pk)
        other = self.byz.forge(self.sigil, seal["gen"], "ab" * 32)
        return [mine, other]

    def view(self, kept=None):
        fake = SimpleNamespace(wallets={"alice": self.alice, "bob": self.bob}, kept=kept or {})
        return ChaosRun._seal_view(fake, "alice", "bob", self.tid)

    def owner_moves_on(self):
        """A faulty owner authorises a LATER generation at the member that never bound the transition: the member
        skips ahead, and no member can carry the first transition any more (SPEC §4 rules 1 and 2 broken)."""
        later = copy.deepcopy(self.alice.dossier.transitions[self.tid])
        header = model.header([[self.sigil, 1]], later["body"])
        tid3 = model.transition_id(header)
        u = empty_unlock(int(self.net.clock()) + 600)
        pk = next(iter(self.alice.dossier.transitions[self.tid]["unlocks"][self.sigil]["sigs"]))
        u["sigs"][pk] = sign_unlock(self.alice.keys[pk], self.sigil, tid3, u["expires"])
        p = self.alice.dossier.output(later["body"]["inputs"][0])
        self.members[3].spend({"sigil": self.sigil, "header": header, "home": p["home"], "lock": p["lock"],
                               "salt": p["salt"], "unlock": u})

    def refusal(self):
        try:
            self.bob.receive(self.alice.dossier.ancestry([self.tid]), self.refs)
        except InvalidDossier as e:
            return f"InvalidDossier: {e}"
        return None


class ResidualMechanism(unittest.TestCase):
    def test_without_the_proof_the_payment_is_accepted(self):
        sc = Residual()
        self.assertIsNone(sc.refusal())

    def test_the_seal_is_three_votes_with_the_byzantine_one_and_the_conviction_no_longer_refuses_it_for_good(self):
        sc = Residual()
        seal = next(iter(sc.alice.dossier.seals.values()))
        self.assertEqual(len(seal["votes"]), 3)
        self.assertIn(sc.byz.pk, {v["witness"] for v in seal["votes"]})
        sc.bob.note_votes(sc.conviction())
        self.assertIn(sc.byz.pk, sc.bob.policy.convicted)
        sc.net.clock.advance(10_000)   # the authorisation is past its expiry: no member can bind anything new on it
        self.assertIsNone(sc.refusal())          # was: "seal lacks a quorum of valid votes", for ever
        self.assertEqual(sc.bob.balance(sc.usd), 10)
        seal = sc.bob.dossier.seals[model.seal_key(sc.sigil, sc.tid)]
        self.assertEqual(len(seal["votes"]), 4)  # the late-bound member's vote is in it

    def test_the_member_that_never_bound_it_is_bound_afterwards(self):
        sc = Residual()
        sc.bob.note_votes(sc.conviction())
        sc.net.clock.advance(10_000)
        self.assertIsNone(sc.members[3].status(sc.sigil).get("tid"))
        d = sc.alice.dossier.ancestry([sc.tid])
        self.assertEqual(sc.bob.reinforce_seals([sc.tid], d), {model.seal_key(sc.sigil, sc.tid)})
        self.assertEqual(sc.members[3].status(sc.sigil).get("tid"), sc.tid)

    def test_the_harness_sees_no_short_seal_once_it_is_repaired(self):
        sc = Residual()
        sc.bob.note_votes(sc.conviction())
        sc.net.clock.advance(10_000)
        self.assertIsNone(sc.refusal())
        view = sc.view()
        self.assertFalse([r for r in view if isinstance(r, dict) and "short" in r], view)

    def test_a_member_that_cannot_be_asked_leaves_a_failing_entry_not_a_known_one(self):
        """The member is reachable by STATUS but refuses every SPEND: the repair cannot run, a quorum could carry the
        transition (the member is unbound at its generation), so the harness must report a plain failure."""
        sc = Residual()

        def away(req):
            raise Rejected("away")
        sc.members[3].spend = away
        sc.bob.note_votes(sc.conviction())
        sc.net.clock.advance(10_000)
        err = sc.refusal()
        self.assertIn("seal lacks a quorum of valid votes", err)
        view = sc.view()
        (row,) = [r for r in view if isinstance(r, dict) and "short" in r]
        self.assertEqual((row["valid_members"], row["convicted_among"], row["short"]["silent"]), (3, 1, 0))
        self.assertEqual(classify_undelivered(err, view), "payment-undelivered")

    def test_the_unavoidable_remainder_is_named_by_the_harness(self):
        """A faulty owner authorised a later generation at the third honest member: it can no longer vote for the
        transition, two honest members and the convicted one are all that ever did. Nothing can repair that seal."""
        sc = Residual()
        sc.owner_moves_on()
        sc.bob.note_votes(sc.conviction())
        sc.net.clock.advance(10_000)
        err = sc.refusal()
        self.assertIn("seal lacks a quorum of valid votes", err)
        self.assertEqual(sc.bob.reinforce_seals([sc.tid], sc.alice.dossier.ancestry([sc.tid])), set())
        view = sc.view()
        rows = [r for r in view if isinstance(r, dict) and "short" in r]
        self.assertEqual(len(rows), 1, view)
        self.assertEqual((rows[0]["valid_members"], rows[0]["convicted_among"], rows[0]["short"]["quorum"]), (3, 1, 3))
        self.assertEqual(classify_undelivered(err, view), SEAL_SHORT_NO_BINDER)

    def test_a_payer_that_pruned_the_payment_is_still_diagnosed_from_what_was_delivered(self):
        """``--stamps`` seed 111: the stamp client prunes a spent payment from the wallet; the diagnosis raised
        ``KeyError`` and the residual was reported as a plain ``payment-undelivered``."""
        from sigil.validate import Dossier
        sc = Residual()
        sc.owner_moves_on()
        sc.bob.note_votes(sc.conviction())
        sc.net.clock.advance(10_000)
        err = sc.refusal()
        kept = {sc.tid: sc.alice.dossier.ancestry([sc.tid])}
        sc.alice.dossier = Dossier()                     # pruned
        self.assertTrue(any(isinstance(r, str) for r in sc.view()))              # without ``kept``: the failure
        self.assertEqual(classify_undelivered(err, sc.view(kept)), SEAL_SHORT_NO_BINDER)

    def test_a_seal_whose_quorum_can_still_be_remade_is_not_the_residual(self):
        """All three honest members bound the transition: a fresh seal of three non-convicted votes exists
        (reinforcement gets it), so a refusal that persisted would be a real failure and stays reported."""
        sc = Residual(bound_by_all_honest=True)
        sc.bob.note_votes(sc.conviction())
        self.assertIsNone(sc.refusal())    # the wallet repaired the seal itself, the payment is accepted


class Classifier(unittest.TestCase):
    ERR = "InvalidDossier: seal lacks a quorum of valid votes"

    def row(self, **over):
        # Four members, quorum 3: the convicted one and two honest ones are bound; the fourth is bound elsewhere,
        # a generation on (a later authorisation of the owner), so only two non-convicted members can carry it.
        sh = {"sigil": "s", "gen": 0, "tid": "t1", "quorum": 3, "convicted": ["bbbbbb"], "silent": 0,
              "now": [["bbbbbb", 0, "t1"], ["aaaaaa", 0, "t1"], ["cccccc", 0, "t1"], ["dddddd", 1, "t3"]]}
        row = {"valid_members": 3, "convicted_among": 1, "members": 4, "short": sh}
        sh_over = over.pop("short", {})
        row.update(over)
        row["short"] = {**sh, **sh_over}
        return row

    def test_the_exact_shape(self):
        self.assertEqual(classify_undelivered(self.ERR, [self.row()]), SEAL_SHORT_NO_BINDER)
        self.assertEqual(classify_undelivered(self.ERR, [{"cid": "x", "valid_members": 3}, self.row()]),
                         SEAL_SHORT_NO_BINDER)

    def test_the_old_residual_shape_is_now_a_failure(self):
        """The member that never bound the transition is unbound at its generation: it can bind on the seal now, so
        a refusal that persisted with it present means the repair did not run or did not work."""
        old = self.row(short={"now": [["bbbbbb", 0, "t1"], ["aaaaaa", 0, "t1"], ["cccccc", 0, "t1"], ["dddddd", 0, ""]]})
        self.assertEqual(classify_undelivered(self.ERR, [old]), "payment-undelivered")

    def test_every_deviation_stays_a_failing_payment_undelivered(self):
        plain = "payment-undelivered"
        cases = {
            "another refusal": (self.ERR.replace("lacks a quorum", "is for another transition"), [self.row()]),
            "no error": (None, [self.row()]),
            "no short seal at all": (self.ERR, [{"cid": "x", "valid_members": 3, "convicted_among": 0}]),
            "no seals": (self.ERR, []),
            "too few raw votes (not a quorum before the conviction either)": (self.ERR, [self.row(valid_members=2)]),
            "nobody convicted among the votes": (self.ERR, [self.row(convicted_among=0)]),
            "still a quorum without the convicted vote (short for another reason)":
                (self.ERR, [self.row(valid_members=4)]),
            "a fresh quorum of non-convicted members is bound (reinforcement should have worked)":
                (self.ERR, [self.row(short={"now": [["aaaaaa", 0, "t1"], ["cccccc", 0, "t1"], ["eeeeee", 0, "t1"],
                                                    ["bbbbbb", 0, "t1"]]})]),
            "an unbound member could still bind it": (self.ERR, [self.row(short={"now": [
                ["bbbbbb", 0, "t1"], ["aaaaaa", 0, "t1"], ["cccccc", 0, "t1"], ["dddddd", 0, ""]]})]),
            "a member below its generation could still bind it": (self.ERR, [self.row(short={"now": [
                ["bbbbbb", 0, "t1"], ["aaaaaa", 0, "t1"], ["cccccc", 0, "t1"], ["dddddd", -1, ""]]})]),
            "a member did not answer STATUS (it might be able to vote)": (self.ERR, [self.row(short={"silent": 1})]),
            "the diagnosis does not say whether members answered": (self.ERR, [self.row(short={"silent": None})]),
            "a deep-confirmation row beside it": (self.ERR, [self.row(), {"deep": "ab", "tx": "t"}]),
            "an error string beside it": (self.ERR, [self.row(), "ValueError('x')"]),
            "one residual seal and one seal short another way": (self.ERR, [self.row(), self.row(valid_members=2)]),
        }
        for name, (err, seals) in cases.items():
            with self.subTest(name):
                self.assertEqual(classify_undelivered(err, copy.deepcopy(seals)), plain)

    def test_a_payment_with_one_unrepairable_short_seal_and_one_repairable_is_still_the_remainder(self):
        """Chaos plain seed 50 (twice): two inputs of one payment, one seal short with too few members able to carry
        it, another short but repairable (``reinforce_seals`` repairs it, in a copy). The payment stays refused for
        the first seal's sake; the old classifier called all of these failures."""
        repairable = self.row(short={"tid": "t2", "now": [["aaaaaa", 0, "t2"], ["cccccc", 0, "t2"], ["eeeeee", 0, "t2"],
                                                           ["ffffff", 0, "t2"], ["bbbbbb", 0, ""]]})
        unrepairable = self.row()
        for seals in ([repairable, unrepairable], [unrepairable, repairable]):
            self.assertEqual(classify_undelivered(self.ERR, copy.deepcopy(seals)), SEAL_SHORT_NO_BINDER)
        # but if every short seal is repairable nothing excuses the refusal, and a seal of another shape beside them still fails
        self.assertEqual(classify_undelivered(self.ERR, [repairable]), "payment-undelivered")
        self.assertEqual(classify_undelivered(self.ERR, [repairable, unrepairable, self.row(valid_members=2)]),
                         "payment-undelivered")

    def test_the_convicted_member_must_be_one_the_harness_runs_as_byzantine(self):
        """Audit of the class: a conviction of a member the harness runs honestly is an honest member that
        equivocated (an S2-type defect), not the documented remainder."""
        self.assertEqual(classify_undelivered(self.ERR, [self.row()], {"bbbbbb"}), SEAL_SHORT_NO_BINDER)
        self.assertEqual(classify_undelivered(self.ERR, [self.row()], {"bbbbbb", "ffffff"}), SEAL_SHORT_NO_BINDER)
        self.assertEqual(classify_undelivered(self.ERR, [self.row()], {"ffffff"}), "payment-undelivered")
        self.assertEqual(classify_undelivered(self.ERR, [self.row()], set()), "payment-undelivered")
        self.assertEqual(classify_undelivered(self.ERR, [self.row()]), SEAL_SHORT_NO_BINDER)   # (callers that do not know)

    def test_mutation_a_classifier_that_called_every_quorum_refusal_known_would_hide_these(self):
        """The reason for the strictness: the cases above would all vanish as ``known:`` entries."""
        loose = lambda err, seals: SEAL_SHORT_NO_BINDER if err and "lacks a quorum" in err else "payment-undelivered"  # noqa: E731
        self.assertEqual(loose(self.ERR, [self.row(valid_members=2)]), SEAL_SHORT_NO_BINDER)
        self.assertEqual(classify_undelivered(self.ERR, [self.row(valid_members=2)]), "payment-undelivered")
        self.assertEqual(classify_undelivered(self.ERR, [self.row(short={"now": [["aaaaaa", 0, "t1"]] * 3 + [["dddddd", 0, ""]]})]),
                         "payment-undelivered")


class LateBindInvariant(unittest.TestCase):
    """S6b (no honest founding member newly binds on an expired authorisation) knows the late bind of SPEC §5.1
    step 4a: a vote after the expiry is legitimate only if a request that reached that member for that binding carried a
    seal that the harness itself verifies as a valid seal of exactly that (sigil, gen, tid), constellation and version."""

    def world(self):
        sc = Residual()
        sc.bob.note_votes(sc.conviction())
        sc.net.clock.advance(10_000)
        self.assertIsNone(sc.refusal())               # the late bind happened (the away member voted after the expiry)
        obs = Observer()
        for m in sc.members:
            for v in m.status(sc.sigil)["votes"]:
                obs.add_vote(v)
        tx = sc.alice.dossier.transitions[sc.tid]
        obs.expires[(sc.sigil, sc.tid)] = tx["unlocks"][sc.sigil]["expires"]
        seal = next(x for x in sc.alice.dossier.seals.values() if x["tid"] == sc.tid)
        return sc, obs, seal

    def s6b(self, sc, obs):
        honest = {m.pk for m in sc.members[1:]}
        return [x for x in check(obs, sc.net.registry, honest=honest, clocked=honest, released=[], final_status={})
                if x["kind"] == "S6b-bound-after-expiry"]

    def test_a_late_vote_with_the_evidence_of_a_valid_seal_is_no_violation(self):
        sc, obs, seal = self.world()
        away = sc.members[3]
        obs.seal_log[(away.pk, sc.sigil, sc.tid)].append(copy.deepcopy(seal))
        self.assertEqual(self.s6b(sc, obs), [])

    def test_the_same_vote_with_no_evidence_is_a_violation(self):
        sc, obs, _ = self.world()
        found = self.s6b(sc, obs)
        self.assertEqual([x["witness"] for x in found], [sc.members[3].pk])

    def test_evidence_that_is_no_seal_of_exactly_this_binding_is_a_violation(self):
        sc, obs, seal = self.world()
        away = sc.members[3]
        for name, bad in {"short": dict(seal, votes=seal["votes"][:2]), "another tid": dict(seal, tid="ab" * 32),
                          "another generation": dict(seal, gen=1), "another version": dict(seal, version=1),
                          "another home": dict(seal, constellation="cd" * 32)}.items():
            with self.subTest(name):
                obs.seal_log[(away.pk, sc.sigil, sc.tid)][:] = [bad]
                self.assertEqual([x["witness"] for x in self.s6b(sc, obs)], [away.pk])

    def test_evidence_that_reached_another_member_does_not_excuse_this_one(self):
        sc, obs, seal = self.world()
        obs.seal_log[(sc.members[2].pk, sc.sigil, sc.tid)].append(seal)
        self.assertEqual([x["witness"] for x in self.s6b(sc, obs)], [sc.members[3].pk])


class FinalPayment(ChaosCase):
    def test_a_refused_delivery_of_the_final_payment_is_not_a_failed_final_payment(self):
        run = self.scenario()
        calls = []

        def refused(payer, payee, tid, refs):
            calls.append(tid)
            run.undelivered.append((payer.name, payee.name, tid, refs))
            run.why_undelivered[tid] = "InvalidDossier: seal lacks a quorum of valid votes"
            return False

        run._deliver = refused
        run._check_final_payments(time.monotonic())
        kinds = [x["kind"] for x in run.liveness]
        self.assertNotIn("final-payment-failed", kinds)
        self.assertEqual(len(set(calls)), run.ops["final-payment:ok"])   # one payment per wallet, none repeated
        self.assertEqual(len(set(calls)), 4)


if __name__ == "__main__":
    unittest.main()
