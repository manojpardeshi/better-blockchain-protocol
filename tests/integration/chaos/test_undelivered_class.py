"""The residual "seal lacks a quorum" has its own chaos class, with a precise detector.

SPEC §3.6: a seal counts the votes of witnesses its holder has not convicted. A home of four (quorum 3)
with one Byzantine member (it votes for anything) can seal a payment with exactly three votes, the
Byzantine member's and two honest ones, when the third honest member never saw the request. Once the
payee learns the proof of equivocation, the seal has two counted votes of three. The remedy
(``Wallet.reinforce_seals``) asks the home for a fresh seal, but the member that never bound the
transition cannot do so once the authorisation has expired and the two that did are short of the quorum.
The payment is refused for good: VERIFICATION §4c "residual".

Until now that surfaced in a chaos run as a plain ``payment-undelivered`` and so could mask a different
failure of the same name. These tests build the mechanism for real (``Network``, ``Equivocator``), read it
with the harness's own seal view, and pin the classifier: the residual is ``known:seal-short-by-conviction``,
and every deviation from its exact shape stays a failing ``payment-undelivered``.
"""

import copy
import time
import unittest
from types import SimpleNamespace

from sigil import Network, Wallet, model
from sigil.witness import Rejected
from sigil.validate import InvalidDossier
from tests.adversary import Equivocator
from tests.integration.chaos.test_chaos import ChaosCase
from tests.integration.chaos.run import SEAL_NEEDS_CONVICTED, ChaosRun, classify_undelivered


class Residual:
    """Alice pays Bob; the seal is the Byzantine member's and two honest members' votes only."""

    def __init__(self, bound_by_all_honest=False):
        self.net = Network()
        self.X = self.net.create_constellation("x", 4, byzantine={0: Equivocator})
        self.members = self.net.all_witnesses(self.X)
        self.alice, self.bob = Wallet("alice", self.net, self.X), Wallet("bob", self.net, self.X)
        usd = self.alice.issue("USD", 100)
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

    def test_the_seal_is_three_votes_with_the_byzantine_one_and_the_conviction_alone_refuses_it(self):
        sc = Residual()
        seal = next(iter(sc.alice.dossier.seals.values()))
        self.assertEqual(len(seal["votes"]), 3)
        self.assertIn(sc.byz.pk, {v["witness"] for v in seal["votes"]})
        sc.bob.note_votes(sc.conviction())
        self.assertIn(sc.byz.pk, sc.bob.policy.convicted)
        sc.net.clock.advance(10_000)   # the authorisation is past its expiry: no member can bind anything new
        err = sc.refusal()
        self.assertIn("seal lacks a quorum of valid votes", err)
        # and it stays refused: reinforcement cannot find a quorum of non-convicted members to vote
        self.assertEqual(sc.bob.reinforce_seals([sc.tid], sc.alice.dossier.ancestry([sc.tid])), set())
        self.assertIn("seal lacks a quorum of valid votes", sc.refusal())

    def test_the_harness_names_it(self):
        sc = Residual()
        sc.bob.note_votes(sc.conviction())
        sc.net.clock.advance(10_000)
        err = sc.refusal()
        view = sc.view()
        rows = [r for r in view if isinstance(r, dict) and "short" in r]
        self.assertEqual(len(rows), 1, view)
        self.assertEqual((rows[0]["valid_members"], rows[0]["convicted_among"], rows[0]["short"]["quorum"]), (3, 1, 3))
        self.assertEqual(classify_undelivered(err, view), SEAL_NEEDS_CONVICTED)

    def test_a_payer_that_pruned_the_payment_is_still_diagnosed_from_what_was_delivered(self):
        """``--stamps`` seed 111: the stamp client prunes a spent payment from the wallet; the diagnosis raised
        ``KeyError`` and the residual was reported as a plain ``payment-undelivered``."""
        from sigil.validate import Dossier
        sc = Residual()
        sc.bob.note_votes(sc.conviction())
        sc.net.clock.advance(10_000)
        err = sc.refusal()
        kept = {sc.tid: sc.alice.dossier.ancestry([sc.tid])}
        sc.alice.dossier = Dossier()                     # pruned
        self.assertTrue(any(isinstance(r, str) for r in sc.view()))              # without ``kept``: the failure
        self.assertEqual(classify_undelivered(err, sc.view(kept)), SEAL_NEEDS_CONVICTED)

    def test_a_seal_whose_quorum_can_still_be_remade_is_not_the_residual(self):
        """All three honest members bound the transition: a fresh seal of three non-convicted votes exists
        (reinforcement gets it), so a refusal that persisted would be a real failure and stays reported."""
        sc = Residual(bound_by_all_honest=True)
        sc.bob.note_votes(sc.conviction())
        self.assertIsNone(sc.refusal())    # the wallet repaired the seal itself, the payment is accepted


class Classifier(unittest.TestCase):
    ERR = "InvalidDossier: seal lacks a quorum of valid votes"

    def row(self, **over):
        sh = {"sigil": "s", "gen": 0, "tid": "t1", "quorum": 3, "convicted": ["bbbbbb"],
              "now": [["bbbbbb", 0, "t1"], ["aaaaaa", 0, "t1"], ["cccccc", 0, "t1"], ["dddddd", 0, ""]]}
        row = {"valid_members": 3, "convicted_among": 1, "members": 4, "short": sh}
        sh_over = over.pop("short", {})
        row.update(over)
        row["short"] = {**sh, **sh_over}
        return row

    def test_the_exact_shape(self):
        self.assertEqual(classify_undelivered(self.ERR, [self.row()]), SEAL_NEEDS_CONVICTED)
        self.assertEqual(classify_undelivered(self.ERR, [{"cid": "x", "valid_members": 3}, self.row()]),
                         SEAL_NEEDS_CONVICTED)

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
            "a deep-confirmation row beside it": (self.ERR, [self.row(), {"deep": "ab", "tx": "t"}]),
            "an error string beside it": (self.ERR, [self.row(), "ValueError('x')"]),
            "one residual seal and one seal short another way": (self.ERR, [self.row(), self.row(valid_members=2)]),
        }
        for name, (err, seals) in cases.items():
            with self.subTest(name):
                self.assertEqual(classify_undelivered(err, copy.deepcopy(seals)), plain)

    def test_a_payment_with_one_unrepairable_short_seal_and_one_repairable_is_still_the_residual(self):
        """Chaos plain seed 50 (twice): two inputs of one payment, one seal short with 3 of the 4 needed non-convicted
        members bound (not repairable), another short with 4 bound (``reinforce_seals`` repairs it, in a copy). The
        payment stays refused for the first seal's sake; the old classifier called all of these failures."""
        repairable = self.row(short={"tid": "t2", "now": [["aaaaaa", 0, "t2"], ["cccccc", 0, "t2"], ["eeeeee", 0, "t2"],
                                                           ["ffffff", 0, "t2"], ["bbbbbb", 0, ""]]})
        unrepairable = self.row()
        for seals in ([repairable, unrepairable], [unrepairable, repairable]):
            self.assertEqual(classify_undelivered(self.ERR, copy.deepcopy(seals)), SEAL_NEEDS_CONVICTED)
        # but if every short seal is repairable nothing excuses the refusal, and a seal of another shape beside them still fails
        self.assertEqual(classify_undelivered(self.ERR, [repairable]), "payment-undelivered")
        self.assertEqual(classify_undelivered(self.ERR, [repairable, unrepairable, self.row(valid_members=2)]),
                         "payment-undelivered")

    def test_the_convicted_member_must_be_one_the_harness_runs_as_byzantine(self):
        """Audit of the class: a conviction of a member the harness runs honestly is an honest member that
        equivocated (an S2-type defect), not the documented residual."""
        self.assertEqual(classify_undelivered(self.ERR, [self.row()], {"bbbbbb"}), SEAL_NEEDS_CONVICTED)
        self.assertEqual(classify_undelivered(self.ERR, [self.row()], {"bbbbbb", "ffffff"}), SEAL_NEEDS_CONVICTED)
        self.assertEqual(classify_undelivered(self.ERR, [self.row()], {"ffffff"}), "payment-undelivered")
        self.assertEqual(classify_undelivered(self.ERR, [self.row()], set()), "payment-undelivered")
        self.assertEqual(classify_undelivered(self.ERR, [self.row()]), SEAL_NEEDS_CONVICTED)   # (callers that do not know)

    def test_mutation_a_classifier_that_called_every_quorum_refusal_known_would_hide_these(self):
        """The reason for the strictness: the cases above would all vanish as ``known:`` entries."""
        loose = lambda err, seals: SEAL_NEEDS_CONVICTED if err and "lacks a quorum" in err else "payment-undelivered"  # noqa: E731
        self.assertEqual(loose(self.ERR, [self.row(valid_members=2)]), SEAL_NEEDS_CONVICTED)
        self.assertEqual(classify_undelivered(self.ERR, [self.row(valid_members=2)]), "payment-undelivered")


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
