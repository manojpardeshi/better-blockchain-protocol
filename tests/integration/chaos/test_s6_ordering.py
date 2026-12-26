"""S6 (release despite a vote) is decided by event order, not by the one-second wall clock.

``ReleasedPledge`` events from the wallet and every proxied exchange (request arrival and reply end)
share one sequence (``Observer.mark``). These tests feed hand-built timelines to ``invariants.check``
(no processes), then one real-process mutant wallet, and test that a safety finding keeps its evidence.
"""

import json
import os
import shutil
import tempfile
import unittest
from unittest.mock import patch

from sigil import model
from sigil.charter import Registry
from sigil.crypto import KeyPair

from . import invariants
from .run import ChaosRun, Config, rust_available
from .test_chaos import ChaosCase, kinds_of

SIGIL, GEN, SKEW, OLD_EXP, NEW_EXP = "sig(coin)", 3, 3, 1000, 1700
HEADER = {"inputs": [[SIGIL, GEN]], "body": "b"}
TID = model.transition_id(HEADER)


class Timeline:
    """One witness, one coin, one pledge: events are appended in order, each taking the next sequence number."""

    def __init__(self):
        self.kp = KeyPair.generate()
        self.obs = invariants.Observer()
        self.obs.pk_of["w0"] = self.kp.pk
        self.released = None

    def vote(self, time: int) -> dict:
        v = {"constellation": "c", "version": 0, "witness": self.kp.pk, "sigil": SIGIL, "gen": GEN, "tid": TID,
             "time": time}
        v["sig"] = self.kp.sign("vote", model.vote_payload(v))
        return v

    def status(self, votes=()) -> int:
        t = self.obs.mark()
        self.obs.record("w0", "status", {"sigil": SIGIL}, 200,
                        {"ok": {"gen": GEN, "tid": None, "votes": list(votes)}}, t)
        return t

    def spend(self, expires: int, vote: dict | None, status=200) -> int:
        t = self.obs.mark()
        req = {"request": {"sigil": SIGIL, "header": HEADER, "unlock": {"expires": expires}}}
        self.obs.record("w0", "spend", req, status, None if vote is None else {"ok": vote}, t)
        return t

    def release(self, sweep_clock: int, release_clock: int) -> invariants.ReleasedPledge:
        began = self.obs.mark()
        self.status()                      # the wallet's own sweep reads the witness: no vote
        ended = self.obs.mark()
        self.released = invariants.ReleasedPledge(SIGIL, GEN, TID, 0, began, ended, sweep_clock, release_clock,
                                                  SKEW, expires=OLD_EXP)
        return self.released

    def renew(self, clock: int) -> None:
        self.released.reauthorised_order = self.obs.mark()
        self.released.reauthorised_clock = clock

    def check(self, **kw):
        uncertain: list = []
        found = invariants.check(self.obs, Registry(), honest={self.kp.pk}, clocked={self.kp.pk},
                                 released=[self.released], final_status={}, uncertain=uncertain, **kw)
        return found, uncertain


class OrderedS6(unittest.TestCase):
    # The signed times below sit inside the clock margins (released +/- skew + 1), where the old
    # one-second rules could only say "uncertain".
    REL_CLOCK = OLD_EXP + SKEW + 1          # the wallet released as soon as it was allowed

    def test_mutation_vote_after_release_without_renewal_is_a_violation(self):
        t = Timeline()
        t.release(self.REL_CLOCK, self.REL_CLOCK)
        t.spend(OLD_EXP, t.vote(OLD_EXP + 1))       # the released authorisation still produced a vote
        found, uncertain = t.check()
        self.assertEqual(kinds_of(found), {"S6-vote-after-pledge-release"})
        self.assertEqual(found[0]["ordering"], "sequence")
        self.assertEqual(uncertain, [])

    def test_mutation_vote_before_the_sweep_is_a_violation(self):
        t = Timeline()
        t.spend(OLD_EXP, t.vote(OLD_EXP - 5))
        t.release(self.REL_CLOCK, self.REL_CLOCK)      # released although the vote was already out
        found, uncertain = t.check()
        self.assertEqual(kinds_of(found), {"S6-release-despite-prior-vote"})
        self.assertEqual(uncertain, [])

    def test_mutation_renewal_that_never_reached_the_witness_does_not_excuse_a_vote(self):
        t = Timeline()
        t.release(self.REL_CLOCK, self.REL_CLOCK)
        t.renew(self.REL_CLOCK + 1)
        t.spend(OLD_EXP, t.vote(OLD_EXP + 1))       # only the old authorisation reached it
        found, uncertain = t.check()
        self.assertEqual(kinds_of(found), {"S6-vote-after-pledge-release"})
        self.assertEqual(uncertain, [])

    def test_control_a_legitimate_later_vote_is_neither_violation_nor_uncertain(self):
        t = Timeline()
        t.release(self.REL_CLOCK, self.REL_CLOCK)
        t.renew(self.REL_CLOCK + 1)
        t.spend(NEW_EXP, t.vote(self.REL_CLOCK + 1))   # signed within one second of the renewal
        found, uncertain = t.check()
        self.assertEqual((found, uncertain), ([], []))

    def test_control_the_renewed_vote_first_shown_by_a_later_status_is_attributed_too(self):
        """The reply of the renewed request was lost; a STATUS later shows the vote."""
        t = Timeline()
        t.release(self.REL_CLOCK, self.REL_CLOCK)
        t.renew(self.REL_CLOCK + 1)
        t.spend(NEW_EXP, None, status=200)             # answered, but the reply carried no vote the proxy saw
        t.status([t.vote(self.REL_CLOCK + 1)])
        found, uncertain = t.check()
        self.assertEqual((found, uncertain), ([], []))

    def test_a_vote_signed_before_the_renewal_existed_is_a_violation_whatever_carried_it(self):
        t = Timeline()
        t.release(self.REL_CLOCK, self.REL_CLOCK)
        t.renew(self.REL_CLOCK + 50)
        t.spend(NEW_EXP, t.vote(self.REL_CLOCK))       # earlier than renewal - skew - 1
        found, _ = t.check()
        self.assertEqual(kinds_of(found), {"S6-vote-after-pledge-release"})

    def test_an_order_that_cannot_be_shown_is_still_reported_not_passed(self):
        t = Timeline()
        t.release(self.REL_CLOCK, self.REL_CLOCK)
        t.renew(self.REL_CLOCK + 1)
        t.spend(NEW_EXP, None, status=None)            # the process died mid-request: it may have voted
        t.status([t.vote(self.REL_CLOCK + 1)])
        found, uncertain = t.check()
        self.assertEqual(found, [])
        self.assertEqual(kinds_of(uncertain), {"S6-vote-order-uncertain"})

    def test_the_sequence_orders_what_one_second_cannot(self):
        """Release, renewal and the vote all fall in one clock second."""
        t = Timeline()
        t.release(self.REL_CLOCK, self.REL_CLOCK)
        t.renew(self.REL_CLOCK)
        t.spend(NEW_EXP, t.vote(self.REL_CLOCK))
        found, uncertain = t.check()
        self.assertEqual((found, uncertain), ([], []))
        u = Timeline()
        u.release(self.REL_CLOCK, self.REL_CLOCK)
        u.spend(OLD_EXP, u.vote(OLD_EXP + 1))
        found, _ = u.check()
        self.assertEqual(kinds_of(found), {"S6-vote-after-pledge-release"})


@unittest.skipUnless(rust_available(), "Rust witness binary missing: cargo build --release --locked in rust/")
class MutantWalletReleasesAfterAVote(ChaosCase):
    """A real cluster: alice's payment is sealed (every home witness voted) but not finalised, so her pledge stays."""

    def pledged_after_a_vote(self):
        run = self.scenario(kinds="mixed")
        w, payee = run.wallets["alice"], run.wallets["bob"]
        asset = next(x for x in run.assets if w.balance(x) >= 5)
        refs, outputs = w.payment_outputs(asset, 5, payee.address())
        header, body, _ = w.prepare(refs, outputs)
        unlocks = w.authorise(header, body)
        w.seal(header, body, unlocks)
        sigil = header["inputs"][0][0]
        gen, tid, _exp = w.pledged[sigil]
        w.pledged[sigil] = (gen, tid, 1)               # expired long ago
        return run, w, sigil

    def test_mutation_a_wallet_that_cannot_see_the_votes_releases_and_is_caught(self):
        run, w, sigil = self.pledged_after_a_vote()
        w._status = lambda *a, **k: {"gen": w.pledged[sigil][0], "tid": None, "votes": []}
        w._certify = lambda *a: True    # nor asks for a release certificate, which the witnesses would refuse
        self.assertTrue(w.unpledge_if_unbound(sigil))
        self.assertIn("S6-release-despite-prior-vote", kinds_of(self.check(run)))

    def test_the_release_certificate_stops_a_wallet_that_cannot_see_the_votes(self):
        run, w, sigil = self.pledged_after_a_vote()
        w._status = lambda *a, **k: {"gen": w.pledged[sigil][0], "tid": None, "votes": []}
        self.assertFalse(w.unpledge_if_unbound(sigil))    # no member that holds the binding says it does not
        self.assertIn(sigil, w.pledged)

    def test_control_the_honest_wallet_keeps_the_pledge_and_nothing_is_reported(self):
        run, w, sigil = self.pledged_after_a_vote()
        self.assertFalse(w.unpledge_if_unbound(sigil))
        self.assertIn(sigil, w.pledged)
        found = [v for v in self.check(run) if v["kind"].startswith("S6")]
        self.assertEqual(found, [])
        self.assertEqual(run.uncertain, [])


class SafetyEvidenceIsKept(unittest.TestCase):
    """A safety finding keeps the run directory whatever the flags, and the result says where."""

    def finish(self, *, violation=None, uncertain=None, flag=False):
        base = tempfile.mkdtemp(prefix="s6-evidence-test-")
        self.addCleanup(shutil.rmtree, base, True)
        run_dir = os.path.join(base, "run")
        env = {"SIGIL_CHAOS_KEEP_FAILED": "1"} if flag else {}
        with patch.dict(os.environ, env, clear=False):
            if not flag:
                os.environ.pop("SIGIL_CHAOS_KEEP_FAILED", None)
            run = ChaosRun(Config(seed=1, skew="none"), workdir=run_dir, keep=False)
            if violation:
                run.violations.append({"kind": violation})
            if uncertain:
                run.uncertain.append({"kind": uncertain})
            run.finish()
        return run, run_dir

    def test_a_safety_violation_keeps_the_directory_without_any_flag(self):
        run, run_dir = self.finish(violation="S6-release-despite-prior-vote")
        self.assertTrue(os.path.isdir(run_dir))
        self.assertEqual(run.result["kept_dir"], run_dir)
        ledger = os.path.join(run_dir, "evidence", "ledger.json")
        with open(ledger) as f:
            self.assertEqual(json.load(f)["violations"][0]["kind"], "S6-release-despite-prior-vote")

    def test_an_uncertain_order_keeps_the_directory_too(self):
        run, run_dir = self.finish(uncertain="S6-vote-order-uncertain")
        self.assertTrue(os.path.isdir(run_dir))
        self.assertEqual(run.result["kept_dir"], run_dir)

    def test_control_a_clean_run_is_removed(self):
        run, run_dir = self.finish()
        self.assertFalse(os.path.exists(run_dir))
        self.assertNotIn("kept_dir", run.result)

    def test_control_a_clean_run_is_still_kept_by_the_flag_only_when_something_failed(self):
        run, run_dir = self.finish(flag=True)
        self.assertFalse(os.path.exists(run_dir))


if __name__ == "__main__":
    unittest.main()
