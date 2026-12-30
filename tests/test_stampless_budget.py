"""The shared budget for seals verified without a stamp (SPEC §5.1 step 4b) under a flood.

The flood is simulated on a fake clock: ``attackers`` addresses, each sending a forged seal of its own every two
seconds as often as the per-client attempt limit allows, against one stamped member; the honest payee tries its repair
right after them. What is measured is the work the witness does (signature verifications) and whether the honest
request still gets through.
"""

import unittest
from unittest import mock

import sigil.proofs as proofs
from sigil.ratelimit import RateLimiter
from sigil.server import STAMPLESS_CLIENT_BURST, STAMPLESS_CLIENT_RATE
from sigil.witness import (STAMPLESS_BURST, STAMPLESS_CHECK_BURST, STAMPLESS_CHECK_RATE, STAMPLESS_FAIL_BURST,
                           STAMPLESS_CHECK_RESERVE, STAMPLESS_FAIL_RATE, STAMPLESS_RATE,
                           STAMPLESS_STANDING_BURST, STAMPLESS_STANDING_RATE, Rejected)
from tests.test_stamp_repair import World


class Flood:
    def __init__(self, attackers: int, *, per_client_failures: bool = True, check_limit=None):
        self.w = World()
        self.now = 0.0
        clock = lambda: self.now  # noqa: E731
        self.m = self.w.away
        self.m.stampless_checks = RateLimiter(*(check_limit or (STAMPLESS_CHECK_RATE, STAMPLESS_CHECK_BURST)),
                                              clock=clock)
        self.m.stampless = RateLimiter(STAMPLESS_RATE, STAMPLESS_BURST, clock=clock)
        self.m.stampless_failures = (RateLimiter(STAMPLESS_FAIL_RATE, STAMPLESS_FAIL_BURST, clock=clock)
                                     if per_client_failures else RateLimiter(1e9, 10**9, clock=clock))
        self.m.stampless_standing = (RateLimiter(STAMPLESS_STANDING_RATE, STAMPLESS_STANDING_BURST, clock=clock)
                                     if per_client_failures else RateLimiter(1e9, 10**9, clock=clock))  # as before
        self.attempts = RateLimiter(STAMPLESS_CLIENT_RATE, STAMPLESS_CLIENT_BURST, clock=clock)  # the daemon's
        self.attackers, self.n, self.verified = attackers, 0, 0
        self.real = proofs.verify_vote

    def send(self, client: str, req: dict):
        """What the daemon does with an unstamped seal request from ``client``."""
        if self.attempts.admit(client):
            return "rate limited"
        self.m.stampless_client = client
        try:
            return self.m.spend(req)
        except Rejected as e:
            return str(e)
        finally:
            self.m.stampless_client = None

    def forged(self):
        self.n += 1
        votes = [dict(v, sig=format(self.n, "0128x")) for v in self.w.seal["votes"]]
        return self.w.evidence(dict(self.w.seal, votes=votes))

    def run(self, seconds: int) -> int:
        """``seconds`` of flood; returns the signature verifications of seal votes done in them."""
        before = self.verified

        def count(v):
            self.verified += 1
            return self.real(v)
        with mock.patch("sigil.proofs.verify_vote", side_effect=count):
            for _ in range(seconds // 2):
                self.now += 2.0
                for a in range(self.attackers):
                    while self.send(f"10.0.0.{a}", self.forged()) != "rate limited":
                        pass
        return self.verified - before


class SharedBudget(unittest.TestCase):
    def test_eight_addresses_no_longer_keep_the_honest_repair_out(self):
        old = (STAMPLESS_RATE, STAMPLESS_BURST)   # the one shared budget forgeries drew on before the two were split
        before = Flood(8, per_client_failures=False, check_limit=old)
        before.run(60)
        steady_before = before.run(600)
        self.assertEqual(before.send("198.51.100.1", before.w.evidence()), "missing or spent stamp")

        after = Flood(8, check_limit=old)
        after.run(60)
        steady_after = after.run(600)
        vote = after.send("198.51.100.1", after.w.evidence())
        self.assertEqual(vote["tid"], after.w.tid, vote)

        # a forged seal of exactly a quorum costs one verification: the first bad signature ends it
        # without the per-client budget: all 4 a second for as long as they keep sending (8 x 0.5/s)
        self.assertGreaterEqual(steady_before, int(STAMPLESS_RATE * 600 * 0.95))
        # with it: each address gets STAMPLESS_FAIL_RATE (one a minute)
        self.assertLessEqual(steady_after, 8 * (int(600 * STAMPLESS_FAIL_RATE) + 1))

    def test_addresses_that_keep_sending_no_longer_use_the_budget_up(self):
        """Every address is refused once and is then served only while more than ``STAMPLESS_CHECK_RESERVE`` checks
        are left: however many take turns, the honest client with no refusal to its name finds the reserve. Before,
        2400 addresses (32 / STAMPLESS_FAIL_RATE = 1920) used up all 32 checks a second."""
        for attackers, fills in ((240, False), (2400, True)):
            with self.subTest(attackers=attackers):
                f = Flood(attackers)
                f.run(240)                         # every address has had its first refusal by now
                steady = f.run(60)                 # one verification per forged seal
                self.assertLessEqual(steady, STAMPLESS_CHECK_RATE * 60 + STAMPLESS_CHECK_BURST)
                self.assertEqual(steady >= 0.95 * STAMPLESS_CHECK_RATE * 60, fills, steady)
                f.now += 2.0
                for a in range(attackers):         # the honest repair right after a full round of them
                    f.send(f"10.0.0.{a}", f.forged())
                self.assertIsInstance(f.send("198.51.100.1", f.w.evidence()), dict)

    def test_what_it_now_takes_is_new_addresses(self):
        """An address never refused before is indistinguishable from an honest one and may take from the reserve:
        n new ones a second take n first checks from it, so it takes n = 32, the whole refill (before: 8)."""
        for per_second, admitted in ((10, True), (28, True), (40, False)):
            with self.subTest(per_second=per_second):
                f = Flood(1)
                got, n = [], 0
                for round_ in range(60):
                    f.now += 1.0
                    for _ in range(per_second):
                        n += 1
                        for _ in range(STAMPLESS_FAIL_BURST):    # what one new address gets verified
                            f.send(f"new-{n}", f.forged())
                    if round_ >= 40:                             # after the burst is gone, behind all of this second's
                        got.append(isinstance(f.send(f"honest-{round_}", f.w.evidence()), dict))
                        f.m.records.pop(f.w.sigil, None)         # unbound again: the next sample repairs afresh
                self.assertEqual(sum(got), len(got) if admitted else 0)

    def test_one_refusal_keeps_a_client_out_of_the_reserve_for_an_hour(self):
        f = Flood(1, check_limit=(0.001, STAMPLESS_CHECK_RESERVE + 1))
        self.assertEqual(f.send("c", f.forged()), "missing or spent stamp")      # its standing is gone
        checks = f.m.stampless_checks.admit
        with mock.patch.object(f.m.stampless_checks, "admit", side_effect=checks) as asked:
            self.assertEqual(f.send("c", f.w.evidence()), "missing or spent stamp")
            self.assertEqual(asked.call_args.kwargs, {"keep": STAMPLESS_CHECK_RESERVE})
        self.assertEqual([f.m.stampless_failures.admit("c") for _ in range(STAMPLESS_FAIL_BURST - 1)],
                         [0] * (STAMPLESS_FAIL_BURST - 1))                       # ... and no failure charged for it
        self.assertEqual(f.send("honest", f.w.evidence())["tid"], f.w.tid)       # good standing: into the reserve
        f.m.records.pop(f.w.sigil)
        self.assertEqual(f.send("honest", f.w.evidence())["tid"], f.w.tid)       # and success kept its standing
        f.m.records.pop(f.w.sigil)
        f.now += 3600.0                                                          # 3.6 checks refilled meanwhile
        self.assertEqual(f.send("c", f.w.evidence())["tid"], f.w.tid)            # an hour later: forgiven

    def test_a_repeated_bad_seal_costs_one_verification(self):
        f = Flood(1)
        req = f.forged()
        with mock.patch("sigil.proofs.verify_vote", side_effect=lambda v: self.seen.append(1) or f.real(v)), \
                mock.patch("sigil.witness.authorises", wraps=__import__("sigil.witness").witness.authorises) as auth:
            self.seen = []
            for i in range(1000):                       # from 1000 addresses: no per-client budget saves it
                self.assertEqual(f.send(f"c{i}", req), "missing or spent stamp")
        self.assertEqual(auth.call_count, 0)            # the seal failed first
        self.assertEqual(len(self.seen), 1)
        # ... and it took one token of the budget for checks, not a thousand, and none of the other
        left = STAMPLESS_CHECK_BURST - 1
        self.assertEqual([f.m.stampless_checks.admit("") for _ in range(left)], [0] * left)
        self.assertEqual([f.m.stampless.admit("") for _ in range(STAMPLESS_BURST)], [0] * STAMPLESS_BURST)
        self.assertEqual(f.send("honest", f.w.evidence()), "missing or spent stamp")   # now both are empty

    def test_a_bad_authorisation_is_remembered_too(self):
        f = Flood(1)
        req = dict(f.w.evidence(), unlock=dict(f.w.req["unlock"], sigs={}))
        with mock.patch("sigil.witness.authorises", return_value=None) as auth:
            for i in range(50):
                f.send(f"c{i}", req)
        self.assertEqual(auth.call_count, 1)

    def test_a_client_is_not_charged_for_work_the_witness_did_not_do_or_that_succeeded(self):
        f = Flood(1)
        for name in ("stampless_checks", "stampless"):   # either shared budget, empty (and no standing lost)
            with self.subTest(empty=name):
                setattr(f.m, name, RateLimiter(0.001, 1, clock=lambda: f.now))
                getattr(f.m, name).admit("")
                for _ in range(STAMPLESS_FAIL_BURST + 1):
                    self.assertEqual(f.send(f"honest-{name}", f.w.evidence()), "missing or spent stamp")
                self.assertEqual(f.m.stampless_failures.admit(f"honest-{name}"), 0)
                self.assertEqual(f.m.stampless_standing.admit(f"honest-{name}"), 0)
                setattr(f.m, name, RateLimiter(100, 100, clock=lambda: f.now))
        f.attempts = RateLimiter(1000, 1000, clock=lambda: f.now)
        for _ in range(STAMPLESS_FAIL_BURST - 1):
            f.send("honest", f.forged())
        self.assertEqual(f.send("honest", f.w.evidence())["tid"], f.w.tid)    # refunded: success is free
        self.assertEqual(f.m.stampless_failures.admit("honest"), 0)

    def test_without_a_client_the_budget_is_as_before(self):
        """In process, and on a daemon with no rate limit, there is no client to charge."""
        f = Flood(1)
        for _ in range(3 * STAMPLESS_FAIL_BURST):
            with self.assertRaises(Rejected):
                f.m.spend(f.forged())
        self.assertEqual(f.m.spend(f.w.evidence())["tid"], f.w.tid)


class ForgeriesStayOutOfTheVerifiedBudget(unittest.TestCase):
    """A forgery anyone can make costs one failed check, and takes nothing from the budget genuine seals use."""

    def test_240_addresses_no_longer_keep_the_honest_repair_out(self):
        for attackers in (240, 1000):
            with self.subTest(attackers=attackers):
                f = Flood(attackers)
                f.run(240)          # past the four refusals each address starts with
                vote = f.send("198.51.100.1", f.w.evidence())
                self.assertIsInstance(vote, dict, vote)
                self.assertEqual(vote["tid"], f.w.tid)

    def test_a_forged_seal_costs_f_plus_one_votes_and_no_authorisation(self):
        f = Flood(1)
        seen = []
        real = proofs.verify_vote
        with mock.patch("sigil.proofs.verify_vote", side_effect=lambda v: seen.append(1) or real(v)), \
                mock.patch("sigil.locks.verify", side_effect=AssertionError("authorisation verified")):
            self.assertEqual(f.send("a", f.forged()), "missing or spent stamp")
        self.assertEqual(len(seen), 1)     # three votes, quorum three: the first bad one ends it
        self.assertEqual([f.m.stampless.admit("") for _ in range(STAMPLESS_BURST)], [0] * STAMPLESS_BURST)

    def test_a_genuine_seal_with_a_bad_authorisation_takes_nothing_from_it_either(self):
        f = Flood(1)
        bad = dict(f.w.evidence(), unlock=dict(f.w.req["unlock"], sigs={}))
        self.assertEqual(f.send("a", bad), "malformed request or lock not satisfied")
        self.assertEqual([f.m.stampless.admit("") for _ in range(STAMPLESS_BURST)], [0] * STAMPLESS_BURST)


class OverHttp(unittest.TestCase):
    def test_the_daemon_charges_the_failing_client(self):
        from sigil.server import RemoteWitness, WitnessServer
        f = Flood(1)
        srv = WitnessServer(f.m, rate_limit=1000, rate_burst=1000).start()
        self.addCleanup(srv.stop)
        srv.stampless_limiter = RateLimiter(1000, 1000)
        remote = RemoteWitness(srv.url)
        with mock.patch("sigil.proofs.verify_vote", side_effect=lambda v: self.seen.append(1) or f.real(v)):
            self.seen = []
            for _ in range(STAMPLESS_FAIL_BURST + 10):
                with self.assertRaises(Rejected):
                    remote.spend(f.forged())
        self.assertLessEqual(len(self.seen), STAMPLESS_FAIL_BURST * len(f.w.seal["votes"]))
        self.assertIsNone(f.m.stampless_client)


if __name__ == "__main__":
    unittest.main()
