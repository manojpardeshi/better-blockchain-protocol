"""Re-sealing and repairing without needless stamps (SPEC §5.1 step 4b; PAID_STAMPS section 17).

* A wallet that seals a transition again asks a stamped member for the vote it already holds with STATUS, which
  costs no stamp, and sends a paid SPEND only to members that have not voted.
* A repair of a short seal asks only the members whose votes the seal it holds lacks.
* A payee with no stamps repairs a short seal: a stamped witness admits, without a stamp, a request that newly
  binds on the evidence of a full-quorum seal of exactly that binding, at a bounded rate. The red-team tests below
  are the abuses of that door.
"""

import copy
import unittest
from unittest import mock

from sigil import KeyPair, Network, SealFailed, Wallet, model
from sigil.locks import empty_unlock, sign_unlock
from sigil.proofs import verify_seal
from sigil.ratelimit import RateLimiter
from sigil.server import STAMPLESS_CLIENT_BURST, RemoteWitness, Unreachable, WitnessServer
from sigil.witness import Rejected
from tests.adversary import Equivocator


class World:
    """Four stamped members, member 0 Byzantine. Alice pays Bob while member 3 is away."""

    def __init__(self, stamps=20):
        self.net = Network()
        self.X = self.net.create_constellation("x", 4, byzantine={0: Equivocator}, stamps=True, stamp_bits=1024)
        self.members = self.net.all_witnesses(self.X)
        self.byz, self.away = self.members[0], self.members[-1]
        self.alice, self.bob = Wallet("alice", self.net, self.X), Wallet("bob", self.net, self.X)
        self.usd = self.alice.issue("USD", 100)
        self.alice.buy_stamps(self.X, stamps)
        self.sigil = next(h["sigil"] for h in self.alice.holdings.values())
        self.net.down.add(self.away.pk)
        refs, outs = self.alice.payment_outputs(self.usd, 10, self.bob.address())
        self.tid = self.alice.transact(refs, outs)
        self.net.down.discard(self.away.pk)
        self.key = model.seal_key(self.sigil, self.tid)
        self.seal = copy.deepcopy(self.alice.dossier.seals[self.key])
        tx = self.alice.dossier.transitions[self.tid]
        p = self.alice.dossier.output(tx["body"]["inputs"][0])
        self.req = {"sigil": self.sigil, "header": tx["header"], "home": p["home"], "lock": p["lock"],
                    "salt": p["salt"], "unlock": tx["unlocks"][self.sigil]}
        self.refs = [model.ref(self.tid, 0)]

    def convict(self, wallet):
        proof = {"a": self.byz.forge(self.sigil, 0, "aa" * 32), "b": self.byz.forge(self.sigil, 0, "bb" * 32)}
        assert wallet.add_proof(proof)

    def evidence(self, seal=None, **extra):
        return dict(self.req, seal=self.seal if seal is None else seal, **extra)

    def count_spends(self):
        calls = []
        for w in self.members:
            real = w.spend

            def spend(req, w=w, real=real):
                calls.append((w.pk, req.get("stamp") is not None))
                return real(req)
            w.spend = spend
        return calls


class RepairSpendsNoNeedlessStamps(unittest.TestCase):
    def test_a_repair_asks_only_the_member_that_never_voted(self):
        w = World()
        w.convict(w.bob)
        w.bob.buy_stamps(w.X, 5)
        calls = w.count_spends()
        w.bob.receive(w.alice.dossier.ancestry([w.tid]), w.refs)
        self.assertEqual(w.bob.balance(w.usd), 10)
        self.assertEqual(calls, [(w.away.pk, True)])
        self.assertEqual({pk: len(v) for pk, v in w.bob.stamps.items()},
                         {m.pk: 5 - (m is w.away) for m in w.members})
        fresh = w.bob.dossier.seals[w.key]
        self.assertTrue(verify_seal(fresh, w.net.registry, w.bob.policy.convicted))

    def test_a_second_top_up_or_reseal_asks_stored_votes_with_status(self):
        """A pending payment sealed by two members only: the retry pays a stamp only to the other two."""
        net = Network()
        X = net.create_constellation("x", 4, stamps=True, stamp_bits=1024)
        ws = net.all_witnesses(X)
        a, b = Wallet("a", net, X), Wallet("b", net, X)
        usd = a.issue("USD", 100)
        a.buy_stamps(X, 10)
        net.down.update({ws[2].pk, ws[3].pk})
        refs, outs = a.payment_outputs(usd, 10, b.address())
        with self.assertRaises(SealFailed):
            a.transact(refs, outs)
        tid, = a.pending
        before = {m.pk: len(a.stamps[m.pk]) for m in ws}
        net.down.clear()
        a._reseal(tid)
        self.assertNotIn(tid, a.pending)
        after = {m.pk: len(a.stamps[m.pk]) for m in ws}
        self.assertEqual({k: before[k] - after[k] for k in before},
                         {ws[0].pk: 0, ws[1].pk: 0, ws[2].pk: 1, ws[3].pk: 1})

    def test_a_member_that_does_not_answer_status_costs_no_stamp(self):
        w = World()
        w.convict(w.bob)
        w.bob.buy_stamps(w.X, 5)

        def down(*a, **k):
            raise Unreachable("down")
        w.away.status = down
        before = len(w.bob.stamps[w.away.pk])
        w.bob.reinforce_seals([w.tid], w.alice.dossier.ancestry([w.tid]))
        self.assertEqual(len(w.bob.stamps[w.away.pk]), before)

    def test_a_lying_status_vote_is_ignored(self):
        w = World()
        w.convict(w.bob)
        w.bob.buy_stamps(w.X, 5)
        junk = dict(w.byz.forge(w.sigil, 0, w.tid), witness=w.away.pk)     # a stranger's signature
        w.away.status = lambda sigil, gen=None: {"gen": 0, "tid": w.tid, "votes": [junk]}
        dossier = w.alice.dossier.ancestry([w.tid])
        self.assertEqual(w.bob.reinforce_seals([w.tid], dossier), {w.key})
        self.assertTrue(verify_seal(dossier.seals[w.key], w.net.registry, w.bob.policy.convicted))


class PayeeWithNoStamps(unittest.TestCase):
    def test_a_payee_with_no_stamps_repairs_the_short_seal(self):
        w = World()
        w.convict(w.bob)
        self.assertEqual(sum(map(len, w.bob.stamps.values())), 0)
        w.bob.receive(w.alice.dossier.ancestry([w.tid]), w.refs)
        self.assertEqual(w.bob.balance(w.usd), 10)

    def test_and_after_the_authorisation_expired(self):
        w = World()
        w.convict(w.bob)
        w.net.clock.advance(10_000)
        w.bob.receive(w.alice.dossier.ancestry([w.tid]), w.refs)
        self.assertEqual(w.bob.balance(w.usd), 10)


class StamplessDoorRedTeam(unittest.TestCase):
    def refused(self, w, req, member=None):
        member = member or w.away
        with self.assertRaisesRegex(Rejected, "missing or spent stamp"):
            member.spend(req)
        self.assertIsNone(member.status(w.sigil)["tid"])

    def test_without_a_seal_a_stamp_is_still_required(self):
        w = World()
        self.refused(w, w.req)

    def test_a_present_but_bad_stamp_never_takes_the_stampless_path(self):
        w = World()
        self.refused(w, w.evidence(stamp={"serial": "00", "sig": "1"}))

    def test_a_short_padded_forged_or_foreign_seal_is_refused(self):
        w = World()
        s = w.seal
        forged = dict(s, votes=[dict(v, sig="00" * 64) for v in s["votes"]])
        for bad in (dict(s, votes=s["votes"][:2]), dict(s, votes=s["votes"][:2] + [s["votes"][0]]),
                    dict(s, votes=s["votes"] + [s["votes"][0]] * 40), forged, dict(s, tid="ab" * 32),
                    dict(s, gen=1), dict(s, version=1), dict(s, constellation="cd" * 32), dict(s, sigil="ef" * 32),
                    dict(s, votes=[dict(v, witness="11" * 32) for v in s["votes"]]), dict(s, votes="x"), []):
            self.refused(w, w.evidence(bad))

    def test_cheap_refusals_verify_no_signature_and_cost_no_rate_token(self):
        """Structure first: junk that fails it must not reach signature checks or the shared budget."""
        w = World()
        w.away.stampless = RateLimiter(0.001, 1)
        w.away.stampless_checks = RateLimiter(0.001, 1)
        s = w.seal
        with mock.patch("sigil.proofs.verify_vote", side_effect=AssertionError("verified")), \
                mock.patch("sigil.witness.authorises", side_effect=AssertionError("authorisation checked")):
            for bad in (dict(s, votes=s["votes"][:2]), dict(s, tid="ab" * 32), dict(s, votes=s["votes"] * 9),
                        dict(s, votes=[dict(v, witness="11" * 32) for v in s["votes"]])):
                self.refused(w, w.evidence(bad))
        w.away.spend(w.evidence())          # the one token is still there
        self.assertEqual(w.away.status(w.sigil)["tid"], w.tid)

    def test_forged_seals_are_verified_at_a_bounded_rate(self):
        w = World()
        w.away.stampless_checks = RateLimiter(0.001, 3)
        # a different forgery each time: the same one is remembered and costs nothing (test_stampless_budget)
        forgeries = [dict(w.seal, votes=[dict(v, sig=format(i + 1, "0128x")) for v in w.seal["votes"]])
                     for i in range(50)]
        import sigil.proofs as proofs
        real, seen = proofs.verify_vote, []
        with mock.patch("sigil.proofs.verify_vote", side_effect=lambda v: seen.append(1) or real(v)):
            for forged in forgeries:
                self.refused(w, w.evidence(forged))
        self.assertGreaterEqual(len(seen), 3)
        self.assertLessEqual(len(seen), 3 * len(forged["votes"]))
        self.refused(w, w.evidence())       # the budget is spent: even a good one waits (a stamp still works)
        w.bob.buy_stamps(w.X, 1)
        w.away.spend(w.evidence(stamp=w.bob.stamps[w.away.pk].pop()))

    def test_a_bound_member_gives_nothing_away_for_free(self):
        """No new work, no free pass: a stampless request to a member that holds the binding is refused as before
        (its vote is already public in STATUS)."""
        w = World()
        member = w.members[1]
        with mock.patch("sigil.proofs.verify_vote", side_effect=AssertionError("verified")):
            with self.assertRaisesRegex(Rejected, "missing or spent stamp"):
                member.spend(w.evidence())

    def test_the_door_binds_once_and_only_the_sealed_transition(self):
        w = World()
        vote = w.away.spend(w.evidence())
        self.assertEqual(vote["tid"], w.tid)
        with self.assertRaisesRegex(Rejected, "missing or spent stamp"):
            w.away.spend(w.evidence())
        self.assertEqual(len(w.away.status(w.sigil)["votes"]), 1)

    def test_the_owners_authorisation_is_still_required(self):
        w = World()
        pk = w.req["lock"]["pk"]
        u = dict(w.req["unlock"], sigs={pk: sign_unlock(KeyPair.generate(), w.sigil, w.tid,
                                                        w.req["unlock"]["expires"])})
        with self.assertRaisesRegex(Rejected, "lock not satisfied"):
            w.away.spend(w.evidence(unlock=u))
        with self.assertRaisesRegex(Rejected, "lock not satisfied|malformed"):
            w.away.spend(w.evidence(unlock=empty_unlock(w.req["unlock"]["expires"])))

    def test_a_member_bound_elsewhere_does_not_change(self):
        w = World()
        body = dict(w.alice.dossier.transitions[w.tid]["body"], memo="second")
        header = model.header([[w.sigil, 0]], body)
        tid2, exp = model.transition_id(header), int(w.net.clock()) + 600
        u = empty_unlock(exp)
        pk = w.req["lock"]["pk"]
        u["sigs"][pk] = sign_unlock(w.alice.keys[pk], w.sigil, tid2, exp)
        w.bob.buy_stamps(w.X, 1)
        w.away.spend(dict(w.req, header=header, unlock=u, stamp=w.bob.stamps[w.away.pk].pop()))
        with self.assertRaisesRegex(Rejected, "missing or spent stamp"):
            w.away.spend(w.evidence())
        self.assertEqual(w.away.status(w.sigil)["tid"], tid2)

    def test_one_client_cannot_spend_the_whole_budget_over_http(self):
        """With a rate limit, the daemon also limits unstamped seal requests per client (429, unverified)."""
        w = World()
        w.away.stampless = RateLimiter(0.001, 100)
        srv = WitnessServer(w.away, rate_limit=1000, rate_burst=1000).start()
        self.addCleanup(srv.stop)
        remote = RemoteWitness(srv.url)
        forged = dict(w.seal, votes=[dict(v, sig="00" * 64) for v in w.seal["votes"]])
        messages = []
        for _ in range(STAMPLESS_CLIENT_BURST + 3):
            with self.assertRaises(Rejected) as e:
                remote.spend(w.evidence(forged))
            messages.append(str(e.exception))
        self.assertEqual(messages.count("rate limited"), 3, messages)
        # Only unstamped requests with a seal are counted there: anything else is as before.
        with self.assertRaisesRegex(Rejected, "missing or spent stamp"):
            remote.spend(w.req)
        self.assertGreaterEqual(w.away.stampless.admit(""), 0)

    def test_a_python_daemon_admits_the_stampless_repair(self):
        w = World()
        srv = WitnessServer(w.away, rate_limit=1000, rate_burst=1000).start()
        self.addCleanup(srv.stop)
        self.assertEqual(RemoteWitness(srv.url).spend(w.evidence())["tid"], w.tid)


if __name__ == "__main__":
    unittest.main()
