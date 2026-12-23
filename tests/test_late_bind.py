"""Late bind on the evidence of a seal (SPEC §5.1 step 4a): a payment sealed with exactly a quorum, one
vote of it from a member convicted since, is no longer stuck.

Before: the members that never bound the transition could not bind it once the owner's authorisation
expired, so a holder that discounts the convicted vote could never obtain a fresh quorum
(``known:seal-short-by-conviction`` in the chaos harness). Now an unbound member binds, and votes for, exactly the
transition a valid seal shows complete at that input, on an expired authorisation. These tests pin the rule
and try to abuse it: a second transition, a transition released or dead, another generation, home or version,
a seal that is short, forged, oversized or not a seal, and the cost of refusing.
"""

import copy
import unittest
from unittest import mock

from sigil import InvalidDossier, KeyPair, Network, Wallet, model
from sigil.encoding import canonical
from sigil.locks import empty_unlock, sign_unlock
from sigil.proofs import verify_seal
from sigil.witness import Conflict, Rejected

MAX_SEAL_BYTES = 64 << 10      # SPEC §5.1 step 4a (witness.MAX_SEAL_BYTES)
from tests.adversary import Equivocator


class World:
    """Four members, member 0 Byzantine. Alice pays Bob while member 3 is away: the seal is 0, 1, 2."""

    def __init__(self, n=4):
        self.net = Network()
        self.X = self.net.create_constellation("x", n, byzantine={0: Equivocator})
        self.members = self.net.all_witnesses(self.X)
        self.byz, self.away = self.members[0], self.members[-1]
        self.alice, self.bob = Wallet("alice", self.net, self.X), Wallet("bob", self.net, self.X)
        self.usd = self.alice.issue("USD", 100)
        self.sigil = next(h["sigil"] for h in self.alice.holdings.values())
        self.net.down.add(self.away.pk)
        refs, outs = self.alice.payment_outputs(self.usd, 10, self.bob.address())
        self.tid = self.alice.transact(refs, outs)
        self.net.down.discard(self.away.pk)
        self.seal = copy.deepcopy(self.alice.dossier.seals[model.seal_key(self.sigil, self.tid)])
        tx = self.alice.dossier.transitions[self.tid]
        p = self.alice.dossier.output(tx["body"]["inputs"][0])
        self.req = {"sigil": self.sigil, "header": tx["header"], "home": p["home"], "lock": p["lock"],
                    "salt": p["salt"], "unlock": tx["unlocks"][self.sigil]}
        self.refs = [model.ref(self.tid, 0)]

    def expire(self):
        self.net.clock.advance(10_000)

    def convict(self, *wallets):
        proof = {"a": self.byz.forge(self.sigil, 0, "aa" * 32), "b": self.byz.forge(self.sigil, 0, "bb" * 32)}
        for w in wallets:
            assert w.add_proof(proof)

    def with_seal(self, seal=None, req=None):
        return dict(req or self.req, seal=self.seal if seal is None else seal)

    def second(self, memo="second", expires=None):
        """A faulty owner's authorisation of ANOTHER transition of the same coin at the same generation."""
        body = dict(self.alice.dossier.transitions[self.tid]["body"], memo=memo)
        header = model.header([[self.sigil, 0]], body)
        tid = model.transition_id(header)
        exp = expires if expires is not None else int(self.net.clock()) + 600
        u = empty_unlock(exp)
        pk = self.req["lock"]["pk"]
        u["sigs"][pk] = sign_unlock(self.alice.keys[pk], self.sigil, tid, exp)
        return dict(self.req, header=header, unlock=u), tid

    def status_tid(self, w):
        return w.status(self.sigil).get("tid")


class LateBind(unittest.TestCase):
    def test_the_stuck_payment_is_healed_by_the_short_seal_itself(self):
        w = World()
        w.convict(w.bob)
        w.expire()
        self.assertIsNone(w.status_tid(w.away))                  # it never bound the transition
        w.bob.receive(w.alice.dossier.ancestry([w.tid]), w.refs)    # reinforcement asks with the seal as evidence
        self.assertEqual(w.bob.balance(w.usd), 10)
        fresh = w.bob.dossier.seals[model.seal_key(w.sigil, w.tid)]
        self.assertTrue(verify_seal(fresh, w.net.registry, w.bob.policy.convicted))
        self.assertIn(w.away.pk, {v["witness"] for v in fresh["votes"]})
        self.assertEqual(w.status_tid(w.away), w.tid)

    def test_without_the_seal_the_authorisation_has_expired_as_before(self):
        w = World()
        w.expire()
        with self.assertRaisesRegex(Rejected, "authorisation expired"):
            w.away.spend(w.req)
        self.assertIsNone(w.status_tid(w.away))

    def test_the_vote_is_the_ordinary_vote_and_is_not_repeated(self):
        w = World()
        w.expire()
        v = w.away.spend(w.with_seal())
        self.assertEqual((v["sigil"], v["gen"], v["tid"], v["witness"]), (w.sigil, 0, w.tid, w.away.pk))
        self.assertEqual(w.away.spend(w.with_seal()), v)         # again: the same vote
        self.assertEqual(w.away.spend(w.req), v)                  # and with no seal at all: re-voting an existing binding
        self.assertEqual(len(w.away.status(w.sigil)["votes"]), 1)

    def test_a_member_bound_elsewhere_or_voted_does_not_change(self):
        w = World()
        other, tid2 = w.second()
        w.away.spend(other)                                       # a faulty owner binds the third honest member to another transition
        w.expire()
        with self.assertRaises(Conflict):
            w.away.spend(w.with_seal())
        self.assertEqual(w.status_tid(w.away), tid2)

    def test_a_second_transition_cannot_use_the_seal_of_the_first(self):
        w = World()
        w.expire()
        other, tid2 = w.second(expires=1)                         # expired authorisation of another transition
        with self.assertRaisesRegex(Rejected, "authorisation expired"):
            w.away.spend(dict(other, seal=w.seal))                # the seal is for the first one
        self.assertIsNone(w.status_tid(w.away))

    def test_a_second_transition_never_gets_a_quorum_even_with_fresh_authorisations(self):
        """A faulty owner signs another transition afresh, and the unbound member binds it (it may: the authorisation
        is live). With the seal of the first present, that is the most votes it can gather: below a quorum."""
        w = World()
        other, tid2 = w.second()
        votes = []
        for m in w.members:
            try:
                votes.append(m.spend(other))
            except Rejected:
                pass
        self.assertLess(len({v["witness"] for v in votes if v["tid"] == tid2}), 3)
        w.expire()
        with self.assertRaises(Rejected):
            w.away.spend(w.with_seal())                           # now it is bound to the second: conflict, not a vote for the first
        self.assertEqual(w.status_tid(w.away), tid2)

    def test_a_short_seal_is_no_evidence(self):
        w = World()
        w.expire()
        short = dict(w.seal, votes=w.seal["votes"][:2])
        with self.assertRaisesRegex(Rejected, "authorisation expired"):
            w.away.spend(w.with_seal(short))

    def test_a_repeated_vote_counts_once(self):
        w = World()
        w.expire()
        padded = dict(w.seal, votes=w.seal["votes"][:2] + [w.seal["votes"][0]] * 5)
        with self.assertRaisesRegex(Rejected, "authorisation expired"):
            w.away.spend(w.with_seal(padded))

    def test_byzantine_votes_alone_are_no_evidence(self):
        """One Byzantine member can sign any number of votes, but it is one member."""
        w = World()
        w.expire()
        v = w.byz.forge(w.sigil, 0, w.tid)
        forged = model.seal_from_votes([v, v, v])
        with self.assertRaisesRegex(Rejected, "authorisation expired"):
            w.away.spend(w.with_seal(forged))
        self.assertIsNone(w.status_tid(w.away))

    def test_the_seal_must_be_for_exactly_this_transition_generation_sigil_home_and_version(self):
        w = World()
        w.expire()
        cases = {
            "tid": dict(w.seal, tid="ab" * 32),
            "gen": dict(w.seal, gen=1),
            "sigil": dict(w.seal, sigil="cd" * 32),
            "home": dict(w.seal, constellation="ef" * 32),
            "version": dict(w.seal, version=1),
            "version as a bool": dict(w.seal, version=False),
            "gen as a bool": dict(w.seal, gen=False),
        }
        for name, seal in cases.items():
            with self.subTest(name):
                with self.assertRaisesRegex(Rejected, "authorisation expired"):
                    w.away.spend(w.with_seal(seal))
        self.assertIsNone(w.status_tid(w.away))

    def test_a_valid_seal_of_another_generation_or_coin_is_not_evidence(self):
        w = World()
        w.bob.receive(w.alice.dossier.ancestry([w.tid]), w.refs)
        refs, outs = w.bob.payment_outputs(w.usd, 3, w.alice.address())
        tid2 = w.bob.transact(refs, outs)                         # a seal of ANOTHER coin of the same home
        other = w.bob.dossier.seals[next(k for k in w.bob.dossier.seals if k.endswith(tid2))]
        w.expire()
        self.assertNotEqual(other["sigil"], w.sigil)
        with self.assertRaisesRegex(Rejected, "authorisation expired"):
            w.away.spend(w.with_seal(other))

    def test_a_seal_of_another_constellation_is_not_evidence(self):
        w = World()
        Y = w.net.create_constellation("y", 4)
        wy = Wallet("carol", w.net, Y)
        wy.issue("USD", 5)
        refs, outs = wy.payment_outputs(next(iter(wy.holdings.values()))["parcel"]["asset"], 1, w.bob.address(Y))
        tid = wy.transact(refs, outs)
        foreign = next(iter(wy.dossier.ancestry([tid]).seals.values()))
        w.expire()
        with self.assertRaisesRegex(Rejected, "authorisation expired"):
            w.away.spend(w.with_seal(foreign))

    def test_not_a_seal_at_all(self):
        w = World()
        w.expire()
        for junk in (None, 7, "x", [], [w.seal], {}, {"votes": 3}, dict(w.seal, votes="x"),
                     dict(w.seal, votes=[1, 2, 3]), dict(w.seal, votes=[{"witness": 1}] * 3)):
            with self.subTest(repr(junk)[:40]):
                with self.assertRaisesRegex(Rejected, "authorisation expired"):
                    w.away.spend(dict(w.req, seal=junk))
        self.assertIsNone(w.status_tid(w.away))

    def test_an_oversized_seal_is_refused_before_a_signature_is_checked(self):
        w = World()
        w.expire()
        huge = dict(w.seal, votes=w.seal["votes"] + [{"witness": "00" * 32, "time": 0, "sig": "00" * 64}] * 600)
        self.assertGreater(len(canonical(huge)), MAX_SEAL_BYTES)
        with mock.patch("sigil.witness.verify_seal") as verify:
            with self.assertRaisesRegex(Rejected, "authorisation expired"):
                w.away.spend(w.with_seal(huge))
        verify.assert_not_called()
        from sigil import witness
        self.assertEqual(witness.MAX_SEAL_BYTES, MAX_SEAL_BYTES)

    def test_a_refusal_changes_nothing_and_costs_one_verification(self):
        w = World()
        w.expire()
        before = copy.deepcopy(w.away.records)
        calls = []
        real = verify_seal
        with mock.patch("sigil.witness.verify_seal", side_effect=lambda *a, **k: calls.append(1) or real(*a, **k)):
            for _ in range(3):
                with self.assertRaises(Rejected):
                    w.away.spend(w.with_seal(dict(w.seal, votes=w.seal["votes"][:2])))
        self.assertEqual(len(calls), 3)                           # one per request, never more
        self.assertEqual(w.away.records, before)

    def test_a_bound_member_and_an_unexpired_request_never_verify_a_seal(self):
        w = World()
        with mock.patch("sigil.witness.verify_seal") as verify:
            w.away.spend(w.with_seal())                           # live authorisation: the ordinary path
            w.expire()
            w.members[1].spend(w.with_seal())                     # bound already: re-vote
        verify.assert_not_called()

    def test_a_released_pledge_leaves_no_seal_to_late_bind_on(self):
        """SPEC §4 rule 3: a pledge that bound no honest member is released after its expiry, and no seal of it
        can exist, so the new rule cannot give it a binding afterwards."""
        net = Network()
        X = net.create_constellation("x", 4, byzantine={0: Equivocator})
        ms = net.all_witnesses(X)
        alice, bob = Wallet("alice", net, X), Wallet("bob", net, X)
        usd = alice.issue("USD", 100)
        sigil = next(h["sigil"] for h in alice.holdings.values())
        for m in ms:
            net.down.add(m.pk)                                    # nobody is reachable: nothing binds
        refs, outs = alice.payment_outputs(usd, 10, bob.address())
        header, body, tid = alice.prepare(refs, outs)
        unlocks = alice.authorise(header, body)
        with self.assertRaises(Exception):
            alice.seal(header, body, unlocks)
        for m in ms:
            net.down.discard(m.pk)
        net.clock.advance(10_000)
        self.assertTrue(alice.unpledge_if_unbound(sigil))        # every member answered: none holds it
        p = alice.dossier.output(body["inputs"][0])
        req = {"sigil": sigil, "header": header, "home": p["home"], "lock": p["lock"], "salt": p["salt"],
               "unlock": unlocks[sigil]}
        v = ms[0].spend(req)                                      # the Byzantine member's vote is all there is
        for fake in (model.seal_from_votes([v]), model.seal_from_votes([v, v, v])):
            for m in ms[1:]:
                with self.assertRaisesRegex(Rejected, "authorisation expired"):
                    m.spend(dict(req, seal=fake))

    def test_a_pledge_with_a_seal_is_never_released(self):
        """The other side: with the seal there are bound members, and the owner's sweep sees them."""
        w = World()
        w.expire()
        w.alice.pledged[w.sigil] = (0, w.tid, 1)
        self.assertFalse(w.alice.unpledge_if_unbound(w.sigil))

    def test_a_late_bound_member_is_released_only_by_a_death_proof_and_none_exists(self):
        w = World()
        w.expire()
        w.away.spend(w.with_seal())
        from sigil.witness import Rejected as R
        with self.assertRaises(R):
            w.away.release(w.sigil, {"kind": "votes", "sigil": w.sigil, "gen": 0, "votes": []})
        # q votes for another transition would be a death proof; the honest members cannot supply them
        other, tid2 = w.second()
        votes = [v for m in w.members if (v := _try(m, other)) is not None]
        self.assertLess(len({v["witness"] for v in votes if v["tid"] == tid2}), 3)

    def test_a_late_bound_member_hands_the_binding_on_rotation(self):
        """Its log carries the binding like any other (ADOPT keeps bind entries whatever their expiry)."""
        w = World()
        w.expire()
        w.away.spend(w.with_seal())
        log = w.away.records[w.sigil].log
        self.assertEqual([e["kind"] for e in log], ["bind"])
        w.net.rotate(w.X, [KeyPair.generate() for _ in range(4)])
        for m in w.net.all_witnesses(w.X):
            self.assertEqual(m.status(w.sigil).get("tid"), w.tid)

    def test_a_home_that_rotated_still_heals(self):
        w = World()
        w.convict(w.bob)
        w.expire()
        w.net.rotate(w.X, [KeyPair.generate() for _ in range(4)])
        w.bob.receive(w.alice.dossier.ancestry([w.tid]), w.refs)
        self.assertEqual(w.bob.balance(w.usd), 10)

    def test_without_the_member_the_seal_stays_short_and_the_strict_rule_stands(self):
        w = World()
        w.convict(w.bob)
        w.expire()
        w.net.down.add(w.away.pk)
        with self.assertRaisesRegex(InvalidDossier, "seal lacks a quorum"):
            w.bob.receive(w.alice.dossier.ancestry([w.tid]), w.refs)
        w.net.down.discard(w.away.pk)                             # it comes back: eventual delivery
        w.bob.receive(w.alice.dossier.ancestry([w.tid]), w.refs)
        self.assertEqual(w.bob.balance(w.usd), 10)

    def test_a_payer_that_never_learned_the_proof_loses_nothing_either(self):
        w = World()
        w.expire()
        w.bob.receive(w.alice.dossier.ancestry([w.tid]), w.refs)  # no conviction: accepted as before
        self.assertEqual(w.bob.balance(w.usd), 10)
        self.assertIsNone(w.status_tid(w.away))                   # and nothing was asked of the unbound member

    def test_the_seal_in_a_request_does_not_reach_the_mirror(self):
        from sigil.wallet import mirror_acks
        w = World()
        seen = []

        class Net:
            registry = w.net.registry

            def committee(self, cid):
                return []
        self.assertEqual(mirror_acks(Net(), w.with_seal()), [])


def _try(m, req):
    try:
        return m.spend(req)
    except Rejected:
        return None


if __name__ == "__main__":
    unittest.main()
