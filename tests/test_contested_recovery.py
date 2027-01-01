"""A payment caught in a handover together with an earlier, aborted binding (issue #85).

A coin whose generation-0 transition A was aborted pays B at generation 1. If the home hands
over before B is sealed, and no signer's evidence holds A's release (the member or standby
members that stored A missed it), ADOPT finds two live bindings, (0, A) and (1, B), and the
record is CONTESTED (SPEC §5.4). The owner holds A's death proof, so the coin must not stay
stuck: RELEASE of A leaves B the top of the evidence, exactly as if ADOPT had seen it.
"""

import itertools
import os
import tempfile
import unittest
from unittest.mock import patch

from sigil import locks, model
from sigil.charter import Registry, charter_body, charter_hash, constellation_id, sign_charter
from sigil.crypto import KeyPair
from sigil.network import Network
from sigil.store import WitnessStore
from sigil.succession import Standby
from sigil.swap import propose_swap
from sigil.wallet import SealFailed, Wallet
from sigil.witness import CONTESTED, Conflict, Rejected, Witness


def _lost(*_args, **_kw):
    raise Rejected("lost in flight")


class AbortedCoin(unittest.TestCase):
    """A coin of alice's (``self.s``) whose transitions bind only where a test says."""

    def home(self, committee: bool):
        self.net = Network()
        self.X = self.net.create_constellation("orion", successor={"n": 4, "dead_man": 10} if committee else None)
        self.alice, self.bob, self.carol = (Wallet(n, self.net, self.X) for n in ("alice", "bob", "carol"))
        self.usd = self.alice.issue("USD", 50)
        self.eur = self.bob.issue("EUR", 50)
        self.s = next(h["sigil"] for h in self.alice.holdings.values() if h["parcel"]["asset"] == self.usd)

    def expire(self):
        self.net.clock.advance(self.alice.pledge_ttl + self.alice.max_skew + 1)

    def coin(self):
        return next(h for h in self.alice.holdings.values() if h["sigil"] == self.s)

    def bind_swap(self, reachable) -> str:
        """Bind alice's coin to a swap at ``reachable`` only; the swap never goes further."""
        header, body, _ = propose_swap(self.alice, self.usd, 50, self.bob, self.eur, 50)
        unlocks = {**self.alice.authorise(header, body), **self.bob.authorise(header, body)}
        self.net.down.update(w.pk for w in self.net.witnesses(self.X) if w not in reachable)
        try:
            self.alice.seal(header, body, unlocks, only={self.s})
        except SealFailed:
            pass
        self.net.down.clear()
        return model.transition_id(header)

    def abort_swap(self, gen: int):
        self.expire()
        self.assertIn(self.s, self.alice.release_expired_pledges())
        self.assertEqual(self.coin()["gen"], gen)

    def pay_at(self, reachable) -> str:
        """alice pays carol, but only ``reachable`` (fewer than a quorum) get the request."""
        a = self.carol.address()
        out = model.parcel(a["home"], self.usd, 50, a["lock"], a["salt"])
        self.net.down.update(w.pk for w in self.net.witnesses(self.X) if w not in reachable)
        with self.assertRaises(SealFailed):
            self.alice.transact([self.coin()["ref"]], [out])
        self.net.down.clear()
        return self.alice.pledged[self.s][1]

    def assert_contested(self, *candidates):
        for w in self.net.witnesses(self.X):
            rec = w.records[self.s]
            self.assertEqual((rec.tid, [(g, t) for g, t, _h in rec.candidates]), (CONTESTED, list(candidates)))


class PaymentAfterAnAbort(AbortedCoin):
    def assert_settles(self, tid: str):
        self.expire()
        self.alice.release_expired_pledges()
        self.assertIn(tid, self.alice.dossier.transitions, "the payment is still pending")
        self.assertNotIn(self.s, self.alice.pledged)
        self.carol.receive(self.alice.dossier.ancestry([tid]), [model.ref(tid, 0)])
        self.assertEqual(self.carol.balance(self.usd), 50)

    def test_payment_settles_after_a_succession_that_missed_the_release(self):
        """The December 8 finding: every member contested at generation 1, no votes, and the
        wallet renewing the payment's authorisation for ever."""
        self.home(committee=True)
        with patch.object(Standby, "note_release", _lost):
            a = self.bind_swap(self.net.witnesses(self.X))
            self.abort_swap(gen=1)
            b = self.pay_at(self.net.witnesses(self.X)[:2])
        self.net.clock.advance(11)
        self.net.succeed(self.X, [KeyPair.generate() for _ in range(4)], successor={"n": 4, "dead_man": 10})
        self.assert_contested((0, a), (1, b))
        self.assertEqual([w.status(self.s)["votes"] for w in self.net.witnesses(self.X)], [[]] * 4)
        self.assert_settles(b)

    def test_every_earlier_abort_is_presented_again(self):
        self.home(committee=True)
        with patch.object(Standby, "note_release", _lost):
            a0 = self.bind_swap(self.net.witnesses(self.X))
            self.abort_swap(gen=1)
            a1 = self.bind_swap(self.net.witnesses(self.X))
            self.abort_swap(gen=2)
            b = self.pay_at(self.net.witnesses(self.X)[:2])
        self.net.clock.advance(11)
        self.net.succeed(self.X, [KeyPair.generate() for _ in range(4)])
        self.assert_contested((0, a0), (1, a1), (2, b))
        self.assert_settles(b)

    def test_a_swap_after_an_abort_can_be_aborted_while_contested(self):
        self.home(committee=True)
        with patch.object(Standby, "note_release", _lost):
            a = self.bind_swap(self.net.witnesses(self.X))
            self.abort_swap(gen=1)
            b = self.bind_swap(self.net.witnesses(self.X))
        self.net.clock.advance(11)
        self.net.succeed(self.X, [KeyPair.generate() for _ in range(4)])
        self.assert_contested((0, a), (1, b))
        self.abort_swap(gen=2)
        self.alice.pay(self.carol, self.usd, 50)

    def test_spending_tells_the_committee_of_the_abort_again(self):
        """A committee that missed the release gets it before it mirrors the next binding, so
        a successor inherits that binding alone."""
        self.home(committee=True)
        with patch.object(Standby, "note_release", _lost):
            self.bind_swap(self.net.witnesses(self.X))
            self.abort_swap(gen=1)
        b = self.pay_at(self.net.witnesses(self.X)[:2])
        self.net.clock.advance(11)
        self.net.succeed(self.X, [KeyPair.generate() for _ in range(4)])
        self.assertEqual({w.status(self.s)["tid"] for w in self.net.witnesses(self.X)}, {b})
        self.assert_settles(b)

    def contested_by_rotation(self) -> tuple:
        """No committee: one member bound the swap and missed its release."""
        self.home(committee=False)
        ws = self.net.witnesses(self.X)
        a = self.bind_swap(ws[:1])
        with patch.object(ws[0], "release", _lost):
            self.abort_swap(gen=1)
            b = self.pay_at(ws[1:3])
        self.net.rotate(self.X, [KeyPair.generate() for _ in range(4)])
        self.assert_contested((0, a), (1, b))
        return a, b

    def test_payment_settles_after_a_rotation_that_missed_the_release(self):
        _a, b = self.contested_by_rotation()
        self.assert_settles(b)

    def test_a_contested_record_never_frees_a_pledge(self):
        """SPEC §4 rule 3: "contested" does not name its candidates. Read as "unbound", it let the
        wallet drop the pledge of a payment that every member still held as a live candidate."""
        _a, b = self.contested_by_rotation()
        self.expire()
        self.assertFalse(self.alice.unpledge_if_unbound(self.s))
        self.assertEqual(self.alice.pledged[self.s][1], b)

    def test_a_record_contested_below_the_pledge_does_not_hold_it(self):
        """A contested record's generation is at least each candidate's (SPEC §5.4), so a reply
        below the pledge's generation cannot have the pledged transition as a candidate."""
        self.home(committee=False)
        ws = self.net.witnesses(self.X)
        self.bind_swap(ws)
        self.abort_swap(gen=1)
        self.pay_at([])          # a pledge at generation 1 that no member ever saw
        self.expire()
        real = type(ws[0]).status

        def contested_at(gen):
            return lambda w, sigil: {**real(w, sigil), "gen": gen, "tid": CONTESTED}
        for gen, free in ((2, False), (1, False), (0, True)):
            with self.subTest(contested_at=gen), patch.object(type(ws[0]), "status", contested_at(gen)):
                self.assertEqual(self.alice.unpledge_if_unbound(self.s), free)


class LoneCandidate(unittest.TestCase):
    """RELEASE of a contested record reaches the record ADOPT makes from the same evidence."""

    def setUp(self):
        self.old = [KeyPair.generate() for _ in range(4)]
        body = charter_body("orion", 0, [k.pk for k in self.old], None)
        self.X = constellation_id(body)
        self.reg = Registry()
        self.reg.add_chain(self.X, [{"body": body, "sigs": {}}])
        self.new = [self.old[0]] + [KeyPair.generate() for _ in range(3)]   # one key re-used
        nxt = charter_body("orion", 1, [k.pk for k in self.new], charter_hash(body))
        self.clock = lambda: 1_700_000_000
        self.owner = KeyPair.generate()
        self.ws = [Witness(k, self.reg, self.clock) for k in self.old]
        for w in self.ws:
            w.join(self.X, 0)
        self.reg.add_chain(self.X, [{"body": body, "sigs": {}},
                                    {"body": nxt, "sigs": {k.pk: sign_charter(k, nxt) for k in self.old}}])
        (self.ps, self.s), (self.px, self.x) = self.mk("s"), self.mk("x")
        # Sealing Y kills everything else that names x at generation 0.
        votes = [w.spend(self.req(self.hdr([(self.x, 0)], "1"), self.x, self.px)) for w in self.ws]
        self.proof = {"kind": "seal", "sigil": self.x, "gen": 0, "parcel": self.px,
                      "seal": model.seal_from_votes(votes)}

    def mk(self, salt):
        p = {"home": self.X, "lock": locks.sig(self.owner.pk), "salt": salt}
        return p, model.sigil_of(p)

    def hdr(self, inputs, tag):
        return {"inputs": [list(i) for i in inputs], "body": tag * 64}

    def req(self, h, sigil, p):
        exp = self.clock() + 1000
        u = locks.empty_unlock(exp)
        u["sigs"][self.owner.pk] = locks.sign_unlock(self.owner, sigil, model.transition_id(h), exp)
        return {"sigil": sigil, "header": h, "unlock": u, **p}

    def bind(self, h):
        r = self.req(h, self.s, self.ps)
        g = next(g for s, g in h["inputs"] if s == self.s)
        return {"kind": "bind", "gen": g, "auth": {k: r[k] for k in ("home", "lock", "salt", "unlock", "header")}}

    def dead(self, gen, tag):   # a transition of s at gen that Y's seal kills
        return self.hdr([(self.s, gen), (self.x, 0)], tag)

    def adopt(self, *entries, key=1):
        w = Witness(self.new[key], self.reg, self.clock)
        w.adopt(self.X, 1, [{self.s: list(entries)}])
        return w

    def both_ways(self, dead, live, *more, key=1):
        """The record after ADOPT then RELEASE, and after ADOPT with the release in the evidence."""
        binds = [self.bind(dead), self.bind(live), *more]
        late = self.adopt(*binds, key=key)
        self.assertEqual(late.records[self.s].tid, CONTESTED)
        late.release(self.s, self.proof)
        rel = {"kind": "release", "gen": 0, "tid": model.transition_id(dead), "header": dead, "proof": self.proof}
        early = self.adopt(*binds, rel, key=key)
        a, b = late.records[self.s], early.records[self.s]
        self.assertEqual((a.gen, a.tid, a.header, a.candidates, a.abstain, a.vote),
                         (b.gen, b.tid, b.header, b.candidates, b.abstain, b.vote))
        return late

    def vote_entry(self, h):
        g = next(g for s, g in h["inputs"] if s == self.s)
        return {"kind": "vote", "vote": self.ws[0]._vote(self.s, g, model.transition_id(h))}

    def test_the_binding_above_the_dead_ones_is_inherited(self):
        live = self.hdr([(self.s, 1)], "3")
        w = self.both_ways(self.dead(0, "2"), live)
        self.assertEqual(w.spend(self.req(live, self.s, self.ps))["tid"], model.transition_id(live))
        with self.assertRaises(Conflict):
            w.spend(self.req(self.hdr([(self.s, 1)], "4"), self.s, self.ps))

    def test_a_dead_sibling_at_its_generation_leaves_it_contested(self):
        """The sibling may have been sealed there and died later: a second seal would follow."""
        w = self.both_ways(self.dead(1, "2"), self.hdr([(self.s, 1)], "3"))
        self.assertEqual(w.records[self.s].tid, CONTESTED)

    def test_a_dead_binding_above_leaves_it_contested(self):
        w = self.both_ways(self.dead(1, "2"), self.hdr([(self.s, 0)], "3"))
        self.assertEqual((w.records[self.s].gen, w.records[self.s].tid), (2, CONTESTED))

    def test_own_vote_above_leaves_it_contested(self):
        later = self.hdr([(self.s, 2)], "5")
        w = self.both_ways(self.dead(0, "2"), self.hdr([(self.s, 1)], "3"), self.vote_entry(later), key=0)
        self.assertEqual(w.records[self.s].tid, CONTESTED)

    def test_own_vote_for_another_transition_there_abstains(self):
        live, other = self.hdr([(self.s, 1)], "3"), self.hdr([(self.s, 1)], "5")
        w = self.both_ways(self.dead(0, "2"), live, self.vote_entry(other), key=0)
        self.assertEqual((w.records[self.s].tid, w.records[self.s].abstain), (model.transition_id(live), True))
        with self.assertRaises(Rejected):
            w.spend(self.req(live, self.s, self.ps))

    def test_a_contested_generation_is_never_below_a_candidate(self):
        """What SPEC §4 rule 3 reads from a contested reply: after ADOPT and after every kill."""
        killers = [self.proof]
        for i in range(1, 4):
            px, x = self.mk(f"x{i}")
            votes = [w.spend(self.req(self.hdr([(x, 0)], "1"), x, px)) for w in self.ws]
            killers.append((x, {"kind": "seal", "sigil": x, "gen": 0, "parcel": px,
                                "seal": model.seal_from_votes(votes)}))
        killers[0] = (self.x, self.proof)
        seen = 0
        for gens in itertools.product(range(3), repeat=3):
            hs = [self.hdr([(self.s, g), (killers[i][0], 0)], str(i + 2)) for i, g in enumerate(gens)]
            for order in itertools.permutations(range(3)):
                w = self.adopt(*map(self.bind, hs))
                for i in order:
                    rec = w.records[self.s]
                    if rec.tid != CONTESTED:
                        break
                    seen += 1
                    self.assertTrue(all(rec.gen >= g for g, _t, _h in rec.candidates), (gens, order))
                    w.release(self.s, killers[i][1])
        self.assertGreater(seen, 300)

    # ---- records written before RELEASE bound a lone candidate

    def restarted(self, w, *gone, path):
        """Store ``w``'s record as a witness from before the lone rule left it once the
        ``gone`` candidates were released, and restart on that store."""
        rec = w.records[self.s].copy()
        for h in gone:
            t = model.transition_id(h)
            g = next(g for g, u, _h in rec.candidates if u == t)
            rec.log.append({"kind": "release", "gen": g, "tid": t, "header": h, "proof": self.proof})
            rec.candidates = [c for c in rec.candidates if c[1] != t]
            rec.gen = max(rec.gen, g + 1)
        self.assertEqual(rec.tid, CONTESTED)
        store = WitnessStore(path)
        old = Witness(w.kp, self.reg, self.clock, store=store)
        old.join(self.X, 1)
        old._persist(old._rec(self.s, rec))
        store.close()
        return Witness(w.kp, self.reg, self.clock, store=WitnessStore(path)), rec

    def test_a_stranded_record_is_bound_when_it_is_loaded(self):
        """A witness from before the rule had already used A's death proof: no RELEASE can
        name B again, so only the restart after the upgrade can settle the record."""
        dead, live = self.dead(0, "2"), self.hdr([(self.s, 1)], "3")
        tid = model.transition_id(live)
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, "w.db")
            w, stored = self.restarted(self.adopt(self.bind(dead), self.bind(live)), dead, path=path)
            rec = w.records[self.s]
            self.assertEqual((rec.gen, rec.tid, rec.header, rec.candidates, rec.abstain), (1, tid, live, [], False))
            self.assertEqual(rec.log, stored.log)       # what FREEZE hands over is unchanged
            self.assertEqual(w.spend(self.req(live, self.s, self.ps))["tid"], tid)
            with self.assertRaises(Conflict):
                w.spend(self.req(self.hdr([(self.s, 1)], "4"), self.s, self.ps))
            w.store.close()
            w = Witness(w.kp, self.reg, self.clock, store=WitnessStore(path))
            self.assertEqual((w.records[self.s].tid, len(w.records[self.s].votes)), (tid, 1))
            w.store.close()

    def test_a_stranded_record_with_an_own_vote_there_is_loaded_in_abstention(self):
        dead, live, other = self.dead(0, "2"), self.hdr([(self.s, 1)], "3"), self.hdr([(self.s, 1)], "5")
        with tempfile.TemporaryDirectory() as d:
            w, _ = self.restarted(self.adopt(self.bind(dead), self.bind(live), self.vote_entry(other), key=0),
                                  dead, path=os.path.join(d, "w.db"))
            self.assertEqual((w.records[self.s].tid, w.records[self.s].abstain), (model.transition_id(live), True))
            with self.assertRaises(Rejected):
                w.spend(self.req(live, self.s, self.ps))
            w.store.close()

    def test_loading_keeps_a_record_that_adopt_left_contested(self):
        """ADOPT leaves a single candidate contested only for a dead binding at or above it (then
        the record's generation is past it) or an own vote above it: the guard fails on both."""
        live, later = self.hdr([(self.s, 1)], "3"), self.hdr([(self.s, 2)], "5")

        def released(h, gen):
            return {"kind": "release", "gen": gen, "tid": model.transition_id(h), "header": h, "proof": self.proof}
        sib, above = self.dead(1, "2"), self.dead(2, "2")
        cases = {
            "dead sibling": (self.adopt(self.bind(sib), self.bind(live), released(sib, 1)), 2),
            "dead binding above": (self.adopt(self.bind(above), self.bind(live), released(above, 2)), 3),
            "own vote above": (self.adopt(self.bind(live), self.vote_entry(later), key=0), 1),
            "two live": (self.adopt(self.bind(live), self.bind(self.hdr([(self.s, 0)], "6"))), 1),
        }
        for name, (w, gen) in cases.items():
            with self.subTest(name), tempfile.TemporaryDirectory() as d:
                got, stored = self.restarted(w, path=os.path.join(d, "w.db"))
                self.assertEqual(got.records[self.s], stored)
                self.assertEqual((stored.gen, stored.tid), (gen, CONTESTED))
                got.store.close()


if __name__ == "__main__":
    unittest.main()
