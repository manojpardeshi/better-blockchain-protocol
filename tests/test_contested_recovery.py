"""A payment caught in a handover together with an earlier, aborted binding (issue #85).

A coin whose generation-0 transition A was aborted pays B at generation 1. If the home hands
over before B is sealed, and no signer's evidence holds A's release (the member or standby
members that stored A missed it), ADOPT finds two live bindings, (0, A) and (1, B), and the
record is CONTESTED (SPEC §5.4). The owner holds A's death proof, so the coin must not stay
stuck: RELEASE of A leaves B the top of the evidence, exactly as if ADOPT had seen it.
"""

import unittest
from unittest.mock import patch

from sigil import locks, model
from sigil.charter import Registry, charter_body, charter_hash, constellation_id, sign_charter
from sigil.crypto import KeyPair
from sigil.network import Network
from sigil.succession import Standby
from sigil.swap import propose_swap
from sigil.wallet import SealFailed, Wallet
from sigil.witness import CONTESTED, Conflict, Rejected, Witness


def _lost(*_args, **_kw):
    raise Rejected("lost in flight")


class PaymentAfterAnAbort(unittest.TestCase):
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


if __name__ == "__main__":
    unittest.main()
