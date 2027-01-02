"""Rule 3 (SPEC §4): a pledge is freed only on the answers of the home's CURRENT version.

Chaos once reported ``S6-release-despite-prior-vote``: a wallet freed a pledge after asking only
members of a version that had been replaced, while a member of the current one held a vote. The
first fix made the wallet learn the newest charter before the sweep. These tests close the other
ways to the same release: a refresh that fails or is cut off, a succession (nothing freezes, the
standby members fence), a record that is contested, a member that lies or cannot answer, and a
rotation that completes while the sweep runs. In each, the wallet's view of the home is the one
it had before the change; the members it can reach are the retired ones, which answer "nothing
bound" for a vote the new members cast. Each fails on the code before the first fix.
"""

import unittest

from sigil import KeyPair, Network, Wallet, model
from sigil.charter import Registry
from sigil.wallet import request_seal
from sigil.witness import CONTESTED, Rejected
from tests.test_security import manual_spend


class View:
    """What a wallet saw of a home before it changed: the registry then and the members it knew."""

    def __init__(self, net, cid, chain, members, committee=(), refresh=None):
        self.clock = net.clock
        self.registry = Registry()
        self.registry.add_chain(cid, chain)
        self._members, self._committee = list(members), list(committee)
        self.down = set()
        if refresh is not None:
            self.refresh_charters = refresh

    def witnesses(self, cid):
        return [w for w in self._members if w.pk not in self.down]

    def all_witnesses(self, cid):
        return list(self._members)

    def committee(self, cid):
        return [m for m in self._committee if m.pk not in self.down]


def authorised(net, X, **kw):
    """A wallet that authorised a payment and has not sent it anywhere: ``(alice, req, sigil)``."""
    alice, bob = Wallet("alice", net, X, **kw), Wallet("bob", net, X)
    usd = alice.issue("USD", 100)
    refs, outs = alice.payment_outputs(usd, 100, bob.address())
    header, body, _tid = alice.prepare(refs, outs)
    unl = alice.authorise(header, body)
    (s, _g), = header["inputs"]
    p = alice.dossier.output(refs[0])
    req = {"sigil": s, "header": header, "home": X, "lock": p["lock"], "salt": p["salt"], "unlock": unl[s]}
    return alice, req, s


def expired(net, alice):
    net.clock.advance(alice.pledge_ttl + alice.max_skew + 5)


class StaleView(unittest.TestCase):
    """The home rotated and a new member voted; the wallet still sees the version before."""

    def setUp(self):
        self.net = Network()
        self.X = self.net.create_constellation("orion")
        self.alice, self.req, self.s = authorised(self.net, self.X)
        self.chain0 = self.net.registry.chain(self.X)
        self.old = list(self.net.members[self.X])
        self.net.rotate(self.X, [KeyPair.generate() for _ in range(4)])
        request_seal(self.net, self.req)                    # the new members vote
        self.chain1 = self.net.registry.chain(self.X)
        self.fresh = list(self.net.members[self.X])
        expired(self.net, self.alice)

    def view(self, refresh=None):
        self.alice.network = View(self.net, self.X, self.chain0, self.old, refresh=refresh)
        return self.alice

    def test_learning_the_newest_charter_first(self):
        calls = []

        def refresh(cid):
            calls.append(cid)
            v = self.alice.network
            v.registry.add_chain(cid, self.chain1)
            v._members = list(self.fresh)

        a = self.view(refresh)
        self.assertFalse(a.unpledge_if_unbound(self.s))
        self.assertEqual(calls, [self.X])
        self.assertIn(self.s, a.pledged)

    def test_a_refresh_that_learns_nothing_does_not_free_the_pledge(self):
        a = self.view(lambda cid: None)       # partitioned, or it asked members that never heard
        self.assertFalse(a.unpledge_if_unbound(self.s))
        self.assertIn(self.s, a.pledged)

    def test_no_refresh_at_all_does_not_free_the_pledge(self):
        a = self.view()
        self.assertFalse(a.unpledge_if_unbound(self.s))

    def test_a_refresh_that_fails_loudly_does_not_free_the_pledge(self):
        def refresh(cid):
            raise Rejected("unreachable")

        a = self.view(refresh)
        self.assertFalse(a.unpledge_if_unbound(self.s))
        self.assertIn(self.s, a.pledged)

    def test_retired_members_that_cannot_say_keep_the_pledge(self):
        a = self.view()
        for w in self.old:
            w.retired = lambda: (_ for _ in ()).throw(Rejected("no answer"))
        self.assertFalse(a.unpledge_if_unbound(self.s))

    def test_the_current_members_free_it_once_they_are_clean(self):
        """Control: with the right view and nothing bound, the pledge is freed."""
        net = Network()
        X = net.create_constellation("orion")
        alice, _req, s = authorised(net, X)
        net.rotate(X, [KeyPair.generate() for _ in range(4)])
        expired(net, alice)
        self.assertTrue(alice.unpledge_if_unbound(s))
        self.assertNotIn(s, alice.pledged)

    def test_a_rotation_that_completes_during_the_sweep(self):
        """The wallet starts on the version it knows; the rotation (and the vote) happen while it
        sweeps. The members it asked are frozen by the time it has their answers."""
        net = Network()
        X = net.create_constellation("orion")
        alice, req, s = authorised(net, X)
        chain0, old = net.registry.chain(X), list(net.members[X])
        expired(net, alice)
        alice.network = View(net, X, chain0, old)
        done = []
        first = old[0]
        real = first.status

        def status(sigil):
            out = real(sigil)               # answers "nothing bound", then the home moves on
            if not done:
                done.append(1)
                net.clock.advance(-alice.pledge_ttl - alice.max_skew - 5)   # the vote predates expiry
                net.rotate(X, [KeyPair.generate() for _ in range(4)])
                request_seal(net, req)
                net.clock.advance(alice.pledge_ttl + alice.max_skew + 5)
            return out

        first.status = status
        self.assertFalse(alice.unpledge_if_unbound(s))
        self.assertTrue(done)
        self.assertIn(s, alice.pledged)

    def test_older_or_forged_charters_do_not_change_what_the_wallet_knows(self):
        reg = self.net.registry
        reg.add_chain(self.X, self.chain0)                  # an older chain: nothing happens
        self.assertEqual(reg.chain(self.X), self.chain1)
        forged = [self.chain1[0], {"body": dict(self.chain1[1]["body"], witnesses=["00" * 32]), "sigs": {}}]
        self.assertEqual(len(forged), len(self.chain1))
        reg.add_chain(self.X, forged)                       # same length: ignored
        self.assertEqual(reg.chain(self.X), self.chain1)
        forged3 = self.chain1 + [{"body": dict(self.chain1[1]["body"], version=2), "sigs": {}}]
        with self.assertRaises(ValueError):
            reg.add_chain(self.X, forged3)                  # longer but not signed: refused
        self.assertEqual(reg.chain(self.X), self.chain1)


class SuccessionView(unittest.TestCase):
    """The standby committee took the version over; nothing froze, the standby members fenced."""

    def test_a_fenced_committee_keeps_the_pledge(self):
        net = Network()
        X = net.create_constellation("orion", successor={"n": 4, "dead_man": 10})
        alice, req, s = authorised(net, X)
        chain0, old, committee = net.registry.chain(X), list(net.members[X]), list(net.committees[X])
        net.clock.advance(11)                                 # no member answered the committee
        net.succeed(X, [KeyPair.generate() for _ in range(4)])
        request_seal(net, req)                                # a member of the successor votes
        self.assertTrue(all(not w.frozen for w in old), "a succession freezes nobody")
        expired(net, alice)
        alice.network = View(net, X, chain0, old, committee)
        self.assertFalse(alice.unpledge_if_unbound(s))
        self.assertIn(s, alice.pledged)

    def test_the_same_view_before_any_succession_frees_it(self):
        """Control: a committee that has not fenced does not stop a release by itself."""
        net = Network()
        X = net.create_constellation("orion", successor={"n": 4, "dead_man": 10})
        alice, _req, s = authorised(net, X)
        expired(net, alice)
        self.assertTrue(alice.unpledge_if_unbound(s))


class ContestedMembers(unittest.TestCase):
    def test_a_contested_record_holds_the_pledged_binding(self):
        """Two transitions of one coin bound at one generation (the owner's equivocation) leave
        the next version's records contested: they hold the binding as a candidate and show no
        tid and no vote. A wallet that frees the pledge anyway would let the candidate be bound
        and sealed once its sibling is proven dead."""
        net = Network()
        X = net.create_constellation("orion")
        alice, bob, carol = (Wallet(n, net, X) for n in ("alice", "bob", "carol"))
        usd = alice.issue("USD", 100)
        refs, outs = alice.payment_outputs(usd, 100, bob.address())
        header, body, _t = alice.prepare(refs, outs)
        unl = alice.authorise(header, body)                   # the pledge: T1
        (s, _g), = header["inputs"]
        p = alice.dossier.output(refs[0])
        req1 = {"sigil": s, "header": header, "home": X, "lock": p["lock"], "salt": p["salt"], "unlock": unl[s]}
        _h2, _b2, _u2, (req2,) = manual_spend(alice, refs, [model.parcel(X, usd, 100, *(lambda a: (a["lock"], a["salt"]))(carol.address()))])
        ws = net.members[X]
        ws[0].spend(req1)
        ws[1].spend(req1)
        ws[2].spend(req2)
        ws[3].spend(req2)
        net.rotate(X, [KeyPair.generate() for _ in range(4)])
        self.assertTrue(all(w.status(s)["tid"] == CONTESTED for w in net.members[X]))
        expired(net, alice)
        self.assertFalse(alice.unpledge_if_unbound(s))
        self.assertIn(s, alice.pledged)


class InconsistentAnswers(unittest.TestCase):
    def setUp(self):
        self.net = Network()
        self.X = self.net.create_constellation("orion")
        self.alice, self.req, self.s = authorised(self.net, self.X)

    def test_one_honest_member_that_holds_the_vote_is_enough(self):
        ws = self.net.members[self.X]
        ws[1].spend(self.req)
        expired(self.net, self.alice)
        for w in (ws[0], ws[2], ws[3]):                       # the others say "nothing bound"
            self.assertIsNone(w.status(self.s)["tid"])
        self.assertFalse(self.alice.unpledge_if_unbound(self.s))

    def test_a_liar_cannot_hide_what_the_honest_members_hold(self):
        ws = self.net.members[self.X]
        for w in ws[:3]:
            w.spend(self.req)
        ws[2].status = lambda sigil: {"gen": 0, "tid": None, "votes": []}   # one member lies
        expired(self.net, self.alice)
        self.assertFalse(self.alice.unpledge_if_unbound(self.s))

    def test_a_member_that_says_it_is_retired_stops_the_release(self):
        """A false claim costs liveness only: the pledge stays until the claim stops."""
        ws = self.net.members[self.X]
        expired(self.net, self.alice)
        ws[0].retired = lambda: True
        self.assertFalse(self.alice.unpledge_if_unbound(self.s))
        del ws[0].retired
        self.assertTrue(self.alice.unpledge_if_unbound(self.s))


if __name__ == "__main__":
    unittest.main()
