"""Issue #81: a wallet whose view of its home is a version behind must not release a pledge.

SPEC §4 rule 3 lets a wallet drop an expired pledge once every member of its home answers
STATUS with no binding or vote for it. A wallet only knows the charter versions it has
learned. When the home has moved on (a rotation froze version v and installed v + 1, or
the successor committee took it over), the members the wallet asks still answer, truthfully,
from their own records; but a binding made at v + 1 before the authorisation expired (by
anyone holding the request: the wallet's own delayed retry, a swap coordinator with a fresher
view, any relay) is in no record they hold. The stale sweep sees "unbound", the wallet releases
and may sign a second transition at the same generation (a rule 1 violation), while the
first is already sealed by the successor. Each test fails on the pre-fix wallet.
"""

import unittest

from sigil import Network, Wallet, model
from sigil.charter import Registry
from sigil.crypto import KeyPair
from sigil.proofs import verify_seal
from sigil.server import RemoteNetwork, WitnessServer
from sigil.swap import propose_swap
from sigil.wallet import request_seal
from sigil.witness import Witness

DEAD = 60


class StaleView:
    """A wallet's own view of an in-process network, frozen at the moment it was taken.

    The witnesses are the real ones (they share the operator's registry), but the wallet's
    registry and directory do not learn of later versions: like a remote wallet whose
    directory and charter chains were not refreshed yet (the chaos harness publishes a new
    version to one wallet at a time).
    """

    def __init__(self, net: Network):
        self._net = net
        self.clock = net.clock
        self.down = net.down
        self.registry = Registry()
        for cid in net.registry.ids():
            self.registry.add_chain(cid, net.registry.chain(cid))
        self.members = {cid: list(net.all_witnesses(cid)) for cid in net.members}
        self.committees = {cid: list(net.committees.get(cid, [])) for cid in net.members}

    def witnesses(self, cid):
        return [w for w in self.members.get(cid, []) if w.pk not in self.down]

    def all_witnesses(self, cid):
        return list(self.members.get(cid, []))

    def committee(self, cid):
        return [m for m in self.committees.get(cid, []) if m.pk not in self.down]


class StaleReleaseTests(unittest.TestCase):
    successor = None

    def setUp(self):
        self.net = Network()
        self.X = self.net.create_constellation("orion", successor=self.successor)
        self.alice = Wallet("alice", self.net, self.X)
        self.bob = Wallet("bob", self.net, self.X)
        self.usd = self.alice.issue("USD", 100)
        refs, outs = self.alice.payment_outputs(self.usd, 10, self.bob.address())
        tid = self.alice.transact(refs, outs)
        self.bob.receive(self.alice.dossier.ancestry([tid]), [model.ref(tid, 0)])
        self.held = next(iter(self.bob.holdings.values()))
        self.sigil = self.held["sigil"]

    def authorise(self, memo):
        c = self.alice.address()
        out = [model.parcel(self.X, self.usd, 10, c["lock"], c["salt"])]
        h, b, tid = self.bob.prepare([self.held["ref"]], out, memo=memo)
        unlocks = self.bob.authorise(h, b)
        p = self.held["parcel"]
        req = {"sigil": self.sigil, "header": h, "home": self.X, "lock": p["lock"],
               "salt": p["salt"], "unlock": unlocks[self.sigil]}
        return req, tid

    def move_home_on(self):
        self.net.rotate(self.X, [KeyPair.generate() for _ in range(4)])

    def check_stale_release_refused(self):
        self.bob.network = StaleView(self.net)          # bob's view stops at version 0
        req, tid = self.authorise("first")
        gen = self.bob.pledged[self.sigil][0]
        self.move_home_on()                             # the home moves to version 1
        self.assertEqual(self.net.registry.latest(self.X)["version"], 1)
        self.assertEqual(self.bob.network.registry.latest(self.X)["version"], 0)
        # Before it expires, someone holding bob's request has version 1 bind and seal it.
        seal = request_seal(self.net, req)
        self.assertTrue(verify_seal(seal, self.net.registry))
        self.assertEqual(seal["version"], 1)
        self.net.clock.advance(self.bob.pledged[self.sigil][2] + self.bob.max_skew + 1 - self.net.clock())
        # Every version-0 member answers, none holds the binding: the stale sweep's evidence.
        for w in self.bob.network.all_witnesses(self.X):
            st = w.status(self.sigil)
            self.assertIsNone(st["tid"])
            self.assertEqual(st["votes"], [])
        # Rule 3 must not release: a version-1 quorum voted for tid.
        self.assertFalse(self.bob.unpledge_if_unbound(self.sigil))
        self.assertEqual(self.bob.pledged[self.sigil][:2], (gen, tid))
        # ... so bob never signs a second transition at the same generation (rule 1).
        with self.assertRaises(ValueError):
            self.authorise("second")
        self.assertEqual(self.bob.pledged[self.sigil][:2], (gen, tid))
        # Once bob learns the current version, rule 3 sees the binding there.
        self.bob.network = self.net
        self.assertFalse(self.bob.unpledge_if_unbound(self.sigil))

    def test_rotation_unseen_by_the_wallet_keeps_the_pledge(self):
        self.check_stale_release_refused()

    def test_fresh_view_still_releases_a_dead_pledge(self):
        """The fix keeps rule 3 live: an unbound, expired pledge on the current version is freed."""
        self.authorise("first")
        self.move_home_on()
        self.net.clock.advance(self.bob.pledged[self.sigil][2] + self.bob.max_skew + 1 - self.net.clock())
        self.assertTrue(self.bob.unpledge_if_unbound(self.sigil))


class StaleSwapPartyTests(unittest.TestCase):
    """The chaos harness's path (``op_swap``): the coordinator seals every input of a swap
    through its own view. With the coordinator's view fresh and the other party's stale,
    version 1 binds the other party's input; the swap then fails (here: the kill-switch
    round never runs) and, once expired, the stale party must keep its pledge."""

    def test_counter_party_with_a_stale_view_keeps_the_pledge_the_coordinator_bound(self):
        net = Network()
        X = net.create_constellation("orion")
        a, b = Wallet("a", net, X), Wallet("b", net, X)
        usd, eur = a.issue("USD", 50), b.issue("EUR", 50)
        header, body, _terms = propose_swap(a, usd, 5, b, eur, 7)
        b.network = StaleView(net)                       # b has not heard of version 1
        net.rotate(X, [KeyPair.generate() for _ in range(4)])
        unlocks = {**a.authorise(header, body), **b.authorise(header, body)}
        kills = (a.kill_switches | b.kill_switches) & {s for s, _ in header["inputs"]}
        a.seal(header, body, unlocks, only={s for s, _ in header["inputs"]} - kills)
        mine = [s for s, _ in header["inputs"] if s in b.pledged and s not in kills]
        self.assertTrue(mine)
        for s in mine:  # version 1 voted for b's input; version 0 (frozen) never saw it
            self.assertGreaterEqual(sum(1 for w in net.witnesses(X) if w.status(s)["tid"]), 3)
            self.assertTrue(all(w.status(s)["tid"] is None for w in b.network.witnesses(X)))
        net.clock.advance(max(b.pledged[s][2] for s in mine) + b.max_skew + 1 - net.clock())
        for s in mine:
            self.assertFalse(b.unpledge_if_unbound(s))


class StaleSuccessionReleaseTests(StaleReleaseTests):
    """The same with a dead-man takeover: the version-0 members are not frozen, only fenced
    by the committee, and keep answering STATUS (the chaos harness partitions them from the
    standby members only)."""
    successor = {"n": 4, "dead_man": DEAD}

    def move_home_on(self):
        self.net.clock.advance(DEAD + 1)  # no heartbeats reached the standby members
        self.net.succeed(self.X, [KeyPair.generate() for _ in range(4)])


class StaleReleaseOverHttp(unittest.TestCase):
    """The same over the wire: a wallet whose directory and registry still name version 0."""

    def test_frozen_members_reply_frozen_and_the_wallet_keeps_its_pledge(self):
        sim = Network()
        X = sim.create_constellation("orion")
        old = sim.all_witnesses(X)
        servers = []
        self.addCleanup(lambda: [srv.stop() for srv in servers])

        def serve(w):
            w.registry = Registry()  # separate processes have separate registries
            w.registry.add_chain(X, sim.registry.chain(X))
            servers.append(WitnessServer(w, admin_token="t").start())
            return servers[-1].url

        urls0 = [serve(w) for w in old]
        alice = Wallet("alice", RemoteNetwork({X: urls0}), X)
        bob = Wallet("bob", RemoteNetwork({X: urls0}), X, clock=sim.clock)  # the witnesses' clock
        usd = alice.issue("USD", 100)
        alice.pay(bob, usd, 10)
        held = next(iter(bob.holdings.values()))
        c = alice.address()
        h, b, tid = bob.prepare([held["ref"]], [model.parcel(X, usd, 10, c["lock"], c["salt"])])
        unlocks = bob.authorise(h, b)
        p = held["parcel"]
        req = {"sigil": held["sigil"], "header": h, "home": X, "lock": p["lock"], "salt": p["salt"],
               "unlock": unlocks[held["sigil"]]}
        urls1 = [serve(Witness(KeyPair.generate(), Registry(), sim.clock)) for _ in range(4)]
        operator = RemoteNetwork({X: urls0})
        self.assertEqual(operator.rotate(X, urls1, "t"), 1)
        seal = request_seal(operator, req)               # a relay with the new directory
        self.assertEqual(seal["version"], 1)
        st = bob.network.witnesses(X)[0].status(held["sigil"])
        self.assertEqual((st["tid"], st["version"], st["frozen"]), (None, 0, True))
        sim.clock.advance(bob.pledged[held["sigil"]][2] + bob.max_skew + 1 - sim.clock())
        self.assertEqual(bob.network.registry.latest(X)["version"], 0)  # bob has not learned v1
        self.assertFalse(bob.unpledge_if_unbound(held["sigil"]))
        self.assertIn(held["sigil"], bob.pledged)


if __name__ == "__main__":
    unittest.main()
