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
from sigil.charter import Registry, charter_body, charter_hash
from sigil.crypto import KeyPair
from sigil.proofs import verify_seal
from sigil.server import RemoteNetwork, WitnessServer
from sigil.swap import propose_swap
from sigil.wallet import SealFailed, request_seal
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


class Setup:
    """bob holds a coin of X and pledged it to a transition that reached nobody."""

    def make(self, successor=None, n=4):
        self.net = Network()
        self.X = self.net.create_constellation("orion", n, successor=successor)
        self.alice = Wallet("alice", self.net, self.X)
        self.bob = Wallet("bob", self.net, self.X)
        self.usd = self.alice.issue("USD", 100)
        refs, outs = self.alice.payment_outputs(self.usd, 10, self.bob.address())
        tid = self.alice.transact(refs, outs)
        self.bob.receive(self.alice.dossier.ancestry([tid]), [model.ref(tid, 0)])
        self.held = next(iter(self.bob.holdings.values()))
        self.sigil = self.held["sigil"]

    def pledge(self):
        c = self.alice.address()
        h, b, tid = self.bob.prepare([self.held["ref"]], [model.parcel(self.X, self.usd, 10, c["lock"], c["salt"])])
        unlocks = self.bob.authorise(h, b)
        p = self.held["parcel"]
        self.req = {"sigil": self.sigil, "header": h, "home": self.X, "lock": p["lock"], "salt": p["salt"],
                    "unlock": unlocks[self.sigil]}
        self.tid = tid

    def expire(self):
        self.net.clock.advance(self.bob.pledged[self.sigil][2] + self.bob.max_skew + 1 - self.net.clock())

    def patch_status(self, w, **fields):
        real = w.status

        def status(sigil):
            st = dict(real(sigil))
            for k, v in fields.items():
                if v is _DROP:
                    st.pop(k, None)
                else:
                    st[k] = v
            return st
        w.status = status


_DROP = object()


class LateMirrorTests(Setup, unittest.TestCase):
    """Review of #81: after a clean sweep released an expired pledge, a delayed MIRROR of the
    same request must not store the binding, or a later rotation or takeover inherits it as a
    lone binding and seals the released transition. MIRROR now refuses to newly store a
    binding once its authorisation expired (by the standby member's clock), as SPEND does."""

    def check(self, move_on):
        self.make({"n": 4, "dead_man": DEAD})
        self.pledge()
        self.expire()
        self.net.probe(self.X)
        self.assertTrue(self.bob.unpledge_if_unbound(self.sigil))  # clean, current, nobody frozen
        acks = []
        for m in self.net.committee(self.X):
            try:
                acks.append(m.mirror_bind(dict(self.req, version=0)))
            except Exception:
                pass
        self.assertEqual(acks, [])                                  # the late MIRROR stores nothing
        move_on()
        self.assertTrue(all(w.status(self.sigil)["tid"] is None for w in self.net.witnesses(self.X)))
        with self.assertRaises(SealFailed):
            request_seal(self.net, self.req)

    def test_late_mirror_then_rotation(self):
        self.check(lambda: self.net.rotate(self.X, [KeyPair.generate() for _ in range(4)]))

    def test_late_mirror_then_takeover(self):
        def take_over():
            self.net.clock.advance(DEAD + 1)
            self.net.succeed(self.X, [KeyPair.generate() for _ in range(4)])
        self.check(take_over)

    def test_a_mirrored_binding_is_still_acked_after_expiry(self):
        """Mirror before vote stays live: a binding stored before expiry is acked again."""
        self.make({"n": 4, "dead_man": DEAD})
        self.pledge()
        m = self.net.committee(self.X)[0]
        a = m.mirror_bind(dict(self.req, version=0))
        self.expire()
        self.assertEqual(m.mirror_bind(dict(self.req, version=0)), a)


class HandoverCountTests(Setup, unittest.TestCase):
    """Review of #81: rule 3 refuses on more than f frozen members (f_k fenced standby
    members), never on a minority that a failed rotation or a liar leaves behind; and a reply
    of another version, or one that cannot say, never counts."""

    def test_one_frozen_member_of_a_failed_rotation_does_not_block_release(self):
        self.make()
        ws = self.net.all_witnesses(self.X)
        self.net.down |= {w.pk for w in ws[1:]}
        with self.assertRaises(RuntimeError):
            self.net.rotate(self.X, [KeyPair.generate() for _ in range(4)])
        self.net.down.clear()
        self.assertEqual([w.frozen for w in ws], [True, False, False, False])
        self.pledge()
        self.expire()
        self.assertTrue(self.bob.unpledge_if_unbound(self.sigil))

    def test_two_frozen_members_block_release(self):
        self.make()
        self.pledge()
        self.expire()
        for w in self.net.all_witnesses(self.X)[:2]:
            self.patch_status(w, frozen=True)
        self.assertFalse(self.bob.unpledge_if_unbound(self.sigil))

    def test_a_key_listed_twice_counts_frozen_once(self):
        """Two processes answer for one key (the directory lists both, e.g. a re-used key's
        old and new process): both frozen still count as one frozen key, not two (f = 1)."""
        self.make()
        self.pledge()
        self.expire()
        ws = self.net.all_witnesses(self.X)
        twin = Witness(ws[0].kp, self.net.registry, self.net.clock)  # a second process, same key
        twin.join(self.X, 0)
        self.assertIsNot(twin, ws[0])
        self.net.members[self.X] = ws + [twin]
        self.patch_status(ws[0], frozen=True)
        self.patch_status(twin, frozen=True)
        self.assertTrue(self.bob.unpledge_if_unbound(self.sigil))
        self.pledge()
        self.expire()
        self.patch_status(ws[1], frozen=True)                         # a second key: f + 1
        self.assertFalse(self.bob.unpledge_if_unbound(self.sigil))

    def fence(self, ms):
        for m in ms:
            self.patch_status(m, fenced=True)

    def test_fenced_count_uses_the_committee_size_not_n(self):
        """n = 7 (f = 2), k = 4 (f_k = 1): two fenced standby members can be a takeover's
        honest signers, so the pledge is kept although 2 <= f."""
        self.make({"n": 4, "dead_man": DEAD}, n=7)
        self.pledge()
        self.expire()
        self.fence(self.net.committee(self.X)[:2])
        self.assertFalse(self.bob.unpledge_if_unbound(self.sigil))

    def test_fenced_minority_of_a_large_committee_does_not_block(self):
        """n = 4 (f = 1), k = 7 (f_k = 2): two fenced standby members cannot be a takeover's
        signers (it needs at least 3 honest ones), so the release goes ahead; three keep it."""
        self.make({"n": 7, "dead_man": DEAD}, n=4)
        self.pledge()
        self.expire()
        ms = self.net.committee(self.X)
        self.fence(ms[:2])
        self.assertTrue(self.bob.unpledge_if_unbound(self.sigil))
        self.pledge()
        self.expire()
        self.fence(ms[2:3])
        self.assertFalse(self.bob.unpledge_if_unbound(self.sigil))

    def test_one_fenced_standby_member_does_not_block_release(self):
        self.make({"n": 4, "dead_man": DEAD})
        self.pledge()
        self.expire()
        cur = self.net.registry.latest(self.X)
        nxt = charter_body(cur["name"], 1, [KeyPair.generate().pk for _ in range(4)], charter_hash(cur))
        m = self.net.committee(self.X)[0]
        m.succeed(nxt)                                     # the dead man, alone: fenced
        self.assertTrue(m.status(self.sigil)["fenced"])
        self.assertTrue(self.bob.unpledge_if_unbound(self.sigil))

    def test_two_fenced_standby_members_block_release(self):
        self.make({"n": 4, "dead_man": DEAD})
        self.pledge()
        self.expire()
        for m in self.net.committee(self.X)[:2]:
            self.patch_status(m, fenced=True)
        self.assertFalse(self.bob.unpledge_if_unbound(self.sigil))

    def bad_reply(self, standby=False, **fields):
        self.make({"n": 4, "dead_man": DEAD} if standby else None)
        self.pledge()
        self.expire()
        w = (self.net.committee(self.X) if standby else self.net.all_witnesses(self.X))[0]
        self.patch_status(w, **fields)
        self.assertFalse(self.bob.unpledge_if_unbound(self.sigil), fields)

    def test_a_reply_without_the_fields_does_not_count(self):
        self.bad_reply(version=_DROP)
        self.bad_reply(frozen=_DROP)
        self.bad_reply(standby=True, version=_DROP)
        self.bad_reply(standby=True, fenced=_DROP)

    def test_an_older_daemons_reply_has_neither_field(self):
        """A daemon from before the fields sends neither: its ``/v0/info`` (``retired``) speaks for it, so a
        home of older daemons still releases (SPEC §4 rule 3, §5.8), and one that says it is retired does not."""
        for standby in (False, True):
            self.make({"n": 4, "dead_man": DEAD} if standby else None)
            self.pledge()
            self.expire()
            w = (self.net.committee(self.X) if standby else self.net.all_witnesses(self.X))[0]
            self.patch_status(w, version=_DROP, **{"fenced" if standby else "frozen": _DROP})
            w.retired = lambda: True
            self.assertFalse(self.bob.unpledge_if_unbound(self.sigil))
            del w.retired
            self.assertTrue(self.bob.unpledge_if_unbound(self.sigil))

    def test_a_reply_of_another_version_does_not_count(self):
        self.bad_reply(version=1, frozen=False)       # e.g. a re-used key's new process
        self.bad_reply(standby=True, version=1, fenced=False)

    def test_malformed_fields_do_not_count(self):
        self.bad_reply(version=False)                 # a bool is not version 0
        self.bad_reply(frozen=0)
        self.bad_reply(standby=True, fenced=None)

    def test_bool_version_is_not_version_one(self):
        self.make()
        self.net.rotate(self.X, [KeyPair.generate() for _ in range(4)])
        self.pledge()
        self.expire()
        self.patch_status(self.net.all_witnesses(self.X)[0], version=True)
        self.assertFalse(self.bob.unpledge_if_unbound(self.sigil))


if __name__ == "__main__":
    unittest.main()
