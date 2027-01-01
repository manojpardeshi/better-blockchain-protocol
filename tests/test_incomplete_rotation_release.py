"""A release while a rotation or succession is incomplete (SPEC §4 rule 3, §5.8, formal/MC_lrotz*.cfg).

At most f members frozen (f_k standby members fenced) do not hold a release: they sign UNHELD when asked with
``retired_ok``, everyone else stores the bare certificate, and it never becomes final. Whenever the rotation or
succession completes afterwards, the certificate is carried, so what was released is never voted again. A version
that really was replaced has more than f frozen, and keeps the pledge.
"""

import unittest

from sigil import Network, Wallet, model
from sigil.charter import Registry, charter_body, charter_hash
from sigil.crypto import KeyPair
from sigil.witness import Rejected, Witness
from tests.test_stale_registry_release import DEAD, Setup, StaleView


class Released(Setup):
    def bind_entry(self):
        return {"kind": "bind", "gen": 0,
                "auth": {k: self.req[k] for k in ("home", "lock", "salt", "unlock", "header")}}

    def certificates(self, w) -> list:
        rec = w.records.get(self.sigil)
        return [e for e in (rec.log if rec else []) if e["kind"] == "expired"]

    def lie(self, obj, method: str):
        """``obj`` adds the released authorisation to what it hands over: a faulty member."""
        real = getattr(obj, method)

        def call(*args, **kw):
            sig, snap = real(*args, **kw)
            return sig, dict(snap, **{self.sigil: snap.get(self.sigil, []) + [self.bind_entry()]})
        setattr(obj, method, call)

    def never_voted_again(self, members):
        for w in members:
            with self.assertRaises(Rejected):
                w.spend(self.req)
            self.assertFalse(any(v["tid"] == self.tid for v in w.status(self.sigil)["votes"]))

    def spend_elsewhere(self) -> str:
        """bob pays the coin to someone else, and alice verifies and receives it."""
        c = self.alice.address()
        refs, outs = self.bob.payment_outputs(self.usd, 10, c)
        tid = self.bob.transact(refs, outs)
        self.alice.receive(self.bob.dossier.ancestry([tid]), [model.ref(tid, 0)])
        return tid


class AFrozenMember(Released, unittest.TestCase):
    def incomplete_rotation(self, down: slice = slice(1, None)):
        self.make()
        self.old = self.net.all_witnesses(self.X)
        self.keys = [KeyPair.generate() for _ in range(4)]
        self.net.down |= {w.pk for w in self.old[down]}
        with self.assertRaises(RuntimeError):
            self.net.rotate(self.X, self.keys)
        self.net.down.clear()
        self.pledge()
        self.expire()

    def release(self):
        self.assertTrue(self.bob.unpledge_if_unbound(self.sigil))
        self.assertNotIn(self.sigil, self.bob.pledged)
        self.assertEqual(self.certificates(self.old[0]), [], "a frozen member stored something")
        for w in self.old[1:]:
            self.assertEqual([e.get("stored") for e in self.certificates(w)], [None], "bare, never final")
        self.assertIn(self.tid, self.bob.unfinished)          # signing it again stays possible
        self.assertEqual(self.bob.release_warnings, {})       # nobody runs an old build

    def test_the_rotation_completes_after_the_release_and_the_coin_moves(self):
        self.incomplete_rotation()
        self.release()
        self.assertEqual(self.net.rotate(self.X, self.keys), 1)
        new = self.net.all_witnesses(self.X)
        self.never_voted_again(new)
        tid = self.spend_elsewhere()
        self.assertNotEqual(tid, self.tid)
        self.never_voted_again(new)

    def test_paid_before_the_rotation_completes_there_is_no_second_seal(self):
        self.incomplete_rotation()
        self.release()
        tid = self.spend_elsewhere()                          # the three unfrozen members are a quorum
        self.net.rotate(self.X, self.keys)
        new = self.net.all_witnesses(self.X)
        self.assertEqual({w.status(self.sigil)["tid"] for w in new}, {tid})
        self.never_voted_again(new)

    def test_a_replay_by_the_frozen_member_is_never_voted(self):
        """The dangerous snapshot: taken before the certificate existed, by a member that lies."""
        self.incomplete_rotation()
        self.release()
        self.lie(self.old[0], "freeze")
        self.net.down.add(self.old[1].pk)                     # only one more member than needed
        self.net.rotate(self.X, self.keys)
        self.net.down.clear()
        new = self.net.all_witnesses(self.X)
        for w in new:
            self.assertEqual(w.status(self.sigil)["tid"], self.tid)    # a bare certificate drops nothing
            with self.assertRaisesRegex(Rejected, "released by a certificate"):
                w.spend(self.req)
        # The way out of that (SPEC §5.8, limitation 3): the owner signs the same transaction again.
        self.assertEqual(self.bob.complete_released(self.tid), self.tid)

    def test_statements_are_signed_only_when_asked_for(self):
        self.incomplete_rotation()
        frozen = self.old[0]
        with self.assertRaisesRegex(Rejected, "not active"):
            frozen.unheld(dict(self.req, version=0))
        for flag in (1, "true", False):
            with self.assertRaisesRegex(Rejected, "not active"):
                frozen.unheld(dict(self.req, version=0, retired_ok=flag))
        self.assertTrue(frozen.unheld(dict(self.req, version=0, retired_ok=True))["sig"])

    def test_the_history_rule_holds_for_a_frozen_member(self):
        self.make()
        self.old = self.net.all_witnesses(self.X)
        self.pledge()
        self.old[0].spend(self.req)
        self.old[0].frozen = True
        self.expire()
        with self.assertRaisesRegex(Rejected, "holds the binding"):
            self.old[0].unheld(dict(self.req, version=0, retired_ok=True))
        self.assertFalse(self.bob.unpledge_if_unbound(self.sigil))

    def test_a_silent_member_beside_a_frozen_one_keeps_the_pledge(self):
        """Only the frozen one is excused from storing the certificate."""
        self.incomplete_rotation()

        def refuse(*_a):
            raise Rejected("no")
        self.old[1].receipt = refuse
        self.assertFalse(self.bob.unpledge_if_unbound(self.sigil))
        del self.old[1].receipt
        self.assertTrue(self.bob.unpledge_if_unbound(self.sigil))

    def test_two_frozen_members_keep_the_pledge(self):
        self.incomplete_rotation(down=slice(2, None))
        self.assertEqual([w.frozen for w in self.old], [True, True, False, False])
        self.assertFalse(self.bob.unpledge_if_unbound(self.sigil))

    def test_a_version_really_replaced_keeps_the_pledge(self):
        self.make()
        self.pledge()
        old = self.net.all_witnesses(self.X)
        self.net.rotate(self.X, [KeyPair.generate() for _ in range(4)])
        self.expire()
        stale = StaleView(self.net)
        stale.registry = Registry()
        stale.registry.add_chain(self.X, self.net.registry.chain(self.X)[:1])
        stale.members[self.X] = old
        self.bob.network = stale
        self.assertFalse(self.bob.unpledge_if_unbound(self.sigil))


class AFencedStandbyMember(Released, unittest.TestCase):
    def incomplete_succession(self):
        self.make({"n": 4, "dead_man": DEAD})
        self.old = self.net.all_witnesses(self.X)
        self.committee = self.net.committee(self.X)
        cur = self.net.registry.latest(self.X)
        self.keys = [KeyPair.generate() for _ in range(4)]
        self.net.clock.advance(DEAD + 1)                      # no member answered the committee
        self.nxt = charter_body(cur["name"], 1, [k.pk for k in self.keys], charter_hash(cur))
        self.committee[0].succeed(self.nxt)                   # ... and only one signed
        self.pledge()
        self.expire()

    def test_release_then_the_succession_completes(self):
        self.incomplete_succession()
        fenced = self.committee[0]
        with self.assertRaisesRegex(Rejected, "fenced"):
            fenced.unheld(dict(self.req, version=0))
        self.assertTrue(self.bob.unpledge_if_unbound(self.sigil))
        self.assertNotIn(self.sigil, fenced.mirror)
        for m in self.committee[1:]:
            self.assertEqual([e.get("stored") for e in m.mirror[self.sigil]], [None])
        # Complete that same successor: the fenced member and two others sign, one of them lies.
        sigs, snapshots = {}, []
        self.lie(fenced, "succeed")
        for m in self.committee[:3]:
            sig, snap = m.succeed(self.nxt) if m is fenced else m.succeed(self.nxt, None)
            sigs[m.pk], _ = sig, snapshots.append(snap)
        self.net.registry.add_chain(self.X, self.net.registry.chain(self.X) + [{"body": self.nxt, "sigs": sigs}])
        new = []
        for k in self.keys:
            w = Witness(k, self.net.registry, self.net.clock)
            w.adopt(self.X, 1, snapshots)
            new.append(w)
        for w in new:
            self.assertEqual(w.status(self.sigil)["tid"], self.tid)
            with self.assertRaisesRegex(Rejected, "released by a certificate"):
                w.spend(self.req)

    def test_two_fenced_keep_the_pledge(self):
        self.incomplete_succession()
        self.committee[1].succeed(self.nxt)
        self.assertFalse(self.bob.unpledge_if_unbound(self.sigil))

    def test_a_completed_succession_keeps_the_pledge(self):
        self.incomplete_succession()
        for m in self.committee[1:]:
            m.succeed(self.nxt)
        self.assertFalse(self.bob.unpledge_if_unbound(self.sigil))

    def test_the_history_rule_holds_for_a_fenced_member(self):
        self.make({"n": 4, "dead_man": DEAD})
        m = self.net.committee(self.X)[0]
        self.pledge()
        m.mirror_bind(dict(self.req, version=0))
        cur = self.net.registry.latest(self.X)
        self.net.clock.advance(DEAD + 1)
        m.succeed(charter_body(cur["name"], 1, [KeyPair.generate().pk for _ in range(4)], charter_hash(cur)))
        self.expire()
        with self.assertRaisesRegex(Rejected, "holds the binding"):
            m.unheld(dict(self.req, version=0, retired_ok=True))


class ADeadPledgeWithNoPendingEntry(Released, unittest.TestCase):
    """A wallet state that holds a pledge and lost the transaction behind it: no certificate can be had (no
    header, and none for a transition a member ever held), so the death proof is the only way out."""

    def dead(self, voters: int = 3):
        """bob's transition is dead: his home voted it, and a rival of another of its inputs was sealed."""
        self.net = Network()
        self.X = self.net.create_constellation("orion")
        self.Y = self.net.create_constellation("vega")
        self.alice = Wallet("alice", self.net, self.X)
        self.bob = Wallet("bob", self.net, self.X)
        self.bob._bound_elsewhere = lambda *a: False          # signs the rival too
        usd = self.alice.issue("USD", 100)
        eur = self.alice.issue("EUR", 100, home=self.Y)
        for asset in (usd, eur):
            tid = self.alice.transact(*self.alice.payment_outputs(asset, 100, self.bob.address()))
            self.bob.receive(self.alice.dossier.ancestry([tid]), [model.ref(tid, 0)])
        by = {h["parcel"]["asset"]: h for h in self.bob.holdings.values()}
        self.sigil, other = by[usd]["sigil"], by[eur]["sigil"]
        to = self.alice.address()
        refs, outs = self.bob.payment_outputs(eur, 100, to)
        rival_h, rival_b, _ = self.bob.prepare(refs, outs)
        rival_u = self.bob.authorise(rival_h, rival_b)
        seal_of_rival = (rival_h, rival_b, rival_u)
        self.bob.pledged.clear()
        self.bob.pending.clear()
        a_refs, a_outs = [by[usd]["ref"], by[eur]["ref"]], []
        for asset in (usd, eur):
            a_outs += self.bob.payment_outputs(asset, 100, to)[1]
        header, body, tid = self.bob.prepare(a_refs, a_outs)
        unlocks = self.bob.authorise(header, body)
        p = by[usd]["parcel"]
        req = {"sigil": self.sigil, "header": header, "home": self.X, "lock": p["lock"], "salt": p["salt"],
               "unlock": unlocks[self.sigil]}
        for w in self.net.witnesses(self.X)[:voters]:
            w.spend(req)
        self.bob.seal(rival_h, rival_b, seal_of_rival[2])
        self.tid = tid
        self.bob.pledged.pop(other, None)
        del self.bob.pending[tid]                             # the state that lost it
        self.expire()

    def test_it_is_aborted_by_the_death_proof(self):
        for voters in (3, 1):
            with self.subTest(voters=voters):
                self.dead(voters)
                self.assertFalse(self.bob.unpledge_if_unbound(self.sigil))
                self.assertEqual(self.bob.release_expired_pledges(), [self.sigil])
                self.assertNotIn(self.sigil, self.bob.pledged)
                held = next(h for h in self.bob.holdings.values() if h["sigil"] == self.sigil)
                self.assertEqual(held["gen"], 1)
                tid = self.bob.transact(*self.bob.payment_outputs(held["parcel"]["asset"], 100, self.alice.address()))
                self.assertIn(tid, self.bob.completed + list(self.bob.dossier.transitions))

    def test_one_not_dead_keeps_the_pledge(self):
        self.make()
        self.pledge()
        self.net.all_witnesses(self.X)[0].spend(self.req)
        del self.bob.pending[self.tid]
        self.expire()
        self.assertEqual(self.bob.release_expired_pledges(), [])
        self.assertIn(self.sigil, self.bob.pledged)


if __name__ == "__main__":
    unittest.main()
