"""MIRROR and the authorisation's expiry (SPEC §5.5): a released pledge stays released across a succession.

A standby member stores a NEW binding only while its authorisation is live, or on a seal of exactly that
binding by its own version (the evidence of SPEC §5.1 step 4a). Before this rule MIRROR checked no expiry:
anyone holding an expired authorisation that no one had ever seen could push it to a standby member after the
wallet had released the pledge (SPEC §4 rule 3), and a successor would adopt it and seal it.
"""

import unittest

from sigil import KeyPair, Network, Wallet, model
from sigil.locks import empty_unlock, sign_unlock
from sigil.proofs import verify_seal
from sigil.succession import Standby
from sigil.wallet import mirror_acks
from sigil.witness import CONTESTED, Rejected, Unsupported

DEAD = 100
EXPIRED = "authorisation expired"


class World:
    """A four-member home with a four-member successor committee; alice holds 100 USD and signs a payment
    of 10 to bob that no member and no standby member ever sees."""

    def __init__(self, standby_cls=None):
        self.net = Network()
        self.X = self.net.create_constellation("x", 4, successor={"n": 4, "dead_man": DEAD})
        if standby_cls is not None:
            self.net.committees[self.X] = self.net._stand_by(
                self.X, 0, [m.kp for m in self.net.committees[self.X]], [], standby_cls=standby_cls)
        self.alice, self.bob = Wallet("alice", self.net, self.X), Wallet("bob", self.net, self.X)
        self.usd = self.alice.issue("USD", 100)
        self.sigil = next(h["sigil"] for h in self.alice.holdings.values())
        refs, outs = self.alice.payment_outputs(self.usd, 10, self.bob.address())
        self.header, self.body, self.tid = self.alice.prepare(refs, outs)
        self.unlocks = self.alice.authorise(self.header, self.body)
        p = self.alice.dossier.output(self.body["inputs"][0])
        self.req = {"sigil": self.sigil, "header": self.header, "home": self.X, "lock": p["lock"],
                    "salt": p["salt"], "unlock": self.unlocks[self.sigil]}

    def expire(self):
        self.net.clock.advance(10_000)

    def mreq(self, req=None, **extra):
        r = req or self.req
        out = {k: r[k] for k in ("sigil", "header", "home", "lock", "salt", "unlock")}
        out["version"] = self.net.registry.latest(self.X)["version"]
        out.update(extra)
        return out

    def standbys(self):
        return self.net.committee(self.X)

    def mirror(self, members=None, **extra):
        """MIRROR at ``members``; the acks, and the refusals' texts."""
        acks, refused = [], []
        for m in self.standbys() if members is None else members:
            try:
                acks.append(m.mirror_bind(self.mreq(**extra)))
            except Rejected as e:
                refused.append(str(e))
        return acks, refused

    def holders(self):
        return [m for m in self.standbys() if [0, self.tid] in m.status(self.sigil)["bindings"]]

    def succeed(self, successor=None):
        old = [w.pk for w in self.net.all_witnesses(self.X)]
        self.net.down.update(old)
        for m in self.standbys():
            m.probe(self.net.witnesses(self.X))
        self.net.clock.advance(DEAD + 1)
        self.net.succeed(self.X, [KeyPair.generate() for _ in range(4)], successor=successor)
        return self.net.all_witnesses(self.X)

    def vote_all(self, members, req=None, **extra):
        r = dict(req or self.req, **extra)
        acks = mirror_acks(self.net, r)
        if acks:
            r["mirror"] = acks
        votes, refused = [], []
        for w in members:
            try:
                votes.append(w.spend(r))
            except Rejected as e:
                refused.append(str(e))
        return votes, refused

    def seal(self, down=()):
        """Seal the payment at the members not in ``down`` (mirrored as usual)."""
        self.net.down.update(down)
        votes, refused = self.vote_all(self.net.witnesses(self.X))
        self.net.down.difference_update(down)
        seal = model.seal_from_votes(votes)
        assert verify_seal(seal, self.net.registry), refused
        return seal


class ReleasedStaysReleased(unittest.TestCase):
    def test_a_released_payment_is_not_revived_by_a_mirror_and_a_succession(self):
        w = World()
        w.expire()
        self.assertEqual(w.alice.release_expired_pledges(), [w.sigil])      # the real release path (rule 3)
        self.assertNotIn(w.sigil, w.alice.pledged)
        acks, refused = w.mirror()                                          # anyone who kept the request
        new = w.succeed()
        votes, _ = w.vote_all(new)
        self.assertEqual(votes, [], "the payment the wallet concluded dead was voted again by the successor")
        for m in new:
            self.assertIsNone(m.status(w.sigil)["tid"])
        self.assertEqual(acks, [])
        self.assertEqual(refused, [EXPIRED] * 4)
        # The coin is the owner's again, under the successor.
        w.alice.pay(w.bob, w.usd, 10)
        self.assertEqual(w.bob.balance(w.usd), 10)

    def test_a_standby_member_that_does_not_answer_keeps_the_pledge(self):
        """It might hold the binding, or take it while still live by a slower clock: rule 3 needs every answer."""
        w = World()
        w.net.down.add(w.standbys()[0].pk)
        w.expire()
        self.assertFalse(w.alice.unpledge_if_unbound(w.sigil))
        self.assertIn(w.sigil, w.alice.pledged)

    def test_the_same_through_a_cooperative_rotation_and_a_later_succession(self):
        w = World()
        w.expire()
        self.assertEqual(w.alice.release_expired_pledges(), [w.sigil])
        self.assertEqual(w.mirror()[0], [])
        w.net.rotate(w.X, [KeyPair.generate() for _ in range(4)], successor={"n": 4, "dead_man": DEAD})
        self.assertEqual(w.mirror()[1], [EXPIRED] * 4)                      # the new committee, new version
        new = w.succeed()
        self.assertEqual(w.vote_all(new)[0], [])


class LegitimateMirrorsSurvive(unittest.TestCase):
    """Every binding a member could hold was mirrored while live, so none of this changes for it."""

    def test_a_mirrored_binding_is_acknowledged_again_after_expiry_and_survives_succession(self):
        w = World()
        first, _ = w.mirror()
        w.expire()
        self.assertEqual(w.mirror(), (first, []))                  # stored: acked again, the same ack
        self.assertFalse(w.alice.unpledge_if_unbound(w.sigil))     # they hold it: the pledge stays
        new = w.succeed()
        for m in new:
            self.assertEqual(m.status(w.sigil)["tid"], w.tid)
        votes, refused = w.vote_all(new)                            # an expired authorisation, a binding held
        self.assertEqual(len(votes), 4, refused)

    def test_a_sealed_payment_is_healed_after_expiry_with_a_standby_that_missed_it(self):
        """The late bind (SPEC §5.1 step 4a) in a home with a committee: the member that was away binds on the
        short seal, and needs acks to vote; a standby member that never stored the binding takes it on the
        same seal."""
        w = World()
        late_w, late_m = w.net.all_witnesses(w.X)[-1], w.standbys()[-1]
        w.net.down.add(late_m.pk)
        seal = w.seal(down={late_w.pk})
        w.net.down.discard(late_m.pk)
        w.expire()
        w.net.down.add(w.standbys()[0].pk)            # a quorum of three must include the one that missed it
        self.assertEqual(w.mirror([late_m])[1], [EXPIRED])
        votes, refused = w.vote_all([late_w], seal=seal)
        self.assertEqual(len(votes), 1, refused)
        self.assertIn([0, w.tid], late_m.status(w.sigil)["bindings"])

    def test_a_standby_taken_over_by_handover_needs_no_live_authorisation(self):
        w = World()
        w.seal()
        w.expire()
        w.net.rotate(w.X, [KeyPair.generate() for _ in range(4)], successor={"n": 4, "dead_man": DEAD})
        self.assertEqual(len(w.holders()), 4)                       # STANDBY keeps the evidence, however old
        self.assertEqual(w.mirror()[1], [])

    def test_the_life_is_inclusive_like_spend(self):
        w = World()
        expires = w.unlocks[w.sigil]["expires"]
        a, b = w.standbys()[:2]
        w.net.clock.t = expires
        self.assertEqual(w.mirror([a])[1], [])
        w.net.clock.t = expires + 1
        self.assertEqual(w.mirror([b])[1], [EXPIRED])
        self.assertEqual(b.status(w.sigil)["bindings"], [])


class RedTeam(unittest.TestCase):
    """An expired authorisation nobody saw, pushed with something that looks like evidence."""

    def setUp(self):
        self.w = World()
        self.w.expire()

    def refused(self, seal):
        acks, refused = self.w.mirror(seal=seal)
        self.assertEqual((acks, refused), ([], [EXPIRED] * 4))
        self.assertEqual(self.w.holders(), [])

    def forged(self, keys, sigil=None, gen=0, tid=None, version=0, cid=None):
        votes = []
        for kp in keys:
            v = {"constellation": cid or self.w.X, "version": version, "witness": kp.pk,
                 "sigil": sigil or self.w.sigil, "gen": gen, "tid": tid or self.w.tid, "time": 1}
            v["sig"] = kp.sign("vote", model.vote_payload(v))
            votes.append(v)
        return model.seal_from_votes(votes)

    def members(self, n=3):
        return [m.kp for m in self.w.net.all_witnesses(self.w.X)][:n]

    def test_no_evidence_and_junk(self):
        for junk in (None, 7, "seal", [], {}, {"votes": 1}, {"constellation": self.w.X}):
            self.refused(junk)

    def test_a_short_seal(self):
        self.refused(self.forged(self.members(2)))

    def test_one_vote_counted_thrice(self):
        self.refused(self.forged(self.members(1) * 3))

    def test_strangers_keys(self):
        self.refused(self.forged([KeyPair.generate() for _ in range(4)]))

    def test_the_committees_own_keys_are_not_members(self):
        self.refused(self.forged([m.kp for m in self.w.standbys()]))

    def test_a_seal_of_another_binding(self):
        for kw in ({"tid": "ab" * 32}, {"gen": 1}, {"sigil": "cd" * 32}):
            self.refused(self.forged(self.members(), **kw))
        relabelled = dict(self.forged(self.members(), tid="ab" * 32), tid=self.w.tid)
        self.refused(relabelled)                                    # the votes are signed over the tid

    def test_another_version_or_home(self):
        self.refused(self.forged(self.members(), version=1))
        self.refused(self.forged(self.members(), cid="ee" * 32))
        other = self.w.net.create_constellation("y", 4)
        self.refused(self.forged([m.kp for m in self.w.net.all_witnesses(other)], cid=other))

    def test_an_oversized_seal(self):
        self.refused(dict(self.forged(self.members()), pad="x" * (64 << 10)))

    def test_across_versions(self):
        """A quorum of version 0 keys forges nothing for version 1's committee."""
        keys = self.members()
        self.w.net.rotate(self.w.X, [KeyPair.generate() for _ in range(4)], successor={"n": 4, "dead_man": DEAD})
        self.refused(None)
        self.refused(self.forged(keys, version=0))
        self.refused(self.forged(keys, version=1))

    def test_a_seal_that_really_has_a_quorum_is_evidence(self):
        """(With the owner's authorisation: only a faulty quorum could make this for a released transition.)"""
        acks, refused = self.w.mirror(seal=self.forged(self.members()))
        self.assertEqual((len(acks), refused), (4, []))

    def test_time_and_the_cap_are_checked_before_the_evidence(self):
        live = World()
        for i in range(4):                   # four other transitions at this generation, live ones
            body = dict(live.body, memo=str(i))
            header = model.header([[live.sigil, 0]], body)
            tid = model.transition_id(header)
            exp = int(live.net.clock()) + 600
            u = empty_unlock(exp)
            pk = live.req["lock"]["pk"]
            u["sigs"][pk] = sign_unlock(live.alice.keys[pk], live.sigil, tid, exp)
            self.assertEqual(live.mirror(req=None, header=header, unlock=u)[1], [])
        live.expire()
        self.assertEqual(live.mirror()[1], ["too many transitions mirrored at this generation"] * 4)


class AHolderWithoutItsPledge(unittest.TestCase):
    """SPEC §4 rule 6 asks the members only. A holder whose pledge is gone (a restored backup) may sign a second
    transition while standby members alone hold the first. That is never two seals (§8 Lemma 1 across versions),
    and refusing would freeze the coin: nothing but the lost transition could ever move it."""

    def setUp(self):
        self.w = World()
        self.first = self.w.mirror(self.w.standbys()[:2])[0]       # standby members alone hold it
        self.w.alice.pledged.clear()                              # the backup predates the authorisation
        self.w.alice.pending.clear()
        self.w.expire()

    def second(self):
        """Another payment of the same coin at the same generation, as ``authorise`` allows it now."""
        w = self.w
        header, body, tid = w.alice.prepare(*w.alice.payment_outputs(w.usd, 20, w.bob.address()))
        unlocks = w.alice.authorise(header, body)
        return header, body, tid, dict(w.req, header=header, unlock=unlocks[w.sigil])

    def states(self, members):
        return {m.status(self.w.sigil)["tid"] for m in members}

    def test_the_coin_still_moves_and_the_first_is_never_sealed(self):
        w = self.w
        self.assertEqual(len(self.first), 2)
        header, body, tid, req = self.second()
        unlocks = {w.sigil: req["unlock"]}
        (seal,) = w.alice.seal(header, body, unlocks)              # no member holds the first: all vote the second
        w.alice.finalise(header, body, unlocks)
        self.assertEqual(len(seal["votes"]), 4)
        self.assertEqual(w.alice.balance(w.usd), 80)
        new = w.succeed()                                          # inherits both bindings
        self.assertEqual(w.vote_all(new)[0], [], "the first transition got a vote: two seals for one coin")
        self.assertTrue(verify_seal(seal, w.net.registry))

    def test_a_succession_before_the_second_is_voted_seals_at_most_one_of_them(self):
        """The second reached the committee but no member: the successor finds both and seals neither."""
        w = self.w
        _header, _body, _tid, req = self.second()
        self.assertEqual(len(mirror_acks(w.net, req)), 4)
        new = w.succeed()
        self.assertEqual(self.states(new), {CONTESTED})
        self.assertEqual(w.vote_all(new)[0] + w.vote_all(new, req)[0], [])

    def test_once_a_successor_holds_the_first_the_guard_sees_it(self):
        """After the takeover the members themselves report the binding (rule 6 as it stands)."""
        w = self.w
        new = w.succeed()
        self.assertEqual(self.states(new), {w.tid})
        with self.assertRaisesRegex(ValueError, "already bound"):
            self.second()


class OldStandby(Standby):
    """A standby member from before this rule: its clock check is off."""

    def mirror_bind(self, req):
        clock, self.clock = self.clock, lambda: 0
        try:
            return super().mirror_bind({k: v for k, v in req.items() if k != "seal"})
        finally:
            self.clock = clock

    def unheld(self, req):       # nor does it know release certificates (SPEC §5.8)
        raise Unsupported("unknown method 'unheld'")

    def expire(self, sigil, cert):
        raise Unsupported("unknown method 'expire'")


class MixedVersions(unittest.TestCase):
    """The request key ``seal`` is additive; the acks are unchanged bytes."""

    def test_old_wallet_new_standby_live_and_late(self):
        """An old wallet sends no ``seal`` to MIRROR. Live requests are as before; only a NEW binding after expiry
        is refused, and the members that already hold it (a quorum held it before any vote) still acknowledge."""
        w = World()
        seal = w.seal(down={w.net.all_witnesses(w.X)[-1].pk})
        w.expire()
        r = dict(w.req, seal=seal)
        old_acks = w.mirror()[0]                                   # without the seal, as an old wallet asks
        self.assertEqual(len(old_acks), 4)
        self.assertEqual(w.net.all_witnesses(w.X)[-1].spend(dict(r, mirror=old_acks))["tid"], w.tid)

    def test_new_wallet_old_standby_succession_still_completes(self):
        w = World(standby_cls=OldStandby)
        seal = w.seal()
        w.expire()
        self.assertEqual(w.mirror(seal=seal)[1], [])
        new = w.succeed()
        self.assertEqual(len(w.vote_all(new)[0]), 4)

    def test_one_new_honest_standby_quorum_is_what_the_fix_needs(self):
        """Old standby members still store a replay, so a committee is only protected once no honest member of it
        is old: stated in SPEC §5.5 and WIRE.md."""
        w = World(standby_cls=OldStandby)
        w.expire()
        self.assertEqual(w.alice.release_expired_pledges(), [w.sigil])
        self.assertEqual(len(w.mirror()[0]), 4)
        self.assertEqual(len(w.vote_all(w.succeed())[0]), 4)


if __name__ == "__main__":
    unittest.main()
