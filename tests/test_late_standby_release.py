"""A release hears only from members of the current version (SPEC §4 rule 3, §5.5).

A successor committee's standby member takes whatever verifiable snapshots its operator hands it, and it may be
handed them late: after a RotationIncomplete, or by an operator that lost the handover and collected FREEZE
snapshots again from another quorum. Such a quorum can hold a binding that the members of the version never
adopted. A standby member that has not entered standby yet answers STATUS with nothing, so the wallet used to
release the pledge, and the late STANDBY then brought the released payment back: its successor adopted it from
the mirror log and sealed it (the trace of formal/MC_lrotp_standby_mutant.cfg). The wallet now releases only
once every member of the current version says it stands by (or is a member) of exactly that version.
"""

import unittest

from sigil import KeyPair, Network, Wallet, model
from sigil.proofs import verify_seal
from sigil.succession import Standby
from sigil.witness import CONTESTED, Rejected, Witness

DEAD = 100


class LateStandbyNetwork(Network):
    """Standby members of a new version do not enter at install: the test enters them by hand, as an operator
    completing a ``RotationIncomplete`` does."""

    late = False

    def _stand_by(self, cid, version, ckeys, snapshots, standby_cls=Standby, checkpoint=None):
        if not self.late:
            return super()._stand_by(cid, version, ckeys, snapshots, standby_cls, checkpoint)
        return [standby_cls(kp, self.registry, self.clock) for kp in ckeys]


class Trace:
    """v0 = {h1..h4}; v1 = {h5} with committee {k1}. h1 alone votes alice's payment and is left out of the
    handover that v1's member adopts."""

    def __init__(self):
        self.net = LateStandbyNetwork()
        self.X = self.net.create_constellation("x", 4)
        self.alice, self.bob = Wallet("alice", self.net, self.X), Wallet("bob", self.net, self.X)
        self.usd = self.alice.issue("USD", 100)
        self.sigil = next(h["sigil"] for h in self.alice.holdings.values())
        refs, outs = self.alice.payment_outputs(self.usd, 10, self.bob.address())
        self.header, self.body, self.tid = self.alice.prepare(refs, outs)
        unlocks = self.alice.authorise(self.header, self.body)
        p = self.alice.dossier.output(self.body["inputs"][0])
        self.req = {"sigil": self.sigil, "header": self.header, "home": self.X, "lock": p["lock"],
                    "salt": p["salt"], "unlock": unlocks[self.sigil]}
        self.h1 = self.net.all_witnesses(self.X)[0]
        self.h1.spend(self.req)                                          # h1 alone ever sees the request
        self.net.down.add(self.h1.pk)                                    # and is left out of the handover
        self.k1 = KeyPair.generate()
        self.h5 = KeyPair.generate()
        self.net.late = True                                             # k1 is not reached at install
        self.net.rotate(self.X, [self.h5], successor={"keys": [self.k1], "dead_man": DEAD})
        self.net.down.discard(self.h1.pk)
        self.standby = self.net.committees[self.X][0]
        self.net.clock.advance(10_000)                                   # the authorisation expires

    def late_snapshots(self):
        """The handover as an operator collects it again: FREEZE for the same signed successor, this time with h1."""
        nxt = self.net.registry.latest(self.X)
        old = self.net.retired[self.X]
        return [w.freeze(nxt)[1] for w in old[:3]]

    def enter_late(self):
        self.standby.enter(self.X, 1, self.late_snapshots())

    def take_over(self):
        """v1's member dies and the committee signs v2 = {k1}, which adopts from the mirror log."""
        self.net.late = False
        self.net.down.update(w.pk for w in self.net.all_witnesses(self.X))
        self.standby.probe(self.net.witnesses(self.X))
        self.net.clock.advance(DEAD + 1)
        self.net.succeed(self.X, [self.k1])
        return self.net.all_witnesses(self.X)[0]


class ALateStandbyDoesNotReviveAReleasedPledge(unittest.TestCase):
    def test_the_release_waits_for_every_standby_member_to_stand_by_the_version(self):
        t = Trace()
        self.assertEqual(t.alice.release_expired_pledges(), [], "released although k1 had not entered standby")
        self.assertIn(t.sigil, t.alice.pledged)
        t.enter_late()
        self.assertFalse(t.alice.unpledge_if_unbound(t.sigil))           # now it shows the binding
        self.assertIn(t.sigil, t.alice.pledged)

    def test_a_payment_that_completes_after_a_late_standby_was_never_reported_failed(self):
        """The whole trace: the successor still completes the payment, and the wallet still held it open."""
        t = Trace()
        self.assertFalse(t.alice.unpledge_if_unbound(t.sigil))
        t.enter_late()
        new = t.take_over()
        vote = new.spend(t.req)
        self.assertTrue(verify_seal(model.seal_from_votes([vote]), t.net.registry))
        self.assertIn(t.sigil, t.alice.pledged, "the wallet had concluded this payment dead")

    def test_without_the_binding_the_pledge_is_released_once_the_standby_has_entered(self):
        """The rule costs no liveness beyond the late STANDBY itself: the handover v1's member adopted."""
        t = Trace()
        self.assertFalse(t.alice.unpledge_if_unbound(t.sigil))
        nxt = t.net.registry.latest(t.X)
        t.standby.enter(t.X, 1, [w.freeze(nxt)[1] for w in t.net.retired[t.X][1:]])   # h1 left out again
        self.assertEqual(t.alice.release_expired_pledges(), [t.sigil])
        t.enter_late()                                                   # a retried STANDBY changes nothing
        self.assertEqual(t.standby.status(t.sigil)["bindings"], [])
        new = t.take_over()
        with self.assertRaises(Rejected):
            new.spend(t.req)

    def test_a_standby_member_that_never_entered_answers_no_status(self):
        t = Trace()
        with self.assertRaisesRegex(Rejected, "not standing by"):
            t.standby.status(t.sigil)


class AReusedKeyThatHasNotAdoptedIsNotYetAMember(unittest.TestCase):
    """The same hole on the witness side: a re-used key that did not sign waits for ADOPT (RotationIncomplete)
    and meanwhile still answers STATUS from the old version."""

    def test_the_release_waits_for_it(self):
        net = Network()
        X = net.create_constellation("x", 4)
        alice, bob = Wallet("alice", net, X), Wallet("bob", net, X)
        usd = alice.issue("USD", 100)
        sigil = next(h["sigil"] for h in alice.holdings.values())
        header, body, _tid = alice.prepare(*alice.payment_outputs(usd, 10, bob.address()))
        alice.authorise(header, body)
        old = net.all_witnesses(X)
        kept, joiner = old[1], KeyPair.generate()
        nxt_keys = [kept.kp, joiner]
        net.rotate(X, nxt_keys)
        net.members[X][0] = kept                  # the re-used key's process still serves version 0
        kept.frozen, kept.frozen_for = False, None
        self.assertEqual((kept.cid, kept.version), (X, 0))
        net.clock.advance(10_000)
        self.assertFalse(alice.unpledge_if_unbound(sigil))
        self.assertIn(sigil, alice.pledged)
        net.members[X][0] = w = Witness(kept.kp, net.registry, net.clock)
        w.join(X, 1)                              # once it is a member of the version, the release goes through
        self.assertEqual(alice.release_expired_pledges(), [sigil])


class OldStandby(Standby):
    """A standby daemon from before this rule: asked for STATUS before STANDBY, it answers "no binding"."""

    def status(self, sigil, gen=None):
        return super().status(sigil, gen) if self.cid is not None else {"bindings": []}


class OlderDaemonsAndVersions(unittest.TestCase):
    def test_a_new_wallet_keeps_the_pledge_whatever_an_old_standby_daemon_answers(self):
        t = Trace()
        old = OldStandby(t.k1, t.net.registry, t.net.clock)
        t.net.committees[t.X] = [old]
        self.assertEqual(old.status(t.sigil), {"bindings": []})
        self.assertFalse(t.alice.unpledge_if_unbound(t.sigil))
        self.assertIn(t.sigil, t.alice.pledged)

    def test_a_standby_member_still_at_the_previous_version_keeps_the_pledge(self):
        """It signed nothing, so it is not fenced, and it answers from its old mirror log until it enters."""
        net = LateStandbyNetwork()
        keys = [KeyPair.generate() for _ in range(4)]
        X = net.create_constellation("x", 4, successor={"keys": keys, "dead_man": DEAD})
        alice, bob = Wallet("alice", net, X), Wallet("bob", net, X)
        usd = alice.issue("USD", 100)
        sigil = next(h["sigil"] for h in alice.holdings.values())
        alice.authorise(*alice.prepare(*alice.payment_outputs(usd, 10, bob.address()))[:2])
        behind = net.committees[X][3]
        net.down.add(behind.pk)                          # away while the home rotates
        net.late = True
        net.rotate(X, [KeyPair.generate() for _ in range(4)], successor={"keys": keys, "dead_man": DEAD})
        net.down.discard(behind.pk)
        for m in net.committees[X][:3]:
            m.enter(X, 1, [])
        net.committees[X][3] = behind
        self.assertEqual((behind.membership(), behind.retired()), ((X, 0), False))
        net.clock.advance(10_000)
        self.assertFalse(alice.unpledge_if_unbound(sigil))
        behind.enter(X, 1, [])
        self.assertTrue(alice.unpledge_if_unbound(sigil))


class Forger(Witness):
    """A faulty member that hands over, with its FREEZE snapshot, authorisations it was shown and never bound."""

    seen: list = []

    def freeze(self, next_charter, checkpoint=None):
        sig, snap = super().freeze(next_charter, checkpoint)
        for req in self.seen:
            auth = {k: req[k] for k in ("home", "lock", "salt", "unlock", "header")}
            gen = dict((s, g) for s, g in req["header"]["inputs"])[req["sigil"]]
            snap.setdefault(req["sigil"], []).append({"kind": "bind", "gen": gen, "auth": auth})
        return sig, snap


class WhatAFaultyMemberCanPutIntoAHandover(unittest.TestCase):
    """An ADOPT cannot tell a forger's copy of a real authorisation from the one copy of a binding a single
    honest member voted, so it keeps it unless a release certificate voids it (SPEC §5.8;
    tests/test_release_certificate.py)."""

    def setUp(self):
        self.net = Network()
        self.X = self.net.create_constellation("x", 4, byzantine={3: Forger})
        self.alice, self.bob = Wallet("alice", self.net, self.X), Wallet("bob", self.net, self.X)
        self.usd = self.alice.issue("USD", 100)
        self.sigil = next(h["sigil"] for h in self.alice.holdings.values())
        refs, outs = self.alice.payment_outputs(self.usd, 10, self.bob.address())
        header, body, self.tid = self.alice.prepare(refs, outs)
        unlocks = self.alice.authorise(header, body)
        p = self.alice.dossier.output(body["inputs"][0])
        self.req = {"sigil": self.sigil, "header": header, "home": self.X, "lock": p["lock"],
                    "salt": p["salt"], "unlock": unlocks[self.sigil]}
        Forger.seen = [self.req]                       # shown to the faulty member only
        self.net.clock.advance(10_000)

    def rotate(self, compact=True):
        self.net.rotate(self.X, [KeyPair.generate() for _ in range(4)], compact=compact)
        return self.net.all_witnesses(self.X)

    def replay(self, members):
        votes = []
        for w in members:
            try:
                votes.append(w.spend(self.req))
            except Rejected:
                pass
        return votes

    def release_as_an_older_wallet(self):
        """A wallet from before release certificates: it asks STATUS and forgets the pledge."""
        self.alice._certify = lambda *a: True
        self.assertTrue(self.alice.unpledge_if_unbound(self.sigil))

    def test_a_replayed_authorisation_does_not_revive_a_released_payment(self):
        self.assertTrue(self.alice.unpledge_if_unbound(self.sigil))
        new = self.rotate()
        for w in new:
            self.assertIsNone(w.status(self.sigil)["tid"])
        self.assertEqual(self.replay(new), [])

    def test_nor_in_any_later_version(self):
        """The certificate travels with every hand-over, so it also meets a replay made rotations later."""
        Forger.seen = []
        self.assertTrue(self.alice.unpledge_if_unbound(self.sigil))
        self.net.rotate(self.X, [KeyPair.generate() for _ in range(4)])
        members = [w.kp for w in self.net.all_witnesses(self.X)]
        forger = Forger(members[3], self.net.registry, self.net.clock)
        forger.join(self.X, 1)
        forger.records = self.net.members[self.X][3].records
        self.net.members[self.X][3] = forger
        Forger.seen = [self.req]
        for version in (2, 3):
            new = self.rotate()
            self.assertEqual(self.replay(new), [])

    def test_an_older_wallet_that_leaves_no_certificate_is_still_exposed(self):
        self.release_as_an_older_wallet()
        new = self.rotate()
        votes = self.replay(new)
        self.assertEqual(len(votes), 4)
        self.assertTrue(verify_seal(model.seal_from_votes(votes), self.net.registry))

    def test_a_coin_used_again_before_the_handover_is_contested_not_revived(self):
        self.release_as_an_older_wallet()
        self.alice.pay(self.bob, self.usd, 7)
        new = self.rotate(compact=False)        # (a checkpointed sigil would ignore the evidence altogether)
        for w in new:
            self.assertEqual(w.status(self.sigil)["tid"], CONTESTED)
        self.assertEqual(self.replay(new), [])
        self.assertEqual(self.bob.balance(self.usd), 7)

    def test_with_a_certificate_the_coin_used_again_is_not_even_contested(self):
        self.assertTrue(self.alice.unpledge_if_unbound(self.sigil))
        self.alice.pay(self.bob, self.usd, 7)
        new = self.rotate(compact=False)
        for w in new:
            self.assertNotEqual(w.status(self.sigil)["tid"], CONTESTED)
        self.assertEqual(self.replay(new), [])
        self.assertEqual(self.bob.balance(self.usd), 7)

    def test_it_cannot_forge_a_transition_the_owner_did_not_sign(self):
        forged = dict(self.req, unlock=dict(self.req["unlock"], expires=self.req["unlock"]["expires"] + 10**6))
        Forger.seen = [forged]
        for w in self.rotate():
            self.assertIsNone(w.status(self.sigil)["tid"])


if __name__ == "__main__":
    unittest.main()
