"""The charter's ``evidence`` flag and STATUS evidence of standby members (SPEC §3.7, §4 rule 3b, §5.3).

A charter that carries ``evidence: true`` declares that every member of the version serves STATUS
evidence, so a wallet sets aside an evidence-less report of that home by default (the same count as rule
3a) without a holder-side ``cli evidence --require``. A charter without the key is hashed and read exactly
as before. A standby member's STATUS with ``gen`` returns the authorisation behind each mirrored binding.
"""

import unittest
from unittest import mock

from sigil import KeyPair, Network, Wallet
from sigil.charter import charter_body, charter_hash, constellation_id, serves_evidence, verify_chain
from sigil.server import _gate_evidence
from sigil.witness import MAX_STATUS_AUTHS
from tests.adversary import fabricator
from tests.test_status_evidence import BLOCKED, Scene as _Scene
from tests.test_succession import Home


class Scene(_Scene):
    def __init__(self, n=4, byz=None, evidence=False):
        self.net = Network()
        self.X = self.net.create_constellation("x", n, byzantine=byz or {}, evidence=evidence or None)
        self.members = self.net.all_witnesses(self.X)
        self.alice, self.bob = Wallet("alice", self.net, self.X), Wallet("bob", self.net, self.X)
        self.usd = self.alice.issue("USD", 100)
        h = next(iter(self.alice.holdings.values()))
        self.sigil, self.parcel = h["sigil"], h["parcel"]
        self.refs = [h["ref"] for h in self.alice.holdings.values()]
        for m in self.members:
            if hasattr(m, "coin"):
                m.coin = {"home": self.X, "lock": self.parcel["lock"], "salt": self.parcel["salt"]}


class CharterFormat(unittest.TestCase):
    PKS = ["aa" * 32, "bb" * 32, "cc" * 32, "dd" * 32]

    def test_a_charter_without_the_flag_is_hashed_as_before(self):
        body = charter_body("x", 0, self.PKS, None)
        self.assertEqual(set(body), {"name", "version", "witnesses", "prev"})
        self.assertEqual(constellation_id(body), constellation_id(charter_body("x", 0, self.PKS, None, None, None, None)))
        flagged = charter_body("x", 0, self.PKS, None, evidence=True)
        self.assertIs(flagged["evidence"], True)
        self.assertNotEqual(constellation_id(flagged), constellation_id(body))
        self.assertTrue(serves_evidence(flagged) and not serves_evidence(body))

    def test_the_flag_is_true_or_absent(self):
        with self.assertRaises(ValueError):
            charter_body("x", 0, self.PKS, None, evidence=False)
        for bad in (False, 1, "true", None):
            body = dict(charter_body("x", 0, self.PKS, None), evidence=bad)
            self.assertFalse(verify_chain(constellation_id(body), [{"body": body, "sigs": {}}]), bad)
        ok = charter_body("x", 0, self.PKS, None, evidence=True)
        self.assertTrue(verify_chain(constellation_id(ok), [{"body": ok, "sigs": {}}]))

    def test_rotation_and_succession_carry_the_flag(self):
        net = Network()
        X = net.create_constellation("x", 4, evidence=True, successor={"n": 4, "dead_man": 100})
        self.assertTrue(serves_evidence(net.registry.latest(X)))
        net.rotate(X, [KeyPair.generate() for _ in range(4)])
        self.assertTrue(serves_evidence(net.registry.latest(X)))
        net.rotate(X, [KeyPair.generate() for _ in range(4)], evidence=False)
        self.assertFalse(serves_evidence(net.registry.latest(X)))
        net.rotate(X, [KeyPair.generate() for _ in range(4)], evidence=True)
        self.assertTrue(serves_evidence(net.registry.latest(X)))
        self.assertNotEqual(charter_hash(net.registry.latest(X)), charter_hash(net.registry.charter(X, 0)))

    def test_a_flag_needs_every_new_member_to_announce_the_feature(self):
        new = [mock.Mock(features=["checkpoint", "evidence"]), mock.Mock(features=["checkpoint"])]
        cur = charter_body("x", 0, self.PKS, None, evidence=True)
        with self.assertRaisesRegex(RuntimeError, "evidence feature"):
            _gate_evidence(cur, None, new)          # carried over: refused
        with self.assertRaisesRegex(RuntimeError, "evidence feature"):
            _gate_evidence(charter_body("x", 0, self.PKS, None), True, new)
        self.assertIsNone(_gate_evidence(cur, False, new))          # dropped: allowed
        self.assertIsNone(_gate_evidence(charter_body("x", 0, self.PKS, None), None, new))
        self.assertIs(_gate_evidence(cur, None, new[:1]), True)


class DefaultPosture(unittest.TestCase):
    def test_a_flagged_home_is_not_frozen_by_f_members_without_evidence(self):
        for mode in ("none", "legacy"):
            with self.subTest(mode=mode):
                sc = Scene(4, {0: fabricator(mode)}, evidence=True)
                self.assertFalse(sc.alice.evidence_required)
                sc.alice.authorise(*sc.next_payment())

    def test_an_unflagged_home_still_blocks(self):
        sc = Scene(4, {0: fabricator("none")})
        with self.assertRaisesRegex(ValueError, BLOCKED):
            sc.alice.authorise(*sc.next_payment())

    def test_a_flagged_home_still_blocks_on_valid_evidence_and_on_more_than_f(self):
        sc = Scene(4, evidence=True)
        _t, deliver, _req = sc.authorise()
        deliver(sc.members)
        sc.lose_pledge()
        with self.assertRaisesRegex(ValueError, BLOCKED):
            sc.alice.authorise(*sc.next_payment())
        sc = Scene(7, {0: fabricator("none"), 1: fabricator("none"), 2: fabricator("none")}, evidence=True)
        with self.assertRaisesRegex(ValueError, BLOCKED):   # 3 > f = 2
            sc.alice.authorise(*sc.next_payment())

    def test_a_flagged_home_does_not_pay_end_to_end_less_than_an_unflagged_one(self):
        sc = Scene(4, {0: fabricator("none")}, evidence=True)
        self.assertTrue(sc.pays())

    def test_the_flag_survives_a_rotation_in_the_default_posture(self):
        sc = Scene(4, evidence=True)
        sc.net.rotate(sc.X, [KeyPair.generate() for _ in range(4)])
        sc.members = sc.net.all_witnesses(sc.X)
        sc.members[0].__class__ = fabricator("none")
        sc.members[0].coin = {"home": sc.X, "lock": sc.parcel["lock"], "salt": sc.parcel["salt"]}
        sc.alice.authorise(*sc.next_payment())


class StandbyEvidence(unittest.TestCase):
    def setUp(self):
        self.h = Home()
        self.p, self.sigil = self.h.parcel("s1")
        self.t1 = self.h.req(self.h.hdr([(self.sigil, 0)], "a"), self.sigil, self.p)
        self.t2 = self.h.req(self.h.hdr([(self.sigil, 0)], "b"), self.sigil, self.p)
        self.standby = self.h.net.committee(self.h.X)[0]
        for r in (self.t1, self.t2):
            self.standby.mirror_bind(dict(r, version=0))

    def test_status_without_gen_is_unchanged_and_with_gen_carries_the_authorisations(self):
        from sigil.model import transition_id
        from sigil.wallet import verify_status_auth
        plain = self.standby.status(self.sigil)
        self.assertEqual(set(plain), {"bindings", "version", "fenced"})
        st = self.standby.status(self.sigil, 0)
        self.assertEqual(st["bindings"], plain["bindings"])
        self.assertEqual(sorted(a["tid"] for a in st["auths"]),
                         sorted(transition_id(r["header"]) for r in (self.t1, self.t2)))
        for a in st["auths"]:
            self.assertTrue(verify_status_auth(self.sigil, 0, a["tid"], a))
        self.assertEqual(self.standby.status(self.sigil, 1)["auths"], [])
        self.assertEqual(self.standby.status("nobody", 0),
                         {"bindings": [], "auths": [], "version": 0, "fenced": False})
        self.assertLessEqual(len(st["auths"]), MAX_STATUS_AUTHS)
        for bad in (-1, 1 << 62, "0", True, 1.5):
            with self.assertRaises(TypeError):
                self.standby.status(self.sigil, bad)

    def test_a_claim_with_evidence_that_does_not_verify_is_not_a_hold(self):
        # SPEC §4 rule 3: the release needs every standby member to hold no such binding. A faulty member that
        # claims one with an authorisation that does not verify is faulty, and its claim counts for nothing;
        # one with a valid authorisation, or with none (an older member), still holds the pledge.
        from sigil.succession import Standby
        for mode, released in (("bad", True), ("good", False), ("none", False)):
            with self.subTest(mode=mode):
                net = Network()
                ckeys = [KeyPair.generate() for _ in range(4)]
                X = net.create_constellation("home", 4, successor={"keys": ckeys, "dead_man": 3600})
                alice, bob = Wallet("alice", net, X), Wallet("bob", net, X)
                usd = alice.issue("USD", 100)
                sigil = next(h["sigil"] for h in alice.holdings.values())
                refs, outs = alice.payment_outputs(usd, 10, bob.address())
                header, body, tid = alice.prepare(refs, outs)
                unlocks = alice.authorise(header, body)
                auth = {"home": X, "unlock": unlocks[sigil], "header": header,
                        **{k: alice.dossier.output(refs[0])[k] for k in ("lock", "salt")}}

                class Liar(Standby):
                    def status(self, sigil, gen=None):
                        st = {"bindings": [[0, tid]]}
                        if gen is not None and mode == "bad":
                            st["auths"] = [{"gen": 0, "tid": tid, "auth": dict(auth, salt="00" * 8)}]
                        if gen is not None and mode == "good":
                            st["auths"] = [{"gen": 0, "tid": tid, "auth": auth}]
                        return st

                old = net.committees[X][0]
                liar = Liar(old.kp, net.registry, net.clock)
                liar.enter(X, 0, [])
                net.committees[X][0] = liar
                net.clock.advance(10_000)
                self.assertEqual(alice.unpledge_if_unbound(sigil), released)
                self.assertEqual(bool(alice.false_reports), mode == "bad")


if __name__ == "__main__":
    unittest.main()
