"""Witness bonds: verification (BA), proof collection (BP), auditor (BU), exposure (BE).

See docs/design/BONDS.md section 9.
"""

import copy
import json
import os
import unittest
import urllib.request

from sigil import KeyPair, Wallet, locks, model, wallet_store
from sigil import bonds as B
from sigil.auditor import Auditor, AuditRefused
from sigil.charter import quorum
from sigil.cli import _gossip
from sigil.crypto import verify
from sigil.proofs import verify_equivocation, verify_seal
from sigil.server import RemoteNetwork
from sigil.validate import InvalidDossier
from sigil.wallet import SealFailed, request_seal
from sigil.witness import Rejected
from tests.bond_world import BondWorld, fake_votes

DAY = 86400


def pk():
    return KeyPair.generate().pk


class ParseTests(unittest.TestCase):
    def test_parse_bond_lock_accepts_only_the_exact_shape(self):
        op, w, auds = pk(), pk(), [pk(), pk(), pk()]
        lock = locks.bond(op, 1_800_000_000, w, auds, 2)
        self.assertEqual(B.parse_bond_lock(lock), {"operator": op, "unbond_time": 1_800_000_000, "witness": w,
                                                   "auditors": auds, "k": 2})
        # A bare equivocation: the equivocator claims its own bond.
        self.assertIsNone(B.parse_bond_lock(locks.equivocation(w)))
        # An extra branch that lets someone spend earlier.
        self.assertIsNone(B.parse_bond_lock(locks.any_of(*lock["of"], locks.sig(pk()))))
        # k = 0 (the lock builder refuses it, so build the dict by hand).
        bad = copy.deepcopy(lock)
        bad["of"][1]["of"][1]["k"] = 0
        self.assertIsNone(B.parse_bond_lock(bad))
        bad = copy.deepcopy(lock)
        bad["of"][1]["of"][1]["k"] = 4
        self.assertIsNone(B.parse_bond_lock(bad))
        # The operator among the auditors.
        bad = copy.deepcopy(lock)
        bad["of"][1]["of"][1]["pks"][0] = op
        self.assertIsNone(B.parse_bond_lock(bad))
        # Reordered branches.
        self.assertIsNone(B.parse_bond_lock(locks.any_of(lock["of"][1], lock["of"][0])))
        swapped = copy.deepcopy(lock)
        swapped["of"][0]["of"].reverse()
        self.assertIsNone(B.parse_bond_lock(swapped))
        # An extra key, a non-key, duplicate auditors, a boolean time.
        extra = copy.deepcopy(lock)
        extra["of"][0]["of"][0]["extra"] = 1
        self.assertIsNone(B.parse_bond_lock(extra))
        for mutate in (lambda b: b["of"][1]["of"][1].update(pks=[auds[0], auds[0], auds[1]]),
                       lambda b: b["of"][0]["of"][1].update(t=True),
                       lambda b: b["of"][1]["of"][0].update(witness="zz")):
            bad = copy.deepcopy(lock)
            mutate(bad)
            self.assertIsNone(B.parse_bond_lock(bad))
        self.assertIsNone(B.parse_bond_lock(None))
        self.assertIsNone(B.parse_bond_lock({"op": "any", "of": []}))


class VerifyBondTests(unittest.TestCase):
    def setUp(self):
        self.w = BondWorld()
        self.addCleanup(self.w.close)

    def verify(self, world=None, holder=None, **kw):
        world = world or self.w
        holder = holder or world.holder()
        args = dict(witness_pk=world.byz.pk, serving_cid=world.X, now=int(world.net.clock()), min_unbond=90 * DAY)
        args.update(kw)
        return B.verify_bond(holder, {"ref": world.ref}, world.dossier, **args)

    def test_verify_bond_ok(self):
        rep = self.verify()
        self.assertTrue(rep.ok, rep.reasons)
        self.assertEqual(rep.value, 1_000)
        self.assertIs(rep.unspent, True)
        self.assertEqual((rep.home, rep.asset, rep.k, rep.unbond_time), (self.w.Y, self.w.stake, 2, self.w.T))
        self.assertIsNone(rep.independent)

    def test_bond_at_the_witnesss_own_constellation_is_rejected(self):
        rep = self.verify(serving_cid=self.w.Y)
        self.assertFalse(rep.ok)
        self.assertEqual(rep.value, 0)
        self.assertTrue(any("serves" in r for r in rep.reasons), rep.reasons)
        # Known to share operators: also rejected.
        rep = self.verify(shared_operators=[(self.w.X, self.w.Y)])
        self.assertTrue(any("shares operators" in r for r in rep.reasons), rep.reasons)

    def test_untrusted_bond_home_is_rejected(self):
        rep = self.verify(holder=self.w.holder(trusted={self.w.X}))
        self.assertFalse(rep.ok)
        self.assertEqual(rep.reasons, ["bond home not trusted"])

    def test_short_unbond_horizon_is_rejected(self):
        w = BondWorld(unbond_in=30 * DAY)
        self.addCleanup(w.close)
        rep = self.verify(w)
        self.assertFalse(rep.ok)
        self.assertEqual(rep.value, 0)
        self.assertTrue(any("horizon" in r for r in rep.reasons), rep.reasons)

    def test_other_locks_and_other_witnesses_are_rejected(self):
        w = self.w
        other = w.holder()
        rep = B.verify_bond(other, {"ref": w.ref}, w.dossier, witness_pk=w.net.witnesses(w.X)[0].pk,
                            serving_cid=w.X, now=int(w.net.clock()), min_unbond=90 * DAY)
        self.assertFalse(rep.ok)
        self.assertIn("bond names another witness", rep.reasons)
        # Too few auditors / k.
        w2 = BondWorld(n_auditors=2, k=1)
        self.addCleanup(w2.close)
        rep = self.verify(w2)
        self.assertFalse(rep.ok)
        self.assertEqual(sum("auditors" in r or "k below" in r for r in rep.reasons), 2, rep.reasons)
        # A parcel with a bare equivocation lock.
        w3 = BondWorld()
        self.addCleanup(w3.close)
        w3.ref = w3.post_bond(500, locks.equivocation(w3.byz.pk))
        rep = self.verify(w3)
        self.assertFalse(rep.ok)
        self.assertIn("lock is not a bond lock", rep.reasons)

    def test_spent_bond_is_not_counted(self):
        w = self.w
        w.unbond()
        rep = self.verify()
        self.assertFalse(rep.ok)
        self.assertIs(rep.unspent, False)
        self.assertEqual(rep.value, 0)
        self.assertIn("bond already spent", rep.reasons)

    def test_unreachable_home_fails_closed(self):
        w = self.w
        w.net.down.update(x.pk for x in w.net.all_witnesses(w.Y)[:2])  # 2 of 4 answer; quorum is 3
        rep = self.verify()
        self.assertFalse(rep.ok)
        self.assertIsNone(rep.unspent)
        self.assertEqual(rep.value, 0)

    def test_forged_history_is_rejected(self):
        w = self.w
        d = w.dossier
        for key, seal in d.seals.items():
            seal["votes"] = seal["votes"][:1]  # no longer a quorum
        rep = B.verify_bond(w.holder(), {"ref": w.ref}, d, witness_pk=w.byz.pk, serving_cid=w.X,
                            now=int(w.net.clock()), min_unbond=90 * DAY)
        self.assertFalse(rep.ok)
        self.assertEqual(rep.value, 0)
        self.assertTrue(rep.reasons[0].startswith("bond history is not valid"), rep.reasons)

    def test_bond_cover_uses_the_cheapest_2q_minus_n(self):
        def rep(v, asset="A"):
            return B.BondReport(ok=True, value=v, amount=v, asset=asset)

        # n = 4: q = 3, 2q - n = 2 witnesses must collude: the two smallest of 50, 40, 30, 0.
        self.assertEqual(B.bond_cover([rep(50), rep(40), rep(30), None], 4), {"A": 30})
        self.assertEqual(B.bond_cover([rep(50), rep(40), rep(30), B.BondReport(ok=False, value=0)], 4), {"A": 30})
        # A witness that published nothing is simply missing from the list.
        self.assertEqual(B.bond_cover([rep(50), rep(40), rep(30)], 4), {"A": 30})
        # n = 7: q = 5, 2q - n = 3: the three smallest.
        self.assertEqual(quorum(7), 5)
        self.assertEqual(B.bond_cover([rep(v) for v in (10, 20, 30, 40, 50, 60, 70)], 7), {"A": 60})
        self.assertEqual(B.bond_cover([rep(v) for v in (10, 20, 30, 40, 50)], 7), {"A": 10})
        # Assets are never converted: a witness bonded in A has nothing in B.
        self.assertEqual(B.bond_cover([rep(5, "B"), rep(50), rep(40), rep(30)], 4), {"A": 30, "B": 0})
        # Several bonds of one witness add up, per asset.
        self.assertEqual(B.bond_cover([[rep(10), rep(20)], rep(50), rep(40), rep(35)], 4), {"A": 65})

    def test_constellation_bonds_reports_every_witness(self):
        w = self.w
        w.publish()
        holder = w.holder()
        now = int(w.net.clock())
        rep = B.constellation_bonds(holder, w.X, now=now)
        self.assertEqual((rep["n"], rep["f"], rep["q"], rep["needed"]), (4, 1, 3, 2))
        self.assertEqual(rep["cover"], {w.stake: 0})  # one bonded witness of four: the cheapest two have none
        self.assertEqual(len(rep["unbonded"]), 3)
        mine = next(x for x in rep["witnesses"] if x["witness"] == w.byz.pk)
        self.assertTrue(mine["bonds"][0]["ok"])
        self.assertEqual(rep["seqs"], {w.byz.pk: 1})


class ManifestTests(unittest.TestCase):
    def setUp(self):
        self.w = BondWorld()
        self.addCleanup(self.w.close)

    def test_manifest_signature_and_seq_rollback(self):
        w = self.w
        doc = w.manifest(seq=5)
        m = B.verify_manifest(doc, w.byz.pk, w.net.registry)
        self.assertEqual(m["seq"], 5)
        # A lower seq than the highest seen is refused.
        with self.assertRaises(B.BondError):
            B.verify_manifest(doc, w.byz.pk, w.net.registry, min_seq=6)
        B.verify_manifest(doc, w.byz.pk, w.net.registry, min_seq=5)
        # A bad signature (tampered manifest) is refused.
        bad = copy.deepcopy(doc)
        bad["manifest"]["bonds"][0]["amount"] = 10 ** 9
        with self.assertRaises(B.BondError):
            B.verify_manifest(bad, w.byz.pk, w.net.registry)
        # Signed by another key, listed under this witness's name.
        with self.assertRaises(B.BondError):
            B.verify_manifest(w.manifest(key=KeyPair.generate(), witness=w.byz.pk), w.byz.pk, w.net.registry)
        # A manifest for another witness, and for a constellation that does not list the witness.
        other = w.net.witnesses(w.X)[0]
        with self.assertRaises(B.BondError):
            B.verify_manifest(doc, other.pk, w.net.registry)
        stranger = KeyPair.generate()
        with self.assertRaises(B.BondError):
            B.verify_manifest(w.manifest(key=stranger), stranger.pk, w.net.registry)
        for junk in (None, {}, {"manifest": 1, "sig": "x"}, []):
            with self.assertRaises(B.BondError):
                B.verify_manifest(junk, w.byz.pk, w.net.registry)


class ProofCollectionTests(unittest.TestCase):
    def setUp(self):
        self.w = BondWorld()
        self.addCleanup(self.w.close)

    def remote_wallet(self, name):
        net = RemoteNetwork(self.w.directory_dict["constellations"])
        self.addCleanup(lambda: None)
        return Wallet(name, net, self.w.X, trusted={self.w.X, self.w.Y})

    def test_equivocation_by_two_clients_is_detected(self):
        w = self.w
        w.serve(publish=False)
        bob, carol = self.remote_wallet("bob"), self.remote_wallet("carol")
        w.double_spend(bob=bob, carol=carol)
        # Bob holds one vote in his dossier and asks the witnesses about its sigil: the byzantine
        # witness shows both of its votes.
        self.assertEqual(bob.proofs, {})
        self.assertEqual(bob.scan_votes(), 1)
        self.assertEqual(set(bob.proofs), {w.byz.pk})
        self.assertTrue(verify_equivocation(bob.proofs[w.byz.pk], bob.policy.registry))
        self.assertEqual(bob.policy.convicted, {w.byz.pk})
        # Carol holds nothing; one gossip round from Bob and one from Carol bring her the proof.
        out = _gossip(bob)
        self.assertGreater(out["pushed"], 0)
        self.assertEqual(carol.proofs, {})
        out = _gossip(carol)
        self.assertEqual(out["new_proofs"], [w.byz.pk])
        self.assertEqual(carol.proofs, bob.proofs)
        self.assertEqual(carol.policy.convicted, {w.byz.pk})

    def test_receive_notes_the_votes_of_a_dossier(self):
        w = self.w
        w.double_spend()
        # Bob received a sealed payment: the votes of its seal are indexed (one per witness).
        self.assertEqual({k[0] for k in w.bob._votes}, {x.pk for x in w.net.witnesses(w.X)})
        # Asking the witnesses about the sigil Mallory spent shows the byzantine witness's second vote.
        self.assertEqual(w.bob.proofs, {})
        w.bob.scan_votes()
        self.assertEqual(set(w.bob.proofs), {w.byz.pk})

    def test_conflict_votes_of_honest_witnesses_are_not_a_proof(self):
        w = BondWorld(byzantine=False)
        self.addCleanup(w.close)
        m = Wallet("mallory", w.net, w.X)
        usd = m.issue("USD", 100)
        refs, _ = m.select(usd, 100)
        from tests.test_security import manual_spend
        a, b = Wallet("a", w.net, w.X).address(), Wallet("b", w.net, w.X).address()
        _, _, _, r1 = manual_spend(m, refs, [model.parcel(w.X, usd, 100, a["lock"], a["salt"])])
        _, _, _, r2 = manual_spend(m, refs, [model.parcel(w.X, usd, 100, b["lock"], b["salt"])])
        request_seal(w.net, r1[0])
        with self.assertRaises(SealFailed) as ctx:
            request_seal(w.net, r2[0])
        self.assertEqual(len(ctx.exception.conflicts), 4)
        watcher = w.holder()
        self.assertEqual(watcher.note_votes(ctx.exception.votes + ctx.exception.conflicts), [])
        self.assertEqual(watcher.proofs, {})
        for ws in w.net.witnesses(w.X):  # the sigil's STATUS from every honest witness: still none
            self.assertEqual(watcher.note_votes(ws.status(model.sigil_of(m.dossier.output(refs[0])))["votes"]), [])

    def test_proofs_on_invented_constellations_are_not_kept(self):
        w = self.w
        votes = fake_votes(w.byz, "ff" * 32)
        holder = w.holder()
        self.assertEqual(holder.note_votes(votes), [])
        self.assertEqual(holder.proofs, {})
        self.assertFalse(holder.policy.convict({"a": votes[0], "b": votes[1]}))
        self.assertTrue(verify_equivocation({"a": votes[0], "b": votes[1]}))  # what a lock can check
        self.assertFalse(verify_equivocation({"a": votes[0], "b": votes[1]}, holder.policy.registry))

    def test_proof_is_persisted_and_convicts(self):
        import tempfile
        w = self.w
        w.double_spend()
        w.bob.scan_votes()
        self.assertIn(w.byz.pk, w.bob.proofs)
        with tempfile.TemporaryDirectory() as d:
            wallet_store.save(w.bob, d)
            again = wallet_store.load(d, w.net)
        self.assertEqual(again.proofs, w.bob.proofs)
        self.assertEqual(again.policy.convicted, {w.byz.pk})
        votes = [v for v in w.seal1["votes"] if v["witness"] in {w.byz.pk, *(x.pk for x in w.net.witnesses(w.X)[:2])}]
        seal = model.seal_from_votes([{**{k: w.seal1[k] for k in ("constellation", "version", "sigil", "gen", "tid")}, **v}
                                      for v in votes])
        self.assertTrue(verify_seal(seal, w.net.registry))
        self.assertFalse(verify_seal(seal, w.net.registry, again.policy.convicted))

    def test_vote_index_is_bounded(self):
        w = self.w
        wallet = w.holder()
        wallet.VOTE_INDEX_MAX = 5
        honest = w.net.witnesses(w.X)[0]
        votes = [honest._vote(f"{i:064x}", 0, "aa" * 32) for i in range(12)]
        wallet.note_votes(votes)
        self.assertEqual(len(wallet._votes), 5)
        self.assertEqual({k[2] for k in wallet._votes}, {f"{i:064x}" for i in range(7, 12)})

    def test_cli_gossip_pulls_and_pushes(self):
        w = self.w
        w.serve(publish=False)
        bob = self.remote_wallet("bob")
        w.double_spend(bob=bob)
        bob.scan_votes()
        self.assertEqual(self.get_proofs(w.servers[0]), [])
        _gossip(bob)
        for s in w.servers:
            self.assertEqual(len(self.get_proofs(s)), 1)
        # A restart forgets: the proofs are in memory only (docs/WIRE.md "Gossip").
        from sigil.server import WitnessServer
        s = w.servers[0]
        fresh = WitnessServer(s.witness).start()
        w.servers.append(fresh)
        self.assertEqual(self.get_proofs(fresh), [])

    @staticmethod
    def get_proofs(server):
        with urllib.request.urlopen(f"{server.url}/v0/proofs", timeout=5) as r:
            return json.loads(r.read())["ok"]["proofs"]


class AuditorDefaultsTests(unittest.TestCase):
    """The auditor is secure by default (BONDS.md 4 and 11): a 90 day unbond horizon, 3 auditors with
    k >= 2, deep confirmation; anything weaker is refused unless its opt-out is named."""

    WEAK = dict(min_unbond=-(1 << 62), allow_short_horizon=True)

    def auditor(self, w, **kw):
        a = Auditor(w.auditor_keys[0], w.net, w.policy(), os.path.join(w.dir, f"d{os.urandom(3).hex()}.db"), **kw)
        self.addCleanup(a.close)
        return a

    def world(self, **kw):
        w = BondWorld(**kw)
        self.addCleanup(w.close)
        w.double_spend()
        return w, w.holder("hunter")

    def test_the_defaults_are_the_holders(self):
        w = BondWorld()
        self.addCleanup(w.close)
        a = self.auditor(w)
        self.assertEqual((a.min_unbond, a.min_auditors, a.min_k, a.deep), (B.DEFAULT_MIN_UNBOND, B.MIN_AUDITORS, B.MIN_K, True))
        self.assertEqual(B.DEFAULT_MIN_UNBOND, 90 * DAY)

    def test_a_weaker_configuration_is_refused_without_its_opt_out(self):
        w = BondWorld()
        self.addCleanup(w.close)
        for kw, flag in (({"min_unbond": 30 * DAY}, "allow_short_horizon"), ({"min_unbond": -1}, "allow_short_horizon"),
                         ({"min_auditors": 2}, "allow_few_auditors"), ({"min_k": 1}, "allow_few_auditors"),
                         ({"deep": False}, "allow_shallow")):
            with self.subTest(kw=kw):
                with self.assertRaises(ValueError) as ctx:
                    self.auditor(w, **kw)
                self.assertIn(flag, str(ctx.exception))
                self.auditor(w, **kw, **{flag: True})   # the named opt-out makes it start
        # The other opt-outs do not cover it.
        with self.assertRaises(ValueError):
            self.auditor(w, deep=False, allow_short_horizon=True, allow_few_auditors=True)

    def test_a_short_horizon_bond_is_refused_by_default_and_signed_with_the_opt_out(self):
        w, hunter = self.world(unbond_in=30 * DAY)
        req = w.claim_request(hunter, w.proof)[0]
        with self.assertRaises(AuditRefused) as ctx:
            self.auditor(w).sign(req)
        self.assertIn("unbond horizon", str(ctx.exception))
        self.assertIn("sig", self.auditor(w, **self.WEAK).sign(req))

    def test_a_late_claim_for_an_equivocation_inside_the_horizon_is_honoured(self):
        """BONDS.md 11: a bond now within 90 days of its unbond time is still claimable for an equivocation that
        happened while it had more than 90 days left, on the attested vote times of f + 1 other members."""
        w = BondWorld(unbond_in=100 * DAY)
        self.addCleanup(w.close)
        w.double_spend()
        hunter = w.holder("hunter")
        w.net.clock.advance(20 * DAY)                      # 80 days left now, 100 when the votes were cast
        req = w.claim_request(hunter, w.proof)[0]
        self.assertIn("sig", self.auditor(w).sign(req))

    def test_a_claim_for_an_equivocation_made_inside_the_horizon_is_refused(self):
        w = BondWorld(unbond_in=100 * DAY)
        self.addCleanup(w.close)
        w.net.clock.advance(20 * DAY)
        w.double_spend()                                   # votes cast with 80 days left
        req = w.claim_request(w.holder("hunter"), w.proof)[0]
        with self.assertRaises(AuditRefused) as ctx:
            self.auditor(w).sign(req)
        self.assertIn("unbond horizon", str(ctx.exception))

    def test_the_accused_cannot_backdate_its_votes_into_the_horizon_either_way(self):
        """The accused's own vote times are never used: a proof whose votes claim an early time, made after the
        horizon began, is judged on what f + 1 other members attest (nothing: they never saw this sigil)."""
        w = BondWorld(unbond_in=100 * DAY)
        self.addCleanup(w.close)
        w.net.clock.advance(20 * DAY)
        votes = fake_votes(w.byz, w.X)                     # signed now by the real key, time stamped in 2023
        req = w.claim_request(w.holder("hunter"), {"a": votes[0], "b": votes[1]})[0]
        with self.assertRaises(AuditRefused) as ctx:
            self.auditor(w).sign(req)
        self.assertIn("unbond horizon", str(ctx.exception))

    def test_a_bond_with_few_auditors_is_refused_by_default(self):
        w, hunter = self.world(n_auditors=2, k=1)
        req = w.claim_request(hunter, w.proof)[0]
        with self.assertRaises(AuditRefused) as ctx:
            self.auditor(w).sign(req)
        self.assertIn("fewer than 3 auditors", str(ctx.exception))
        self.assertIn("k below 2", str(ctx.exception))
        self.assertIn("sig", self.auditor(w, min_auditors=1, min_k=1, allow_few_auditors=True).sign(req))

    def test_the_command_line_refuses_a_weak_start_and_names_the_flag(self):
        # (--no-deep-confirm is itself the loudly named opt-out for deep confirmation, so it is not refused.)
        import contextlib
        import io

        from sigil import auditor as aud_main
        w = BondWorld()
        self.addCleanup(w.close)
        key = os.path.join(w.dir, "aud.json")
        from sigil.witnessd import generate_key
        generate_key(key)
        directory = os.path.join(w.dir, "directory.json")
        with open(directory, "w") as f:
            json.dump({"constellations": {w.X: ["http://127.0.0.1:1"], w.Y: ["http://127.0.0.1:2"]}}, f)
        policy = os.path.join(w.dir, "policy.json")
        with open(policy, "w") as f:
            json.dump(w.policy(), f)
        base = ["run", "--key", key, "--directory", directory, "--policy", policy, "--db", os.path.join(w.dir, "a.db"),
                "--port", "0"]
        for flags, name in ((["--min-auditors", "1"], "--allow-few-auditors"), (["--min-unbond-days", "1"], "--allow-short-horizon")):
            with self.subTest(flags=flags), contextlib.redirect_stderr(io.StringIO()) as err, \
                    self.assertRaises(SystemExit) as ctx:
                aud_main.main([*base, *flags])
            self.assertEqual(ctx.exception.code, 1)
            self.assertIn("weaker than the secure defaults", err.getvalue())
            self.assertIn(name, err.getvalue())


class AuditorTests(unittest.TestCase):
    def setUp(self):
        self.w = BondWorld()
        self.addCleanup(self.w.close)
        self.w.double_spend()
        self.hunter = self.w.holder("hunter")
        self.dbs = []

    def auditor(self, i=0, key=None, **policy):
        a = Auditor(key or self.w.auditor_keys[i], self.w.net, self.w.policy(**policy),
                    os.path.join(self.w.dir, f"a{len(self.dbs)}.db"))
        self.dbs.append(a)
        self.addCleanup(a.close)
        return a

    def req(self, proof=None, **kw):
        return self.w.claim_request(self.hunter, proof or self.w.proof, **kw)

    def test_signs_a_valid_claim_with_policy_outputs(self):
        w = self.w
        reply = self.auditor(0).sign(self.req()[0])
        req, header, body, tid, exp, sigil = self.req()  # a fresh claim: a new transition
        self.assertTrue(verify(w.auditor_keys[0].pk, "unlock", model.unlock_message(
            sigil, model.transition_id(header), exp), locks.sign_unlock(w.auditor_keys[0], sigil, tid, exp)))
        self.assertIsInstance(reply["sig"], str)

    def test_two_auditors_release_the_bond_through_the_witnesses(self):
        w = self.w
        a0, a1 = self.auditor(0), self.auditor(1)
        req, header, body, tid, exp, sigil = self.req()
        sigs = {a.pk: a.sign(req)["sig"] for a in (a0, a1)}
        for pk_, s in sigs.items():
            self.assertTrue(verify(pk_, "unlock", model.unlock_message(sigil, tid, exp), s))
        claim = {"equivocations": [w.proof], "expires": exp, "sigs": sigs}
        unlocks = self.hunter.authorise(header, body, {sigil: claim}, expires=exp)
        self.hunter.seal(header, body, unlocks)
        self.hunter.finalise(header, body, unlocks)
        self.assertEqual(self.hunter.balance(w.stake), 100)
        # The beneficiary output holds the rest.
        self.assertEqual(self.hunter.dossier.output(model.ref(tid, 1))["amount"], 900)

    def test_refuses_a_proof_on_an_invented_constellation(self):
        w = self.w
        votes = fake_votes(w.byz, "ff" * 32)
        with self.assertRaises(AuditRefused) as ctx:
            self.auditor(0).sign(self.req(proof={"a": votes[0], "b": votes[1]})[0])
        self.assertIn("known charter", str(ctx.exception))
        # Also a real constellation but a charter version that does not exist.
        votes = fake_votes(w.byz, w.X)
        for v in votes:
            v["version"] = 7
            v["sig"] = w.byz.kp.sign("vote", model.vote_payload(v))
        with self.assertRaises(AuditRefused):
            self.auditor(0).sign(self.req(proof={"a": votes[0], "b": votes[1]})[0])

    def test_refuses_a_proof_against_another_witness(self):
        w = self.w
        other = w.net.witnesses(w.X)[0]
        votes = fake_votes(other, w.X)
        with self.assertRaises(AuditRefused) as ctx:
            self.auditor(0).sign(self.req(proof={"a": votes[0], "b": votes[1]})[0])
        self.assertIn("other than the bond's", str(ctx.exception))

    def test_refuses_wrong_outputs(self):
        w = self.w
        a = self.hunter.address()
        take_all = [model.parcel(a["home"], w.stake, 1000, a["lock"], a["salt"])]
        with self.assertRaises(AuditRefused):
            self.auditor(0).sign(self.req(outputs=take_all)[0])
        # The right split to the wrong beneficiary.
        b = self.hunter.address()
        wrong = [model.parcel(a["home"], w.stake, 100, a["lock"], a["salt"]),
                 model.parcel(b["home"], w.stake, 900, b["lock"], b["salt"])]
        with self.assertRaises(AuditRefused) as ctx:
            self.auditor(0).sign(self.req(outputs=wrong)[0])
        self.assertIn("beneficiary", str(ctx.exception))
        # The right shape, one unit moved to the claimer.
        c = self.hunter.address()
        skim = [model.parcel(a["home"], w.stake, 101, a["lock"], a["salt"]),
                model.parcel(w.Y, w.stake, 899, locks.sig(w.pool.pk), c["salt"])]
        with self.assertRaises(AuditRefused):
            self.auditor(0).sign(self.req(outputs=skim)[0])
        # Another asset.
        d = self.hunter.address()
        other_asset = [model.parcel(a["home"], "ee" * 32, 100, a["lock"], a["salt"]),
                       model.parcel(w.Y, "ee" * 32, 900, locks.sig(w.pool.pk), d["salt"])]
        with self.assertRaises(AuditRefused):
            self.auditor(0).sign(self.req(outputs=other_asset)[0])

    def test_refuses_a_spent_bond(self):
        w = self.w
        w.unbond()
        req = self.req()[0]
        with self.assertRaises(AuditRefused) as ctx:
            self.auditor(0).sign(req)
        self.assertIn("already spent", str(ctx.exception))

    def test_refuses_a_second_transition_for_the_same_bond(self):
        w = self.w
        path = os.path.join(w.dir, "once.db")
        a = Auditor(w.auditor_keys[0], w.net, w.policy(), path)
        req1 = self.req()[0]
        a.sign(req1)
        with self.assertRaises(AuditRefused) as ctx:
            a.sign(self.req()[0])
        self.assertIn("already signed a different claim", str(ctx.exception))
        a.close()
        a = Auditor(w.auditor_keys[0], w.net, w.policy(), path)  # restarted: the db remembers
        self.addCleanup(a.close)
        with self.assertRaises(AuditRefused):
            a.sign(self.req()[0])
        # The same transition again is fine (a retried request).
        self.assertIn("sig", a.sign(req1))

    def test_expiry_window(self):
        w = self.w
        now = int(w.net.clock())
        a = self.auditor(0)
        for bad in (now - 1, now + 3601, now + 10 ** 6):
            with self.assertRaises(AuditRefused):
                a.sign(self.req(expires=bad)[0])
        self.assertIn("sig", a.sign(self.req(expires=now + 3600)[0]))

    def test_refuses_when_its_key_is_not_an_auditor_of_the_bond(self):
        with self.assertRaises(AuditRefused) as ctx:
            self.auditor(5, key=KeyPair.generate()).sign(self.req()[0])
        self.assertIn("not one of the bond's auditors", str(ctx.exception))

    def test_real_conflict_check(self):
        w = self.w
        strict = self.auditor(0, require_real_conflict=True)
        # A real double spend: the honest witnesses are bound to one of the two transitions.
        self.assertIn("sig", strict.sign(self.req()[0]))
        # The operator signs two votes for a sigil nobody used, in a real constellation: valid
        # votes, a real charter, and no independent witness knows the sigil.
        votes = fake_votes(w.byz, w.X)
        proof = {"a": votes[0], "b": votes[1]}
        self.assertTrue(verify_equivocation(proof, w.net.registry))
        with self.assertRaises(AuditRefused) as ctx:
            self.auditor(1, require_real_conflict=True).sign(self.req(proof=proof)[0])
        self.assertIn("too few members", str(ctx.exception))
        # Documented limit: without the policy flag the auditor signs it.
        self.assertIn("sig", self.auditor(2).sign(self.req(proof=proof)[0]))

    def test_malformed_requests_are_bad_requests_not_signatures(self):
        a = self.auditor(0)
        for junk in ({}, {"bond": 1}, {"bond": {"ref": {}, "dossier": {}}, "proof": {}, "header": {}, "body": {},
                                        "expires": 1}):
            with self.assertRaises((ValueError, Rejected)):
                a.sign(junk)


class ClaimExpiryTests(unittest.TestCase):
    def test_claim_expiry_matches_auditor_signatures_across_a_clock_tick(self):
        w = BondWorld()
        self.addCleanup(w.close)
        w.double_spend()
        hunter = w.holder("hunter")
        req, header, body, tid, exp, sigil = w.claim_request(hunter, w.proof)
        sigs = {a.pk: locks.sign_unlock(a, sigil, tid, exp) for a in w.auditor_keys[:2]}
        w.net.clock.advance(1)  # the clock moves between preparing and authorising
        claim = {"equivocations": [w.proof], "expires": exp, "sigs": sigs}
        with self.assertRaises(ValueError):  # a bad expiry is refused outright
            hunter.authorise(header, body, {sigil: claim}, expires=0)
        unlocks = hunter.authorise(header, body, {sigil: claim}, expires=exp)
        self.assertEqual(unlocks[sigil]["expires"], exp)
        hunter.seal(header, body, unlocks)  # the witnesses accept it: the signatures match exactly
        hunter.finalise(header, body, unlocks)
        # Without passing the expiry, authorise picks its own (clock + ttl): the signatures no
        # longer match and the witnesses refuse the claim.
        w2 = BondWorld()
        self.addCleanup(w2.close)
        w2.double_spend()
        h2 = w2.holder("hunter")
        req, header, body, tid, exp, sigil = w2.claim_request(h2, w2.proof)
        sigs = {a.pk: locks.sign_unlock(a, sigil, tid, exp) for a in w2.auditor_keys[:2]}
        w2.net.clock.advance(1)
        unlocks = h2.authorise(header, body, {sigil: {"equivocations": [w2.proof], "expires": exp, "sigs": sigs}})
        self.assertNotEqual(unlocks[sigil]["expires"], exp)
        with self.assertRaises(SealFailed):
            h2.seal(header, body, unlocks)


class ConfirmUnspentTests(unittest.TestCase):
    def test_confirm_unspent_reports_answers_and_bindings(self):
        w = BondWorld()
        self.addCleanup(w.close)
        holder = w.holder()
        parcel = w.dossier.output(w.ref)
        answered, bound, keys = holder.confirm_unspent(parcel)
        self.assertEqual((len(answered), len(bound), len(keys)), (4, 0, 4))
        w.unbond()
        answered, bound, keys = holder.confirm_unspent(parcel)
        self.assertEqual(len(bound), 4)


def fake_report(values, asset="STAKE"):
    """A ``constellation_bonds`` result for ``len(values)`` witnesses with these bond values (0: none)."""
    items = [{"witness": f"{i:064x}", "bonds": [{"ok": True, "asset": asset, "value": v, "ref": {"tx": "aa" * 32, "i": i}}]
              if v else []} for i, v in enumerate(values)]
    from sigil.charter import faults
    n = len(values)
    return {"n": n, "f": faults(n), "q": quorum(n), "needed": 2 * quorum(n) - n, "witnesses": items,
            "unbonded": [x["witness"] for x in items if not x["bonds"]]}


class ExposureTests(unittest.TestCase):
    def setUp(self):
        from sigil import Network
        self.net = Network()
        self.X = self.net.create_constellation("orion")
        self.alice, self.bob = Wallet("alice", self.net, self.X), Wallet("bob", self.net, self.X)
        self.usd = self.alice.issue("USD", 1_000)

    def pay_to_bob(self, amount):
        addr = self.bob.address()
        refs, outputs = self.alice.payment_outputs(self.usd, amount, addr)
        tid = self.alice.transact(refs, outputs)
        return self.alice.dossier.ancestry([tid], have=self.bob.held_history()), [model.ref(tid, 0)]

    def test_exposure_report_unbacked_without_bonds(self):
        from sigil.exposure import exposure_report
        self.bob.receive(*self.pay_to_bob(100))
        rep = exposure_report(self.bob, {})[self.X]
        self.assertEqual((rep["status"], rep["cap"], rep["value"]), ("unbacked", "0", "100"))
        # A witness set with nobody bonded is no better.
        rep = exposure_report(self.bob, {self.X: fake_report([0, 0, 0, 0])})[self.X]
        self.assertEqual(rep["status"], "unbacked")
        # Bonds in an asset the holder cannot price count for nothing.
        rep = exposure_report(self.bob, {self.X: fake_report([100] * 4)}, {self.usd: 1})[self.X]
        self.assertEqual(rep["status"], "unbacked")

    def test_exposure_report_cap_is_half_the_cover(self):
        from sigil.exposure import exposure_report
        self.bob.receive(*self.pay_to_bob(80))
        prices = {self.usd: 1, "STAKE": 1}
        # n = 4: the cheapest 2 of 4 must collude. Bonds 100 each: cover 200, cap 100.
        rep = exposure_report(self.bob, {self.X: fake_report([100] * 4)}, prices)[self.X]
        self.assertEqual((rep["bond_cover"], rep["cap"], rep["status"]), ("200", "100", "ok"))
        # Bonds 50, 40, 30, 0 (the design's n = 4 case): cover 30, cap 15: 80 is over it.
        rep = exposure_report(self.bob, {self.X: fake_report([50, 40, 30, 0])}, prices)[self.X]
        self.assertEqual((rep["bond_cover"], rep["cap"], rep["status"]), ("30", "15", "over"))
        # Prices convert: a unit of USD is worth 3 of the bond asset: 240 > 100.
        rep = exposure_report(self.bob, {self.X: fake_report([100] * 4)}, {self.usd: 3, "STAKE": 1})[self.X]
        self.assertEqual((rep["value"], rep["status"]), ("240", "over"))
        # An explicit cap replaces the default; an asset with no price is flagged, never "ok".
        rep = exposure_report(self.bob, {}, prices, {self.X: 100})[self.X]
        self.assertEqual((rep["cap"], rep["status"]), ("100", "ok"))
        rep = exposure_report(self.bob, {self.X: fake_report([100] * 4)}, {"STAKE": 1})[self.X]
        self.assertEqual((rep["status"], rep["unpriced"]), ("unpriced", [self.usd]))

    def test_exposure_emits_a_scenario_that_economics_py_accepts(self):
        from research.economics import evaluate
        from sigil.exposure import economics_scenario
        report = fake_report([50, 40, 30, 20])
        scenario = economics_scenario(report, {"STAKE": 2}, max_concurrent_loss=10)
        out = evaluate(scenario)
        self.assertEqual(out["assumed_collectible_collateral_floor"], "100")  # (20 + 30) * 2
        self.assertEqual(out["least_assumed_collectible_bonds"], [f"{3:064x}", f"{2:064x}"])
        self.assertTrue(all("bond_id" in m for m in scenario["witnesses"]))
        # An unbonded witness is listed with no bond.
        out = evaluate(economics_scenario(fake_report([50, 40, 30, 0]), None))
        self.assertEqual(out["assumed_collectible_collateral_floor"], "30")

    def test_wallet_refuses_receive_over_cap_and_takes_nothing(self):
        self.bob.max_exposure = {self.X: {self.usd: 100}}
        self.bob.receive(*self.pay_to_bob(60))
        dossier, refs = self.pay_to_bob(60)
        with self.assertRaises(InvalidDossier) as ctx:
            self.bob.receive(dossier, refs)
        self.assertIn("would exceed the exposure cap at", str(ctx.exception))
        self.assertEqual(self.bob.balance(self.usd), 60)
        self.assertEqual(len(self.bob.holdings), 1)
        self.assertNotIn(refs[0]["tx"], self.bob.dossier.transitions)
        # An exactly-at-cap receive works; a cap of "*" covers every asset.
        self.bob.receive(*self.pay_to_bob(40))
        self.assertEqual(self.bob.balance(self.usd), 100)
        carol = Wallet("carol", self.net, self.X)
        carol.max_exposure = {self.X: {"*": 5}}
        addr = carol.address()
        refs, outputs = self.alice.payment_outputs(self.usd, 6, addr)
        tid = self.alice.transact(refs, outputs)
        with self.assertRaises(InvalidDossier):
            carol.receive(self.alice.dossier.ancestry([tid]), [model.ref(tid, 0)])
        self.assertEqual(carol.holdings, {})

    def test_cap_parsing(self):
        from sigil.exposure import parse_cap
        self.assertEqual(parse_cap("ab:*=5"), ("ab", "*", 5))
        for bad in ("ab", "ab:x", "ab:x=-1", "ab:x=y", ":x=1"):
            with self.assertRaises(ValueError):
                parse_cap(bad)


if __name__ == "__main__":
    unittest.main()
