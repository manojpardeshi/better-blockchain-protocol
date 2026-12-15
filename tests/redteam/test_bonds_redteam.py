"""Red-team pass over witness bonds and equivocation proofs (docs/AI_THREAT_MODEL.md "Pass 2", BOND-n)."""

import copy
import unittest

from sigil import KeyPair, locks, model
from sigil import bonds as B
from sigil.proofs import verify_equivocation
from tests.bond_world import BondWorld, fake_votes


class Bond1VoteIndexEviction(unittest.TestCase):
    """BOND-1: the wallet's vote index (bounded, oldest out first) indexed every validly signed vote, whoever
    signed it. Anyone can sign the thousands of votes it takes to push the first of two conflicting votes out of
    the index, and a proof that never forms is a bond that cannot be claimed."""

    def setUp(self):
        self.w = BondWorld()
        self.addCleanup(self.w.close)
        self.w.double_spend()
        self.v1, self.v2 = self.w.proof["a"], self.w.proof["b"]

    def junk(self, n, key=None):
        """``n`` validly signed votes of a key that is in no charter, for sigils of its choosing."""
        key = key or KeyPair.generate()
        out = []
        for i in range(n):
            v = {"witness": key.pk, "constellation": self.w.X, "version": 0, "sigil": f"{i:064x}", "gen": 0,
                 "tid": "aa" * 32, "time": 0}
            out.append({**v, "sig": key.sign("vote", model.vote_payload(v))})
        return out

    def test_junk_votes_cannot_evict_the_first_vote(self):
        holder = self.w.holder()
        holder.VOTE_INDEX_MAX = 50
        self.assertEqual(holder.note_votes([self.v1]), [])
        holder.note_votes(self.junk(200))
        self.assertEqual(len(holder._votes), 1, "votes no charter lists are not indexed")
        found = holder.note_votes([self.v2])
        self.assertEqual([p["a"]["witness"] for p in found], [self.w.byz.pk])
        self.assertIn(self.w.byz.pk, holder.proofs)

    def test_a_witness_shows_votes_for_what_was_asked_only(self):
        """The accused itself pads its own first vote out: its STATUS reply carries votes for other sigils,
        signed by its own (member) key."""
        holder = self.w.holder()
        holder.VOTE_INDEX_MAX = 50
        byz = self.w.byz
        holder.note_votes([self.v1])
        padding = []
        for i in range(200):
            v = {"witness": byz.pk, "constellation": self.w.X, "version": 0, "sigil": f"{i + 7:064x}", "gen": 0,
                 "tid": "bb" * 32, "time": 0}
            padding.append({**v, "sig": byz.kp.sign("vote", model.vote_payload(v))})

        class Liar:
            pk = byz.pk

            def status(self_inner, sigil):
                return {"tid": None, "gen": 0, "votes": padding}
        holder._status(Liar(), "cc" * 32)
        self.assertEqual(len(holder._votes), 1)
        self.assertEqual(holder.note_votes([self.v2])[0]["a"]["witness"], byz.pk)

    def test_votes_of_members_of_trusted_constellations_still_index(self):
        holder = self.w.holder()
        honest = self.w.net.witnesses(self.w.X)[0]
        holder.note_votes([honest._vote(f"{i:064x}", 0, "aa" * 32) for i in range(5)])
        self.assertEqual(len(holder._votes), 5)


class Bond2ProofShapes(unittest.TestCase):
    """Properties (CHECKED, HOLDS): what is and is not an equivocation proof."""

    def setUp(self):
        self.w = BondWorld()
        self.addCleanup(self.w.close)
        self.w.double_spend()
        self.a, self.b = copy.deepcopy(self.w.proof["a"]), copy.deepcopy(self.w.proof["b"])
        self.reg = self.w.net.registry

    def resign(self, v):
        v["sig"] = self.w.byz.kp.sign("vote", model.vote_payload(v))
        return v

    def test_the_real_proof_verifies(self):
        self.assertTrue(verify_equivocation({"a": self.a, "b": self.b}, self.reg))

    def test_same_transition_twice_is_not_a_proof(self):
        self.assertFalse(verify_equivocation({"a": self.a, "b": copy.deepcopy(self.a)}, self.reg))
        later = self.resign({**self.a, "time": self.a["time"] + 1})
        self.assertFalse(verify_equivocation({"a": self.a, "b": later}, self.reg))

    def test_votes_for_different_sigils_generations_or_constellations_are_not_a_proof(self):
        for field, value in (("sigil", "ee" * 32), ("gen", 1), ("constellation", self.w.Y)):
            b = self.resign({**self.b, field: value})
            self.assertFalse(verify_equivocation({"a": self.a, "b": b}, self.reg), field)

    def test_a_vote_with_its_signature_moved_is_not_a_proof(self):
        for field, value in (("tid", "dd" * 32), ("gen", 3), ("version", 1)):
            b = {**self.b, field: value}
            self.assertFalse(verify_equivocation({"a": self.a, "b": b}), field)

    def test_a_witness_that_the_charter_does_not_list_is_not_accused(self):
        key = KeyPair.generate()
        votes = fake_votes(self.w.byz, self.w.X)
        forged = [{**v, "witness": key.pk, "sig": key.sign("vote", model.vote_payload({**v, "witness": key.pk}))}
                  for v in votes]
        self.assertTrue(verify_equivocation({"a": forged[0], "b": forged[1]}))                 # a lock accepts it ...
        self.assertFalse(verify_equivocation({"a": forged[0], "b": forged[1]}, self.reg))     # ... a registry does not

    def test_non_integer_versions_and_bool_generations_are_refused(self):
        for version in (True, 0.0, "0", None):
            a, b = self.resign({**self.a, "version": version}), self.resign({**self.b, "version": version})
            self.assertFalse(verify_equivocation({"a": a, "b": b}, self.reg), repr(version))
            self.assertFalse(self.w.holder().note_votes([a, b]), repr(version))

    def test_a_release_then_rebind_is_two_generations_not_equivocation(self):
        """A vote at generation g and a vote for another transition at g + 1 (the sigil was released between)."""
        b = self.resign({**self.b, "gen": self.a["gen"] + 1})
        self.assertFalse(verify_equivocation({"a": self.a, "b": b}, self.reg))
        holder = self.w.holder()
        self.assertEqual(holder.note_votes([self.a, b]), [])
        self.assertEqual(holder.proofs, {})


class Bond3LockShapes(unittest.TestCase):
    """Properties (CHECKED, HOLDS): the lock parser refuses every variant that lets the witness or its operator
    withdraw early, claim alone, or claim without the auditors."""

    def setUp(self):
        self.op, self.wit = KeyPair.generate().pk, KeyPair.generate().pk
        self.auds = [KeyPair.generate().pk for _ in range(3)]
        self.lock = locks.bond(self.op, 1_800_000_000, self.wit, self.auds, 2)

    def refuse(self, lock):
        self.assertIsNone(B.parse_bond_lock(lock))

    def test_the_witness_cannot_be_a_second_unbonder(self):
        lock = copy.deepcopy(self.lock)
        lock["of"][0]["of"][0] = locks.any_of(locks.sig(self.op), locks.sig(self.wit))
        self.refuse(lock)
        self.refuse(locks.any_of(*self.lock["of"], locks.all_of(locks.sig(self.wit), locks.after(0))))

    def test_time_condition_cannot_be_dropped_or_inverted(self):
        for mutate in (lambda b: b["of"][0].update(of=[b["of"][0]["of"][0]]),
                       lambda b: b["of"][0]["of"].__setitem__(1, {"op": "before", "t": 1_800_000_000}),
                       lambda b: b["of"][0]["of"].__setitem__(1, {"op": "after", "t": 0, "extra": 1})):
            lock = copy.deepcopy(self.lock)
            mutate(lock)
            self.refuse(lock)

    def test_multi_cannot_be_replaced_by_k_zero_or_k_above_n(self):
        for k in (0, 4, -1, True):
            lock = copy.deepcopy(self.lock)
            lock["of"][1]["of"][1].update(k=k)
            self.refuse(lock)

    def test_a_single_auditor_bond_parses_but_does_not_verify(self):
        w = BondWorld(n_auditors=1, k=1)
        self.addCleanup(w.close)
        rep = B.verify_bond(w.holder(), {"ref": w.ref}, w.dossier, witness_pk=w.byz.pk, serving_cid=w.X,
                            now=int(w.net.clock()), min_unbond=0)
        self.assertFalse(rep.ok)
        self.assertTrue(any("auditors" in r for r in rep.reasons), rep.reasons)

    def test_a_deeply_nested_or_huge_lock_is_refused_not_crashed_on(self):
        deep = self.lock
        for _ in range(5000):
            deep = {"op": "any", "of": [deep, deep.get("of", [{}])[0] if False else {"op": "never"}]}
        self.refuse(deep)


def clone_constellation(net, source_cid: str, name: str, indices) -> str:
    """A constellation over the witness keys ``indices`` of ``source_cid`` (padded with fresh keys): new id,
    same operators."""
    from sigil.charter import charter_body, constellation_id
    from sigil.witness import Witness
    src = net.members[source_cid]
    keys = [src[i].kp for i in indices] + [KeyPair.generate() for _ in range(len(src) - len(indices))]
    body = charter_body(name, 0, [k.pk for k in keys], None, None)
    cid = constellation_id(body)
    net.registry.add_chain(cid, [{"body": body, "sigs": {}}])
    ws = []
    for kp in keys:
        w = Witness(kp, net.registry, net.clock)
        w.join(cid, 0)
        ws.append(w)
    net.members[cid] = ws
    return cid


class Bond3SameOperatorsOtherId(unittest.TestCase):
    """BOND-3: ``verify_bond`` called a bond independent of the witness's constellation if its home had another
    id. A second constellation over the same witness keys has another id and the same operators: the witnesses
    that double-spend at X withdraw the bond at the clone before anyone claims it."""

    def setUp(self):
        self.w = BondWorld()
        self.addCleanup(self.w.close)

    def verify(self, home):
        from sigil import Wallet
        world = self.w
        op = Wallet("op2", world.net, home)
        stake = op.issue("STAKE2", 2_000, home)
        key = op.fresh_key()
        lock = locks.bond(key.pk, world.T, world.byz.pk, [a.pk for a in world.auditor_keys], world.k)
        refs, _ = op.select(stake, 1_000)
        c = op.address()
        tid = op.transact(refs, [model.parcel(home, stake, 1_000, lock, "bond2"),
                                 model.parcel(home, stake, 1_000, c["lock"], c["salt"])])
        holder = world.holder(trusted={world.X, world.Y, home})
        return B.verify_bond(holder, {"ref": model.ref(tid, 0)}, op.dossier.ancestry([tid]), witness_pk=world.byz.pk,
                             serving_cid=world.X, now=int(world.net.clock()), min_unbond=0)

    def test_a_clone_of_the_witnesss_constellation_is_not_an_independent_home(self):
        rep = self.verify(clone_constellation(self.w.net, self.w.X, "orion-twin", range(4)))
        self.assertFalse(rep.ok, rep.reasons)
        self.assertTrue(any("shares members" in r for r in rep.reasons), rep.reasons)

    def test_a_home_that_lists_the_witness_itself_is_refused(self):
        byz_index = self.w.net.members[self.w.X].index(self.w.byz)
        rep = self.verify(clone_constellation(self.w.net, self.w.X, "has-witness", [byz_index]))   # one shared key: within f
        self.assertFalse(rep.ok)
        self.assertEqual([r for r in rep.reasons if "member" in r], ["the witness is a member of the bond's home"])

    def test_one_shared_member_other_than_the_witness_is_within_the_fault_bound(self):
        other = next(i for i, x in enumerate(self.w.net.members[self.w.X]) if x is not self.w.byz)
        rep = self.verify(clone_constellation(self.w.net, self.w.X, "one-shared", [other]))
        self.assertTrue(rep.ok, rep.reasons)

    def test_a_disjoint_home_is_fine(self):
        self.assertTrue(self.verify(self.w.Y).ok)


class Bond4WithheldClaim(unittest.TestCase):
    """BOND-4 (auditor.py, left to its owner): an auditor signs at most one transition per bond, for ever. Whoever
    first collects k signatures for a claim and never submits it (the equivocator, with the proof it made itself)
    leaves fewer than k auditors able to sign any other claim, so nobody can slash the bond, and the operator
    takes it back at unbond time. See the report for the fix: remember the claim's ``expires`` with its transition
    and let a different claim be signed once that expiry (plus the skew margin) has passed and the bond still
    verifies as unspent."""

    def setUp(self):
        import os
        from sigil.auditor import Auditor
        self.w = BondWorld()
        self.addCleanup(self.w.close)
        self.w.double_spend()
        self.auditors = [Auditor(k, self.w.net, self.w.policy(), os.path.join(self.w.dir, f"a{i}.db"))
                         for i, k in enumerate(self.w.auditor_keys)]
        for a in self.auditors:
            self.addCleanup(a.close)

    def test_a_claim_that_is_never_submitted_does_not_block_the_next_one_for_ever(self):
        from sigil.witness import Rejected
        w = self.w
        mallory, honest = w.holder("mallory"), w.holder("honest")
        held = w.claim_request(mallory, w.proof)[0]
        for a in self.auditors[:2]:                  # k = 2 of 3 signatures, then silence
            a.sign(held)
        w.net.clock.advance(3600 + 300)              # the claim's expires, and the skew margin, are long gone
        req = w.claim_request(honest, w.proof)[0]
        signed = 0
        for a in self.auditors:
            try:
                a.sign(req)
                signed += 1
            except Rejected:
                pass
        self.assertGreaterEqual(signed, w.k, "the honest claimer can no longer reach k auditor signatures")

    def test_while_the_first_claim_can_still_be_sealed_a_second_is_refused(self):
        """What must stay true after the fix: inside the first claim's expiry nobody gets two."""
        from sigil.witness import Rejected
        w = self.w
        mallory, honest = w.holder("mallory"), w.holder("honest")
        self.auditors[0].sign(w.claim_request(mallory, w.proof)[0])
        with self.assertRaises(Rejected):
            self.auditors[0].sign(w.claim_request(honest, w.proof)[0])

    def test_the_margin_and_the_same_claim(self):
        """Just inside expires + skew a different claim is still refused; the same claim can be re-signed."""
        from sigil.witness import Rejected
        w = self.w
        mallory, honest = w.holder("mallory"), w.holder("honest")
        held = w.claim_request(mallory, w.proof)[0]
        a = self.auditors[0]
        a.sign(held)
        w.net.clock.advance(held["expires"] - int(w.net.clock()) + 100)   # past expires, inside the 120 s margin
        with self.assertRaises(Rejected):
            a.sign(w.claim_request(honest, w.proof)[0])
        again = dict(held, expires=int(w.net.clock()) + 600)    # the same claim with a new expiry
        a.sign(again)                                # is not a second claim

    def test_a_store_from_before_the_fix_keeps_blocking(self):
        import os
        import sqlite3
        from sigil.auditor import Auditor
        from sigil.witness import Rejected
        w = self.w
        path = os.path.join(w.dir, "legacy.db")
        db = sqlite3.connect(path)
        db.execute("CREATE TABLE signed (bond_sigil TEXT PRIMARY KEY, tid TEXT NOT NULL)")
        db.commit()
        db.close()
        a = Auditor(w.auditor_keys[0], w.net, w.policy(), path)     # migrates in place
        self.addCleanup(a.close)
        mallory, honest = w.holder("mallory"), w.holder("honest")
        a.sign(w.claim_request(mallory, w.proof)[0])
        a.close()
        db = sqlite3.connect(path)
        db.execute("UPDATE signed SET expires = NULL")
        db.commit()
        db.close()
        a = Auditor(w.auditor_keys[0], w.net, w.policy(), path)
        self.addCleanup(a.close)
        w.net.clock.advance(100000)
        with self.assertRaises(Rejected):
            a.sign(w.claim_request(honest, w.proof)[0])


if __name__ == "__main__":
    unittest.main()
