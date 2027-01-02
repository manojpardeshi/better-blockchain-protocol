"""Handed-over evidence is stored once per meaning and in bounded form (SPEC §5.3, §5.4), and two
limits of what STATUS tells a holder that are accepted, pinned here (§4 rule 3b, residuals)."""

import unittest

from sigil import Network, locks, model
from sigil.charter import charter_body, charter_hash, successor_clause
from sigil.crypto import KeyPair
from sigil.encoding import canonical, hash_preimage
from sigil.succession import Standby
from sigil.witness import (CONTESTED, MAX_AUTH_BYTES, MAX_STATUS_SCAN, Rejected, Witness, authorises,
                           bounded_auth, compact_evidence)
from tests.test_status_evidence import BLOCKED, Scene

JUNK = "j" * (2 * MAX_AUTH_BYTES)


class Coin:
    def __init__(self, lock=None, members=4):
        self.net = Network()
        self.X = self.net.create_constellation("x", members)
        self.owner = KeyPair.generate()
        self.exp = int(self.net.clock()) + 10 ** 6
        self.lock = lock or locks.sig(self.owner.pk)
        self.p = model.parcel(self.X, "a", 1, self.lock, "s")
        self.s = model.sigil_of(self.p)

    def header(self, gen, tag, extra=()):
        return {"inputs": [[self.s, gen], *extra], "body": tag * 64}

    def auth(self, header, expires=None, keys=None):
        expires = expires or self.exp
        u = locks.empty_unlock(expires)
        for k in keys or [self.owner]:
            u["sigs"][k.pk] = locks.sign_unlock(k, self.s, model.transition_id(header), expires)
        return {"home": self.X, "lock": self.lock, "salt": "s", "unlock": u, "header": header}

    def req(self, auth):
        return {"sigil": self.s, **auth}

    def rotate(self, extra, holders=None):
        """A new member (fresh key) adopting a quorum's snapshots, ``extra`` handed over first."""
        cur = self.net.registry.latest(self.X)
        kp = KeyPair.generate()
        nxt = charter_body("x", cur["version"] + 1, [kp.pk], charter_hash(cur))
        sigs, snaps = {}, []
        for w in holders or self.net.witnesses(self.X)[:3]:
            sig, snap = w.freeze(nxt)
            sigs[w.pk] = sig
            snaps.append(snap)
        self.net.registry.add_chain(self.X, self.net.registry.chain(self.X) + [{"body": nxt, "sigs": sigs}])
        w = Witness(kp, self.net.registry, self.net.clock)
        w.adopt(self.X, nxt["version"], [extra] + snaps)
        return w


class TheMinimalForm(unittest.TestCase):
    def test_an_authorisation_a_spend_would_take_is_kept_byte_for_byte(self):
        c = Coin()
        a = c.auth(c.header(0, "1"))
        a["unlock"]["note"] = "x" * 100
        self.assertIs(bounded_auth(c.s, a), a)

    def test_every_unsigned_part_of_an_oversized_one_is_dropped(self):
        pre = "ab" * 32
        kps = [KeyPair.generate() for _ in range(3)]
        accused = KeyPair.generate()
        lock = locks.all_of(locks.multi(2, [k.pk for k in kps]), locks.hashlock(hash_preimage(pre)),
                            locks.equivocation(accused.pk))
        c = Coin(lock=lock)

        def vote(tid):
            v = {"constellation": "c" * 64, "version": 0, "witness": accused.pk, "sigil": "s" * 64, "gen": 0,
                 "tid": tid, "time": 1}
            return {**v, "sig": accused.sign("vote", model.vote_payload(v))}

        a = c.auth(c.header(0, "1"), keys=kps[:2])
        proof = {"a": vote("1" * 64), "b": vote("2" * 64)}
        a["unlock"]["preimages"] = {hash_preimage(pre): pre}
        a["unlock"]["equivocations"] = [proof]
        self.assertEqual(authorises(c.s, a), (0, model.transition_id(a["header"])))
        padded = dict(a, junk=JUNK, unlock={
            **a["unlock"], "junk": JUNK,
            "sigs": {**a["unlock"]["sigs"], kps[2].pk: "00" * 64, "stranger": JUNK},
            "preimages": {**a["unlock"]["preimages"], "f" * 64: JUNK},
            "equivocations": [{"a": JUNK}, dict(proof, junk=JUNK, a=dict(proof["a"], junk=JUNK)), proof]})
        out = bounded_auth(c.s, padded)
        self.assertEqual(canonical(out), canonical(a))

    def test_adopt_stores_and_status_returns_the_bounded_entry(self):
        c = Coin()
        a = c.auth(c.header(0, "1"))
        for w in c.net.witnesses(c.X):
            w.spend(c.req(a))
        big = dict(a, junk=JUNK, unlock=dict(a["unlock"], junk=JUNK))
        w = c.rotate({c.s: [{"kind": "bind", "gen": 9, "auth": big, "pad": JUNK}]})
        self.assertEqual(w.records[c.s].log, [{"kind": "bind", "gen": 0, "auth": a}])
        self.assertEqual(w.status(c.s, 0)["auths"][0]["auth"], a)

    def test_a_record_an_earlier_build_stored_is_never_sent_as_it_is(self):
        c = Coin()
        a = c.auth(c.header(0, "1"))
        w = c.net.witnesses(c.X)[0]
        w.spend(c.req(a))
        rec = w.records[c.s]
        rec.log = [{"kind": "bind", "gen": 0, "auth": dict(a, junk=JUNK)}]
        rec.votes = [dict(v, junk=JUNK) for v in rec.votes]
        st = w.status(c.s, 0)
        self.assertEqual(st["auths"][0]["auth"], a)
        self.assertLess(len(canonical(st)), MAX_AUTH_BYTES)


class OneEntryPerMeaning(unittest.TestCase):
    def test_the_latest_expiry_stands_for_every_authorisation_of_a_binding(self):
        c = Coin()
        h = c.header(0, "1")
        early, late = c.auth(h, c.exp), c.auth(h, c.exp + 100)
        for w in c.net.witnesses(c.X):
            w.spend(c.req(early))
        variants = [{"kind": "bind", "gen": i, "auth": dict(late, pad=i)} for i in range(70)]
        w = c.rotate({c.s: variants})
        (entry,) = [e for e in w.records[c.s].log if e["kind"] == "bind"]
        self.assertEqual(entry["auth"]["unlock"]["expires"], c.exp + 100)
        self.assertEqual(w.records[c.s].tid, model.transition_id(h))

    def test_distinct_bindings_releases_and_seals_survive(self):
        # Two generations of one coin: bound, released by a proof, bound again. Variants of every
        # entry are handed over beside them.
        c = Coin()
        x = model.parcel(c.X, "a", 1, c.lock, "kill")
        k = model.sigil_of(x)
        h0 = c.header(0, "1", [[k, 0]])
        kill = {"inputs": [[k, 0]], "body": "2" * 64}
        u = locks.empty_unlock(c.exp)
        u["sigs"][c.owner.pk] = locks.sign_unlock(c.owner, k, model.transition_id(kill), c.exp)
        ws = c.net.witnesses(c.X)
        seal = model.seal_from_votes([w.spend({"sigil": k, "header": kill, "home": c.X, "lock": c.lock,
                                               "salt": "kill", "unlock": u}) for w in ws])
        proof = {"kind": "seal", "sigil": k, "gen": 0, "seal": seal,
                 "parcel": {"home": c.X, "lock": c.lock, "salt": "kill"}}
        for w in ws:
            w.spend(c.req(c.auth(h0)))
            w.release(c.s, proof)
            w.spend(c.req(c.auth(c.header(1, "3"))))
        release = next(e for e in ws[0].records[c.s].log if e["kind"] == "release")
        copies = [dict(release, pad=i, proof=dict(proof, pad=i)) for i in range(50)]
        w = c.rotate({c.s: copies})
        kinds = [(e["kind"], e["gen"]) for e in w.records[c.s].log]
        self.assertEqual(sorted(kinds), [("bind", 0), ("bind", 1), ("release", 0)])
        self.assertEqual((w.records[c.s].gen, w.records[c.s].tid), (1, model.transition_id(c.header(1, "3"))))
        self.assertLess(len(canonical(w.records[c.s].log)), 8192)

    def test_a_releases_cited_charter_version_and_an_unverified_release_are_not_merged(self):
        entry = {"kind": "release", "gen": 0, "tid": "t", "header": {}}

        def proof(version, pad=0):
            return {"kind": "seal", "seal": {"constellation": "c", "version": version}, "pad": "p" * pad}
        kept = compact_evidence("s", [dict(entry, proof=proof(0, 9)), dict(entry, proof=proof(1)),
                                      dict(entry, proof=proof(0))], {"t"})
        self.assertEqual([e["proof"] for e in kept], [proof(0), proof(1)])
        unverified = [dict(entry, proof=proof(0, i)) for i in range(3)]
        self.assertEqual(compact_evidence("s", unverified, set()), unverified)

    def test_the_standby_handover_is_compacted_too(self):
        net = Network()
        kp = KeyPair.generate()
        ws = [KeyPair.generate().pk]
        body = charter_body("s", 0, ws, None, successor_clause([kp.pk], 100))
        X = "c" * 64
        net.registry.charter = lambda cid, v: body
        owner = KeyPair.generate()
        lock = locks.sig(owner.pk)
        s = model.sigil_of({"home": X, "lock": lock, "salt": "s"})
        h = {"inputs": [[s, 0]], "body": "1" * 64}
        u = locks.empty_unlock(10 ** 10)
        u["sigs"][owner.pk] = locks.sign_unlock(owner, s, model.transition_id(h), 10 ** 10)
        a = {"home": X, "lock": lock, "salt": "s", "unlock": u, "header": h}
        m = Standby(kp, net.registry, net.clock)
        m.enter(X, 0, [{s: [{"kind": "bind", "gen": i, "auth": dict(a, pad=JUNK[i:])} for i in range(5)]}])
        self.assertEqual(m.mirror[s], [{"kind": "bind", "gen": 0, "auth": a}])
        self.assertEqual(m.status(s, 0)["auths"][0]["auth"], a)


class AcceptedLimits(unittest.TestCase):
    """SPEC §4 rule 3b, residuals (c) and (e). Both concern only what the holder of a coin's lock is
    told about authorisations of that lock: neither lets anyone obtain a second seal."""

    def test_only_the_lock_can_fill_the_scan(self):
        c = Coin()
        for w in c.net.witnesses(c.X):
            w.spend(c.req(c.auth(c.header(0, "1"))))
        other = KeyPair.generate()
        forged = [{"kind": "bind", "gen": 0, "auth": c.auth({"inputs": [[c.s, 0]], "body": f"{i:064x}"},
                                                            keys=[other])} for i in range(MAX_STATUS_SCAN + 1)]
        w = c.rotate({c.s: forged})
        self.assertEqual(len(w.records[c.s].log), 1)

    def test_more_than_the_scan_of_the_holders_own_authorisations_hides_evidence(self):
        sc = Scene(4, required=True)
        live, deliver, _ = sc.authorise()
        deliver(sc.members[:1])                          # the other three requests are lost
        sc.lose_pledge()
        with self.assertRaisesRegex(ValueError, BLOCKED):
            sc.alice.authorise(*sc.next_payment())
        holder = sc.members[0]
        rec = holder.records[sc.sigil]                   # as only as many owner-signed authorisations can
        rec.log = [{"kind": "bind", "auth": {"header": {"inputs": [[sc.sigil, 0]], "body": f"{i:064x}"}}}
                   for i in range(MAX_STATUS_SCAN)] + rec.log
        st = holder.status(sc.sigil, 0)
        self.assertEqual((st["tid"], st["auths"]), (live, []))
        header, body = sc.next_payment()
        unlocks = sc.alice.authorise(header, body)       # the holder is not warned
        self.assertIsNotNone(sc.alice.seal(header, body, unlocks))
        self.assertEqual(holder.records[sc.sigil].tid, live)     # one vote of 3 for it: never sealed

    def test_a_contested_candidate_below_the_records_generation_is_not_reported_as_the_coins(self):
        sc = Scene(4)
        coin = Coin.__new__(Coin)
        coin.net, coin.X, coin.s = sc.net, sc.X, sc.sigil
        t, deliver, req = sc.authorise()
        deliver(sc.members[:1])                          # T at generation 0 reaches one member
        sc.lose_pledge()
        # The same owner releases generation 0 elsewhere, binds at 1 and releases that too.
        owner = next(k for pk, k in sc.alice.keys.items() if pk == sc.parcel["lock"]["pk"])
        kill = sc.net.create_constellation("k", 1)
        x = {"home": kill, "lock": sc.parcel["lock"], "salt": "kill"}
        k = model.sigil_of(x)

        def auth(sigil, home, lock, salt, header):
            u = locks.empty_unlock(req["unlock"]["expires"])
            u["sigs"][owner.pk] = locks.sign_unlock(owner, sigil, model.transition_id(header), u["expires"])
            return {"sigil": sigil, "header": header, "home": home, "lock": lock, "salt": salt, "unlock": u}

        h2 = {"inputs": [[sc.sigil, 1], [k, 0]], "body": "2" * 64}
        other = {"inputs": [[k, 0]], "body": "3" * 64}
        seal = model.seal_from_votes([w.spend(auth(k, kill, x["lock"], "kill", other))
                                      for w in sc.net.witnesses(kill)])
        for m in sc.members[1:]:
            m.spend(auth(sc.sigil, sc.X, sc.parcel["lock"], sc.parcel["salt"], h2))
            m.release(sc.sigil, {"kind": "seal", "sigil": k, "gen": 0, "seal": seal, "parcel": x})
        sc.net.rotate(sc.X, [KeyPair.generate() for _ in range(4)])
        members = sc.net.all_witnesses(sc.X)
        sc.alice.evidence_required.add(sc.X)
        contested = [m for m in members if m.records[sc.sigil].tid == CONTESTED]
        self.assertTrue(contested)
        for m in contested:
            st = m.status(sc.sigil, 0)
            self.assertEqual((st["gen"], [(a["gen"], a["tid"]) for a in st["auths"]]), (2, [(0, t)]))
        # The wallet, at generation 0, is not told "bound": it signs, and nothing can come of it,
        # since every member holding the release of generation 1 is past generation 0 for good.
        header, body = sc.next_payment()
        unlocks = sc.alice.authorise(header, body)
        spend = auth(sc.sigil, sc.X, sc.parcel["lock"], sc.parcel["salt"], header)
        spend["unlock"] = unlocks[sc.sigil]
        for m in members:
            with self.assertRaises(Rejected):
                m.spend(spend)


if __name__ == "__main__":
    unittest.main()
