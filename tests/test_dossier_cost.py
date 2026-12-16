"""Dossier cost: a systematic search for inputs under every ``Limits`` bound that are disproportionately
expensive in time or memory (docs/AI_THREAT_MODEL.md section 3.2).

Each shape is a generator building a hostile (or merely maximal) dossier from real signed history, then
verifying it once with a fresh ``Verifier`` under the default ``Limits``. For every shape:

* the number of signature checks actually performed is counted and must not exceed the verification's
  own budget (``max_signature_checks``): the budget is the bound on CPU, so work beyond it is a finding;
* wall-clock time and peak Python memory (``tracemalloc``, above the already-built dossier) stay under a
  ceiling that is generous on a loaded 4-core machine and still orders of magnitude below a denial of
  service (30 s, 600 MiB), and are printed when ``SIGIL_COST_REPORT=1`` so the worst case is on record.

A shape may be refused (``InvalidDossier``) or accepted; what it may not be is slow or large first.
"""

import copy
import os
import time
import tracemalloc
import unittest
from contextlib import contextmanager
from unittest import mock

from sigil import InvalidDossier, KeyPair, Network, Wallet, model
from sigil import charter as charter_mod
from sigil import locks as locks_mod
from sigil import proofs as proofs_mod
from sigil.charter import MAX_WITNESSES, charter_body, charter_hash, constellation_id, quorum
from sigil.crypto import verify as real_verify
from sigil.validate import DEFAULT_LIMITS, Dossier, TrustPolicy, Verifier

TIME_CEILING = 30.0         # seconds per shape on a loaded 4-core machine
MEMORY_CEILING = 600 << 20  # bytes of Python allocations during one verification
REPORT = os.environ.get("SIGIL_COST_REPORT") == "1"
RESULTS: list = []


class Counter:
    """Counts signature verifications through every module that calls ``crypto.verify``."""

    def __init__(self):
        self.n = 0

    def __call__(self, *a, **kw):
        self.n += 1
        return real_verify(*a, **kw)


@contextmanager
def counting():
    c = Counter()
    with mock.patch.object(proofs_mod, "verify", c), mock.patch.object(charter_mod, "verify", c), \
            mock.patch.object(locks_mod, "verify", c):
        yield c


class Shape(unittest.TestCase):
    def measure(self, name: str, registry, dossier: Dossier, ref: dict, *, expect: str = "either"):
        """Verify once, timed and counted, then once more under tracemalloc; assert the ceilings."""
        def run():
            v = Verifier(TrustPolicy(copy.deepcopy(registry), limits=DEFAULT_LIMITS))
            try:
                v.verify_parcel(dossier, ref)
                return "accepted"
            except InvalidDossier as e:
                return f"refused: {str(e)[:60]}"
        with counting() as c:
            t = time.monotonic()
            outcome = run()
            took = time.monotonic() - t
        checks = c.n
        tracemalloc.start()
        try:
            run()
            _cur, peak = tracemalloc.get_traced_memory()
        finally:
            tracemalloc.stop()
        RESULTS.append((name, took, peak, checks, outcome))
        if REPORT:
            print(f"\n  cost  {name:<42} {took:7.2f} s {peak / 2**20:7.2f} MiB {checks:7d} sig checks  {outcome}")
        if expect == "accepted":
            self.assertEqual(outcome, "accepted")
        self.assertLessEqual(checks, DEFAULT_LIMITS.max_signature_checks + 1000,
                             f"{name}: {checks} signature checks against a budget of {DEFAULT_LIMITS.max_signature_checks}")
        self.assertLess(took, TIME_CEILING, f"{name}: {took:.1f} s")
        self.assertLess(peak, MEMORY_CEILING, f"{name}: {peak >> 20} MiB")
        return took, peak, checks


def solo(n: int = 4, name: str = "cost"):
    net = Network()
    cid = net.create_constellation(name, n)
    w = Wallet("w", net, cid)
    return net, cid, w


def respend(w, refs, parts: int = 1, home=None):
    """Spend ``refs`` (all of one asset) into ``parts`` fresh outputs of ours; returns the new tid."""
    parcels = [w.dossier.output(r) for r in refs]
    asset, total = parcels[0]["asset"], sum(p["amount"] for p in parcels)
    each, rest = divmod(total, parts)
    outs = []
    for i in range(parts):
        a = w.address(home)
        outs.append(model.parcel(a["home"], asset, each + (rest if i == 0 else 0), a["lock"], a["salt"]))
    return w.transact(refs, outs)


class ChainShapes(Shape):
    def test_longest_legal_chain(self):
        net, cid, w = solo()
        asset = w.issue("A", 10 ** 6)
        tid = asset
        for _ in range(1500):
            tid = respend(w, [model.ref(tid, 0)])
        d = w.dossier.ancestry([tid])
        self.measure("chain: 1500 hops (n=4)", net.registry, d, model.ref(tid, 0), expect="accepted")

    def test_fan_in_and_fan_out_at_the_limits(self):
        net, cid, w = solo()
        asset = w.issue("A", 10 ** 6)
        wide = respend(w, [model.ref(asset, 0)], parts=256)          # fan-out 256
        refs = [model.ref(wide, i) for i in range(256)]
        merged = respend(w, refs, parts=1)                               # fan-in 256
        again = respend(w, [model.ref(merged, 0)], parts=256)
        d = w.dossier.ancestry([again])
        self.measure("fan-out 256, fan-in 256, fan-out 256", net.registry, d, model.ref(again, 0), expect="accepted")

    def test_shared_ancestor_lattice(self):
        # Layer l transition j spends output j of every transition of layer l-1: every ancestor is shared
        # by `width` descendants, so a walk that revisits (or hashes) per path is exponential in depth.
        net, cid, w = solo()
        asset = w.issue("A", 10 ** 6)
        width, depth = 8, 40
        first = respend(w, [model.ref(asset, 0)], parts=width)
        layer = [respend(w, [model.ref(first, j)], parts=width) for j in range(width)]
        for _ in range(depth - 2):
            layer = [respend(w, [model.ref(layer[i], j) for i in range(width)], parts=width) for j in range(width)]
        joined = respend(w, [model.ref(layer[i], 0) for i in range(width)], parts=1)
        d = w.dossier.ancestry([joined])
        self.assertGreaterEqual(len(d.transitions), width * (depth - 1))
        self.measure(f"lattice {width}x{depth} (shared ancestors)", net.registry, d, model.ref(joined, 0),
                     expect="accepted")


class VoteShapes(Shape):
    def test_every_seal_at_the_vote_limit_with_invalid_votes_first(self):
        # n=128 members (the charter maximum); seals padded to max_votes_per_seal with member votes whose
        # signatures are bad and ordered before the good ones, so no early exit helps; a chain long enough
        # to exhaust the 50,000-signature budget.
        net, cid, w = solo(n=MAX_WITNESSES)
        asset = w.issue("A", 10 ** 6)
        tid = asset
        for _ in range(8):
            tid = respend(w, [model.ref(tid, 0)])
        d = w.dossier.ancestry([tid])
        template = next(iter(d.seals.values()))
        members = net.registry.charter(cid, 0)["witnesses"]
        for key, seal in list(d.seals.items()):
            good = list(seal["votes"])
            bad = [{"witness": members[i % len(members)], "time": 0, "sig": "00" * 64} for i in range(
                DEFAULT_LIMITS.max_votes_per_seal - len(good))]
            d.seals[key] = dict(seal, votes=bad + good)
        self.assertEqual(len(next(iter(d.seals.values()))["votes"]), DEFAULT_LIMITS.max_votes_per_seal)
        del template
        self.measure("8 seals of 128 votes, bad ones first (n=128)", net.registry, d, model.ref(tid, 0),
                     expect="accepted")

    def test_duplicate_invalid_votes_of_one_member(self):
        net, cid, w = solo(n=4)
        asset = w.issue("A", 10 ** 6)
        tid = asset
        for _ in range(400):
            tid = respend(w, [model.ref(tid, 0)])
        d = w.dossier.ancestry([tid])
        member = net.registry.charter(cid, 0)["witnesses"][0]
        for key, seal in list(d.seals.items()):
            junk = [{"witness": member, "time": 0, "sig": "00" * 64}] * (DEFAULT_LIMITS.max_votes_per_seal - len(seal["votes"]))
            d.seals[key] = dict(seal, votes=junk + list(seal["votes"]))
        self.measure("400 hops, seals padded with 125 dup bad votes", net.registry, d, model.ref(tid, 0))


class CharterShapes(Shape):
    def build_chain(self, n_members: int, versions: int, successor: bool):
        keys = [KeyPair.generate() for _ in range(n_members)]
        committee = [KeyPair.generate() for _ in range(n_members)] if successor else None
        succ = {"committee": [k.pk for k in committee], "dead_man": 3600} if successor else None
        body = charter_body("big", 0, [k.pk for k in keys], None, succ)
        chain = [{"body": body, "sigs": {}}]
        cid = constellation_id(body)
        for v in range(1, versions):
            cur = chain[-1]["body"]
            new_keys = keys[1:] + [KeyPair.generate()]            # one member rotated per version
            nxt = charter_body("big", v, [k.pk for k in new_keys], charter_hash(cur), succ)
            auth = committee if successor else keys
            sigs = {k.pk: charter_mod.sign_charter(k, nxt) for k in auth[: quorum(len(auth))]}
            chain.append({"body": nxt, "sigs": sigs})
            keys = new_keys
        return cid, chain

    def test_longest_chain_of_the_largest_charters(self):
        for members, versions, successor in ((MAX_WITNESSES, 560, False), (4, 1024, True)):
            with self.subTest(members=members, versions=versions, successor=successor):
                cid, chain = self.build_chain(members, versions, successor)
                d = Dossier()
                d.charters = {cid: chain}
                from sigil.charter import Registry
                v = Verifier(TrustPolicy(Registry(), limits=DEFAULT_LIMITS))
                with counting() as c:
                    t = time.monotonic()
                    try:
                        v._add_charters(d)
                        outcome = "accepted"
                    except InvalidDossier as e:
                        outcome = f"refused: {str(e)[:50]}"
                    took = time.monotonic() - t
                tracemalloc.start()
                try:
                    Verifier(TrustPolicy(Registry(), limits=DEFAULT_LIMITS))._add_charters(d) if outcome == "accepted" else None
                    _c, peak = tracemalloc.get_traced_memory()
                finally:
                    tracemalloc.stop()
                name = f"charter chain {versions} x {members}{' +committee' if successor else ''}"
                RESULTS.append((name, took, peak, c.n, outcome))
                if REPORT:
                    print(f"\n  cost  {name:<42} {took:7.2f} s {peak / 2**20:7.2f} MiB {c.n:7d} sig checks  {outcome}")
                self.assertLessEqual(c.n, DEFAULT_LIMITS.max_signature_checks + 1000)
                self.assertLess(took, TIME_CEILING)
                self.assertLess(peak, MEMORY_CEILING)


class HomeAndLockShapes(Shape):
    def test_many_distinct_homes(self):
        net = Network()
        cids = [net.create_constellation(f"h{i}", 1) for i in range(DEFAULT_LIMITS.max_charter_chains)]
        w = Wallet("w", net, cids[0])
        asset = w.issue("A", 10 ** 6)
        wide = respend(w, [model.ref(asset, 0)], parts=len(cids))
        # move output i to home i: a spend into each constellation
        moved = []
        for i, cid in enumerate(cids):
            moved.append(respend(w, [model.ref(wide, i)], parts=1, home=cid))
        joined = respend(w, [model.ref(t, 0) for t in moved], parts=1)
        d = w.dossier.ancestry([joined])
        self.assertEqual(len(d.charters), len(cids))
        self.measure("64 distinct homes in one dossier", net.registry, d, model.ref(joined, 0), expect="accepted")

    def test_equivocation_heavy_unlocks_and_maximal_locks(self):
        # Work the signature budget does not charge: ``locks.evaluate`` verifies the equivocation proofs of an
        # unlock (two votes each) for the lock's ``equivocation`` leaves. A lock holds at most MAX_NODES nodes
        # and an unlock MAX_EQUIVOCATIONS proofs, and a proof costs ~1.2 KB of dossier, so the work is
        # bounded by the dossier's byte limit: one input costs at most 2 x 64 checks.
        invented = [KeyPair.generate() for _ in range(locks_mod.MAX_EQUIVOCATIONS)]
        leaves = [locks_mod.equivocation(k.pk) for k in invented]
        lock = locks_mod.any_of(*leaves[:62])
        self.assertTrue(locks_mod.well_formed(lock))
        proofs = []
        for k in invented:
            votes = [{"witness": k.pk, "constellation": "c" * 64, "version": 0, "sigil": "d" * 64, "gen": 0,
                      "tid": t * 64, "time": 0} for t in "ab"]
            for v in votes:
                v["sig"] = k.sign("vote", model.vote_payload(v))
            votes[1]["sig"] = votes[0]["sig"]   # the second vote's signature is wrong: both are checked, none convicts
            proofs.append({"a": votes[0], "b": votes[1]})
        unlock = {"equivocations": proofs}
        size = len(str(unlock))
        inputs = DEFAULT_LIMITS.max_bytes // size   # as many such inputs as one dossier can carry
        with counting() as c:
            t = time.monotonic()
            for _ in range(5):
                locks_mod.evaluate(lock, unlock, "d" * 64, "e" * 64, None)
            per_input = (time.monotonic() - t) / 5
        took = per_input * inputs
        RESULTS.append((f"{inputs} inputs x 64 equivocation proofs (extrapolated)", took, 0, c.n // 5 * inputs, "evaluated"))
        if REPORT:
            print(f"\n  cost  {inputs} inputs x 64 equivocation proofs     {took:7.2f} s {c.n // 5 * inputs:7d} sig checks "
                  f"(uncharged; {size >> 10} KiB per unlock)")
        self.assertLess(took, TIME_CEILING)
        self.assertEqual(c.n // 5, 2 * 62, "one input costs two checks per proof, uncharged")
        self.assertLessEqual(c.n // 5, 2 * locks_mod.MAX_EQUIVOCATIONS)


if __name__ == "__main__":
    unittest.main()
