"""The size of a hand-over (docs/design/HANDOVER_SIZE.md): sending it merged changes nothing an adopter
ends up with, the size is asked before anything is frozen, and the votes of one sigil stop growing with
every version."""

import tempfile
import unittest

from sigil import KeyPair, Network, model
from sigil.charter import charter_body, charter_hash
from sigil.handover import estimate, preflight
from sigil.store import WitnessStore
from sigil.succession import Standby, StandbyStore, merge_snapshots
from sigil.witness import Rejected, Witness
from tests.test_release_certificate import Payment


def new_store(case, kind=WitnessStore):
    d = tempfile.TemporaryDirectory()
    case.addCleanup(d.cleanup)
    st = kind(f"{d.name}/store.db")
    case.addCleanup(st.close)
    return st


def rows(store) -> list:
    return store.db.execute("SELECT kind, key, value FROM log ORDER BY kind, key").fetchall()


def rich_home():
    """A home with a committee whose members hold bindings, votes, a contested sigil and a release certificate."""
    keys = [KeyPair.generate() for _ in range(4)]
    p = Payment(Network(), successor={"keys": keys, "dead_man": 100})
    p.expire()
    assert p.alice.release_expired_pledges() == [p.sigil]                  # a certificate
    bob_addr = p.bob.address()
    p.alice.pay(p.bob, p.usd, 7)                                           # bindings, votes, seals
    for i in range(3):
        p.alice.pay(p.bob, p.usd, 2)
    # Two authorisations of one coin reach different members: contested after a hand-over.
    h = next(h for h in p.alice.holdings.values())
    s, auths = h["sigil"], []
    for memo in ("left", "right"):
        header, body, tid = p.alice.prepare([h["ref"]], [model.parcel(
            bob_addr["home"], h["parcel"]["asset"], h["parcel"]["amount"], bob_addr["lock"], bob_addr["salt"])],
            memo=memo)
        unlocks = p.alice.authorise(header, body)
        p.alice.pledged.pop(s)
        p.alice.pending.pop(tid, None)
        auths.append({"sigil": s, "header": header, "home": p.X, "lock": h["parcel"]["lock"],
                      "salt": h["parcel"]["salt"], "unlock": unlocks[s]})
        p.alice._bound_elsewhere = lambda *a: False
    for i, m in enumerate(p.net.committees[p.X]):
        m.mirror_bind(dict(auths[i // 2], version=0))
    for i, w in enumerate(p.members()):
        acks = [m.mirror_bind(dict(auths[i // 2], version=0)) for m in p.net.committees[p.X]]
        w.spend(dict(auths[i // 2], mirror=acks))
    return p


class MergedIsTheSameHandover(unittest.TestCase):
    def setUp(self):
        self.p = p = rich_home()
        cur = p.net.registry.latest(p.X)
        self.member = KeyPair.generate()
        self.standby = KeyPair.generate()
        self.nxt = charter_body(cur["name"], 1, [self.member.pk], charter_hash(cur),
                                {"committee": [self.standby.pk], "dead_man": 100})
        sigs, self.snaps = {}, []
        for w in p.members()[:3]:
            sigs[w.pk], snap = w.freeze(self.nxt)
            self.snaps.append(snap)
        for m in p.net.committees[p.X][:3]:
            sigs[m.pk], snap = m.succeed(self.nxt, dict(sigs))
            self.snaps.append(snap)
        p.net.registry.add_chain(p.X, p.net.registry.chain(p.X) + [{"body": self.nxt, "sigs": sigs}])
        # Malformed parts are skipped alike.
        first = next(iter(self.snaps[0]))
        self.snaps.insert(1, "junk")
        self.snaps.append({first: "not a list", "ab" * 32: [5, None], "cd" * 32: []})

    def test_adopt_stores_the_same_bytes(self):
        stored = []
        for snapshots in (self.snaps, [merge_snapshots(self.snaps)]):
            st = new_store(self)
            w = Witness(self.member, self.p.net.registry, self.p.net.clock, store=st)
            w.adopt(self.p.X, 1, snapshots)
            stored.append((rows(st), list(w.records)))
        self.assertEqual(stored[0], stored[1])
        records = [r for r in stored[0][0] if r[0] == "record"]
        self.assertGreater(len(records), 4)
        self.assertIn("!contested", str(records))
        self.assertIn('"expired"', str(records))

    def test_standby_stores_the_same_bytes(self):
        stored = []
        for snapshots in (self.snaps, [merge_snapshots(self.snaps)]):
            st = new_store(self, StandbyStore)
            m = Standby(self.standby, self.p.net.registry, self.p.net.clock, store=st)
            m.enter(self.p.X, 1, snapshots)
            stored.append(rows(st))
        self.assertEqual(stored[0], stored[1])

    def test_merged_is_smaller(self):
        import json
        self.assertLess(len(json.dumps([merge_snapshots(self.snaps)])) * 2, len(json.dumps(self.snaps)))


class TheEstimate(unittest.TestCase):
    def report(self, size, votes=0):
        return {"sigils": 1, "bytes": size, "vote_bytes": votes, "retired": False}

    def test_it_counts_the_bindings_once_and_every_signers_votes(self):
        group = [self.report(1000, 400)] * 4
        self.assertEqual(estimate(group, 4, [], 0, []), int(1.15 * (600 + 3 * 400)))
        self.assertEqual(estimate([], 4, group, 4, [], succession=True), int(1.15 * 1000))

    def test_f_faulty_members_can_neither_block_nor_hide(self):
        honest = [self.report(1000)] * 3
        self.assertEqual(estimate(honest + [self.report(10 ** 12)], 4, [], 0, []), 1150)
        self.assertEqual(estimate(honest + [self.report(0)], 4, [], 0, []), 1150)
        self.assertIsNone(estimate(honest[:1], 4, [], 0, []))

    def test_it_is_near_what_is_really_sent(self):
        import json
        p = rich_home()
        sizes = [w.handover_size() for w in p.members()]
        cur = p.net.registry.latest(p.X)
        nxt = charter_body(cur["name"], 1, [KeyPair.generate().pk], charter_hash(cur))
        snaps = [w.freeze(nxt)[1] for w in p.members()[:3]]
        sent = len(json.dumps([merge_snapshots(snaps)]))
        guess = estimate(sizes, 4, [], 0, [])
        self.assertLess(sent * 0.9, guess)
        self.assertLess(guess, sent * 1.6)

    def test_a_version_already_frozen_is_completed_not_refused(self):
        class Member:
            def __init__(self, retired):
                self.retired_ = retired

            def handover_size(self, _ck):
                return {"sigils": 1, "bytes": 10 ** 9, "vote_bytes": 0, "retired": self.retired_}

        with self.assertRaisesRegex(RuntimeError, "nothing was frozen"):
            preflight([Member(False)] * 4, 4, [], 0, [], 1000)
        preflight([Member(True), *[Member(False)] * 3], 4, [], 0, [], 1000)

    def test_an_older_member_is_no_objection(self):
        class Old:
            def handover_size(self, _ck):
                raise Rejected("unknown method 'handover_size'")

        preflight([Old()] * 4, 4, [], 0, [], 1)


class VotesOfOneSigilStopGrowing(unittest.TestCase):
    def test_re_used_keys_voting_an_inherited_binding_version_after_version(self):
        ckeys = [KeyPair.generate() for _ in range(4)]
        p = Payment(Network(), successor={"keys": ckeys, "dead_man": 100})
        keys = [w.kp for w in p.members()]
        base = {k: p.req[k] for k in ("sigil", "header", "home", "lock", "salt", "unlock")}
        for version in range(6):
            acks = [m.mirror_bind(dict(base, version=version)) for m in p.net.committees[p.X]]
            for w in p.members():
                w.spend(dict(p.req, mirror=acks))
            p.net.rotate(p.X, keys, successor={"keys": ckeys, "dead_man": 100})
        for m in p.net.committees[p.X]:
            votes = [e["vote"] for e in m.mirror[p.sigil] if e["kind"] == "vote"]
            self.assertEqual(sorted(v["witness"] for v in votes), sorted(k.pk for k in keys))
            self.assertEqual({v["version"] for v in votes}, {5})
        # Every re-used key still knows what it voted: it takes no other transition at this generation.
        for w in p.members():
            self.assertEqual({(v["gen"], v["tid"]) for v in w.records[p.sigil].votes}, {(0, p.tid)})


if __name__ == "__main__":
    unittest.main()
