"""A hand-over in pages (docs/WIRE.md "Hand-over in pages"): the adopter ends with exactly what one request
holding the same evidence gives it, or adopts nothing, whatever is done to the pages on the way."""

import json
import time
import unittest
from unittest import mock

from sigil import KeyPair, Network, Wallet, paging
from sigil.charter import Registry, charter_body, charter_hash
from sigil.encoding import canonical, digest
from sigil.handover import preflight, report
from sigil.protections import home_report
from sigil.server import RemoteNetwork, RemoteStandby, RemoteWitness, StandbyServer, Unreachable, WitnessServer
from sigil.succession import Standby, StandbyStore, merge_snapshots
from sigil.witness import Rejected, Witness
from tests.test_handover_size import new_store, rich_home, rows

TOKEN = "operator-token-0123456789"
TINY = 700      # less than one sigil's evidence: every sigil spans pages


def merged_of(snapshots) -> paging.Merged:
    m = paging.Merged()
    for s in snapshots:
        m.add(s)
    return m


class Handover(unittest.TestCase):
    """A rich home frozen and fenced for a successor of one member and one standby member."""

    def setUp(self):
        self.p = p = rich_home()
        cur = p.net.registry.latest(p.X)
        self.member, self.standby = KeyPair.generate(), KeyPair.generate()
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
        self.merged = merged_of(self.snaps)
        self.pages = self.merged.pages(TINY)

    def witness(self, **kw) -> Witness:
        return Witness(self.member, self.p.net.registry, self.p.net.clock, **kw)

    def member_of(self, **kw) -> Standby:
        return Standby(self.standby, self.p.net.registry, self.p.net.clock, **kw)

    def reference(self) -> list:
        st = new_store(self)
        self.witness(store=st).adopt(self.p.X, 1, self.snaps)
        return rows(st)

    def serve(self, obj, cls=WitnessServer, client=RemoteWitness):
        server = cls(obj, admin_token=TOKEN).start()
        self.addCleanup(server.stop)
        return server, client(server.url, admin_token=TOKEN)

    def manifest(self, cut, **over) -> dict:
        body = {"constellation": self.p.X, "version": 1, "charter": charter_hash(self.nxt),
                "pages": [paging.page_digest(x) for x in cut], "bytes": sum(map(len, cut))}
        return dict(body, **over)


class SameState(Handover):
    def test_the_pages_are_canonical_and_their_union_is_the_merged_snapshot(self):
        self.assertGreater(len(self.pages), 2 * len(self.merged.logs))     # sigils are split across pages
        for page in self.pages:
            self.assertEqual(canonical(json.loads(page)), page)
            self.assertLessEqual(len(page), max(TINY, max(map(len, (e for x in self.merged.logs.values() for e in x)))
                                                + 200))
        self.assertEqual(merge_snapshots([json.loads(x) for x in self.pages]), merge_snapshots(self.snaps))
        self.assertEqual(self.merged.snapshot(), merge_snapshots(self.snaps))
        self.assertEqual(paging.page_digest(self.pages[0]), digest("handover-page", json.loads(self.pages[0])))

    def test_adopt_in_pages_stores_the_same_bytes_as_one_request(self):
        want = self.reference()
        for target in (1, TINY, 4000, 1 << 20):
            with self.subTest(target=target):
                st = new_store(self)
                self.witness(store=st).adopt(self.p.X, 1, paging.Pages(self.merged.pages(target)))
                self.assertEqual(rows(st), want)

    def test_standby_in_pages_stores_the_same_bytes(self):
        stored = []
        for snapshots in (self.snaps, paging.Pages(self.pages), paging.Pages(self.merged.pages(1))):
            st = new_store(self, StandbyStore)
            self.member_of(store=st).enter(self.p.X, 1, snapshots)
            stored.append([r for r in rows(st)])
        self.assertEqual(stored[1], stored[0])
        self.assertEqual(stored[2], stored[0])

    def test_over_the_wire(self):
        want = self.reference()
        st = new_store(self)
        _server, w = self.serve(self.witness(store=st))
        w.handover(self.p.X, 1, charter_hash(self.nxt), self.pages)
        self.assertEqual((w.cid, w.version), (self.p.X, 1))
        self.assertEqual(rows(st), want)
        w.handover(self.p.X, 1, charter_hash(self.nxt), self.pages)         # a retry answers the same
        one, pages = new_store(self, StandbyStore), new_store(self, StandbyStore)
        self.member_of(store=one).enter(self.p.X, 1, self.snaps)
        _server, m = self.serve(self.member_of(store=pages), StandbyServer, RemoteStandby)
        m.handover(self.p.X, 1, charter_hash(self.nxt), self.pages)
        self.assertEqual(rows(pages), rows(one))

    def test_the_client_waits_for_a_commit_slower_than_its_socket_timeout(self):
        st = new_store(self)
        w = self.witness(store=st)
        real = w.adopt

        def slow(*args, **kw):
            time.sleep(1.5)
            return real(*args, **kw)

        w.adopt = slow
        server = WitnessServer(w, admin_token=TOKEN).start()
        self.addCleanup(server.stop)
        client = RemoteWitness(server.url, 0.5, admin_token=TOKEN)
        client.handover(self.p.X, 1, charter_hash(self.nxt), self.pages)
        self.assertEqual(w.version, 1)

    def test_pages_out_of_sigil_order_are_not_committed(self):
        st = new_store(self)
        w = self.witness(store=st)
        before = rows(st)
        pages = self.merged.pages(TINY)
        pages = pages[len(pages) // 2:] + pages[:len(pages) // 2]
        with self.assertRaisesRegex(ValueError, "out of sigil order"):
            w.adopt(self.p.X, 1, paging.Pages(pages))
        self.assertEqual(rows(st), before)
        self.assertIsNone(w.cid)


class AllOrNothing(Handover):
    def setUp(self):
        super().setUp()
        self.st = new_store(self)
        self.w = self.witness(store=self.st)
        self.server, self.client = self.serve(self.w)
        self.empty = rows(self.st)

    def call(self, method, **body):
        return self.client._call(method, body)

    def begin(self, pages=None, **over):
        return self.call("handover_begin", **self.manifest(pages or self.pages, **over))["handover"]

    def page(self, name, index, data):
        return self.call("handover_page", handover=name, index=index, page=json.loads(data))

    def nothing(self):
        self.assertEqual(rows(self.st), self.empty)
        self.assertIsNone(self.w.cid)

    def all_pages(self, name, pages=None, but=()):
        for i, data in enumerate(pages or self.pages):
            if i not in but:
                self.page(name, i, data)

    def test_a_missing_page(self):
        name = self.begin()
        for missing in (0, len(self.pages) // 2, len(self.pages) - 1):
            self.server.staging.clear()
            name = self.begin()
            self.all_pages(name, but=(missing,))
            with self.assertRaisesRegex(Rejected, "incomplete"):
                self.call("handover_commit", handover=name)
            self.nothing()
        self.page(name, len(self.pages) - 1, self.pages[-1])
        self.call("handover_commit", handover=name)
        self.assertEqual(rows(self.st), self.reference())

    def test_any_order_and_repeats(self):
        name = self.begin()
        for i in reversed(range(len(self.pages))):
            self.page(name, i, self.pages[i])
            self.page(name, i, self.pages[i])
        self.call("handover_commit", handover=name)
        self.assertEqual(rows(self.st), self.reference())

    def test_a_page_at_another_index_an_altered_page_and_a_truncated_page(self):
        name = self.begin()
        with self.assertRaisesRegex(Rejected, "not the page"):
            self.page(name, 1, self.pages[0])
        altered = json.loads(self.pages[0])
        next(iter(altered.values())).pop()
        with self.assertRaisesRegex(Rejected, "not the page"):
            self.page(name, 0, canonical(altered))
        with self.assertRaises(Rejected):
            self.page(name, 0, b"{}")
        self.all_pages(name, but=(0,))
        with self.assertRaisesRegex(Rejected, "incomplete"):
            self.call("handover_commit", handover=name)
        self.nothing()

    def test_pages_of_two_handovers_do_not_mix(self):
        # The same sigils from fewer predecessors: another hand-over.
        other = merged_of(self.snaps[:1]).pages(TINY)
        first = self.begin()
        self.page(first, 0, self.pages[0])
        second = self.begin(other)
        self.assertNotEqual(first, second)
        with self.assertRaisesRegex(Rejected, "no such hand-over"):
            self.page(first, 1, self.pages[1])
        with self.assertRaisesRegex(Rejected, "no such hand-over"):
            self.call("handover_commit", handover=first)
        different = next(i for i, d in enumerate(other) if i >= len(self.pages) or d != self.pages[i])
        with self.assertRaisesRegex(Rejected, "not the page"):
            self.page(second, different, self.pages[min(different, len(self.pages) - 1)])
        self.nothing()

    def test_a_handover_says_its_size_and_is_held_to_it(self):
        short = self.begin(bytes=sum(map(len, self.pages)) - 1)
        with self.assertRaisesRegex(Rejected, "larger than"):
            self.all_pages(short)
        long = self.begin(bytes=sum(map(len, self.pages)) + 1)
        self.all_pages(long)
        with self.assertRaisesRegex(Rejected, "not the size"):
            self.call("handover_commit", handover=long)
        self.nothing()

    def test_the_limits(self):
        with mock.patch("sigil.paging.MAX_HANDOVER_BYTES", 100):
            with self.assertRaisesRegex(Rejected, "bytes must be"):
                self.begin()
        with mock.patch("sigil.paging.MAX_PAGES", 2):
            with self.assertRaisesRegex(Rejected, "pages must be"):
                self.begin()
        name = self.begin()
        with mock.patch("sigil.paging.MAX_PAGE_BYTES", 100):
            with self.assertRaisesRegex(Rejected, "page too large"):
                self.page(name, 0, self.pages[0])
        with mock.patch.dict("sigil.paging.BODY_LIMITS", {"handover_page": 100}):
            with self.assertRaisesRegex(Rejected, "body too large"):
                self.page(name, 0, self.pages[0])
        self.nothing()

    def test_the_charter_and_the_membership_are_checked_before_anything_is_staged(self):
        with self.assertRaisesRegex(Rejected, "another charter"):
            self.begin(charter="ab" * 32)
        with self.assertRaisesRegex(Rejected, "not a member"):
            self.begin(version=0)
        self.assertIsNone(self.server.staging.slot.get())

    def test_strict_forms(self):
        name = self.begin()
        page = json.loads(self.pages[0])
        for index in (True, 0.0, "0", -1, len(self.pages), None):
            with self.subTest(index=index), self.assertRaisesRegex(Rejected, "index"):
                self.call("handover_page", handover=name, index=index, page=page)
        for over in ({"version": True}, {"version": "1"}, {"bytes": 1.5}, {"bytes": 0}, {"bytes": True},
                     {"pages": []}, {"pages": ["AB" * 32]}, {"constellation": "x"}):
            with self.subTest(over=over), self.assertRaises(Rejected):
                self.call("handover_begin", **self.manifest(self.pages, **over))
        with self.assertRaisesRegex(Rejected, "page must be"):
            self.call("handover_page", handover=name, index=0, page=[page])
        self.nothing()

    def test_the_operator_token_is_needed(self):
        stranger = RemoteWitness(self.server.url)
        for method in paging.METHODS:
            with self.subTest(method=method), self.assertRaisesRegex(Rejected, "admin token"):
                stranger._call(method, self.manifest(self.pages))
        self.assertIsNone(self.server.staging.slot.get())

    def test_a_restart_forgets_the_staging_and_the_sender_starts_again(self):
        name = self.begin()
        self.all_pages(name, but=(0,))
        self.server.stop()
        self.server, self.client = self.serve(self.witness(store=self.st))
        with self.assertRaisesRegex(Rejected, "no such hand-over"):
            self.call("handover_commit", handover=name)
        self.assertEqual(self.call("handover_begin", **self.manifest(self.pages))["staged"], [])
        self.client.handover(self.p.X, 1, charter_hash(self.nxt), self.pages)
        self.assertEqual(rows(self.st), self.reference())

    def test_a_broken_transfer_resumes(self):
        name = self.begin()
        self.all_pages(name, but=(2,))
        self.assertEqual(self.call("handover_begin", **self.manifest(self.pages))["staged"],
                         [i for i in range(len(self.pages)) if i != 2])
        self.client.handover(self.p.X, 1, charter_hash(self.nxt), self.pages)
        self.assertEqual(rows(self.st), self.reference())

    def test_an_abandoned_handover_is_dropped(self):
        now = [1000.0]
        self.server.staging = paging.Staging(idle=50)
        self.server.staging.slot.clock = lambda: now[0]
        name = self.begin()
        now[0] += 49
        self.page(name, 0, self.pages[0])
        now[0] += 51
        with self.assertRaisesRegex(Rejected, "no such hand-over"):
            self.page(name, 1, self.pages[1])
        self.assertIsNone(self.server.staging.slot.value)
        # ... and one kept busy ends all the same, once its size and time are spent.
        name = self.begin()
        now[0] += 49
        self.page(name, 0, self.pages[0])
        now[0] += 49
        with self.assertRaisesRegex(Rejected, "no such hand-over"):
            self.page(name, 1, self.pages[1])

    def test_the_memory_of_an_abandoned_handover_is_freed_without_another_call(self):
        self.server.staging = paging.Staging(idle=0.2)
        self.begin()
        for _ in range(100):
            if self.server.staging.slot.value is None:
                return
            time.sleep(0.05)
        self.fail("still held")


class SnapshotPages(Handover):
    """The source's side: FREEZE and SUCCEED answer a snapshot larger than a page in pages."""

    def setUp(self):
        super().setUp()
        self.old = self.p.members()[0]
        self.server, self.client = self.serve(self.old)
        self.body = {"charter": self.nxt, "page_bytes": TINY}

    def test_the_pages_are_the_snapshot(self):
        whole = self.client.freeze(self.nxt)[1]
        merged = paging.Merged()
        self.client.sink = (merged, lambda sig: True)
        with mock.patch("sigil.paging.PAGE_BYTES", TINY):
            sig, snap = self.client.freeze(self.nxt)
        self.assertEqual(snap, {})
        self.assertEqual(merged.snapshot(), merge_snapshots([whole]))
        out = self.client._call("freeze", self.body)
        self.assertEqual(sorted(out), ["capture", "pages", "sig"])
        self.assertGreater(out["pages"], 2)

    def test_a_small_snapshot_comes_whole(self):
        self.assertIn("snapshot", self.client._call("freeze", {"charter": self.nxt, "page_bytes": 1 << 20}))

    def test_a_signature_not_counted_brings_no_evidence(self):
        merged = paging.Merged()
        self.client.sink = (merged, lambda sig: False)
        with mock.patch("sigil.paging.PAGE_BYTES", TINY):
            self.client.freeze(self.nxt)
        self.assertEqual(merged.logs, {})

    def page(self, capture, index):
        return self.client._call("snapshot_page", {"capture": capture, "index": index})

    def test_nothing_is_served_from_before_a_change(self):
        # The frozen state is what the pages are of: a change after the cut ends them (today a frozen
        # member stores nothing more, so this is made by hand).
        out = self.client._call("freeze", self.body)
        self.page(out["capture"], 0)
        sigil = next(iter(self.old.records))
        self.old._persist(self.old._rec(sigil, self.old.records[sigil]))
        with self.assertRaisesRegex(Rejected, "not held"):
            self.page(out["capture"], 1)
        again = self.client._call("freeze", self.body)
        self.page(again["capture"], 1)

    def test_a_charter_learned_meanwhile_is_no_change(self):
        out = self.client._call("freeze", self.body)
        self.old._persist(("charter", self.p.X, self.p.net.registry.chain(self.p.X)))
        self.page(out["capture"], 0)

    def test_the_client_asks_again_after_a_change(self):
        merged = paging.Merged()
        self.client.sink = (merged, lambda sig: True)
        real, changed = self.client._call, []

        def call(method, body, **kw):
            if method == "snapshot_page" and body["index"] == 1 and not changed:
                changed.append(1)
                self.server.paged.clear()
            return real(method, body, **kw)

        self.client._call = call
        with mock.patch("sigil.paging.PAGE_BYTES", TINY):
            self.client.freeze(self.nxt)
        self.assertEqual(changed, [1])
        self.assertEqual(merged.snapshot(), merge_snapshots([self.snaps[0]]))

    def test_strict_forms_and_no_freeze_on_a_malformed_page_size(self):
        cur = self.p.net.registry.chain(self.p.X)
        self.assertTrue(cur)
        for bad in (0, -1, True, 1.5, "7"):
            with self.subTest(page_bytes=bad), self.assertRaisesRegex(Rejected, "page_bytes"):
                self.client._call("freeze", {"charter": {}, "page_bytes": bad})
        out = self.client._call("freeze", self.body)
        for index in (True, "0", -1, out["pages"], 0.0):
            with self.subTest(index=index), self.assertRaisesRegex(Rejected, "index"):
                self.page(out["capture"], index)
        with self.assertRaisesRegex(Rejected, "not held"):
            self.page("ab" * 32, 0)


class OldBuilds(unittest.TestCase):
    class Member:
        def __init__(self, features, bytes_=10 ** 9):
            self.features, self.bytes_, self.pk = features, bytes_, KeyPair.generate().pk

        def handover_size(self, _ck):
            return {"sigils": 1, "bytes": self.bytes_, "vote_bytes": 0, "retired": False}

    def test_the_limit_is_the_pages_only_if_every_adopter_takes_them(self):
        new, old = self.Member([paging.FEATURE], 600), self.Member([], 600)
        members = [self.Member([paging.FEATURE], 600) for _ in range(4)]
        preflight(members, 4, [], 0, [], 500, adopters=[new] * 4, paged_limit=1000)
        with self.assertRaisesRegex(RuntimeError, "in one request"):
            preflight(members, 4, [], 0, [], 500, adopters=[new, old], paged_limit=1000)
        with self.assertRaisesRegex(RuntimeError, "in pages"):
            preflight(members, 4, [], 0, [], 500, adopters=[new] * 4, paged_limit=600)

    def test_a_snapshot_too_large_for_one_reply_needs_a_quorum_that_pages(self):
        paged, old = self.Member([paging.FEATURE], 600), self.Member([], 600)
        preflight([paged] * 3 + [old], 4, [], 0, [], 500, adopters=[paged], paged_limit=10 ** 6)
        with self.assertRaisesRegex(RuntimeError, "one snapshot"):
            preflight([paged] * 2 + [old] * 2, 4, [], 0, [], 500, adopters=[paged], paged_limit=10 ** 6)

    def test_check_home(self):
        members = [self.Member([paging.FEATURE], 600) for _ in range(4)]
        self.assertEqual(report(members, 4, [], 0, [], 500, 10 ** 6)["limit_bytes"], 10 ** 6)
        members[0].features = []
        self.assertEqual(report(members, 4, [], 0, [], 500, 10 ** 6)["limit_bytes"], 500)
        p = rich_home()
        for w in p.members()[:2]:
            w.features = [f for f in w.features if f != paging.FEATURE]
        row = home_report(p.net, p.X)["protections"]["paged-handover"]
        self.assertEqual((row["lacking_members"], row["exposed"]), (2, True))


class EveryPageIsTaken(Handover):
    def test_every_page_of_a_signers_snapshot_is_taken(self):
        for obj, cls, client in ((self.p.members()[0], WitnessServer, RemoteWitness),
                                 (self.p.net.committees[self.p.X][0], StandbyServer, RemoteStandby)):
            with self.subTest(cls.__name__):
                _server, c = self.serve(obj, cls, client)
                call = (lambda: c.freeze(self.nxt)) if client is RemoteWitness else (lambda: c.succeed(self.nxt, {}))
                sig, whole = call()
                got = paging.Merged()
                c.sink = (got, lambda _sig: True)
                with mock.patch("sigil.paging.PAGE_BYTES", TINY):
                    self.assertEqual(call(), (sig, {}))
                self.assertEqual(got.snapshot(), merge_snapshots([whole]))


class AfterAHalfSignedTakeover(unittest.TestCase):
    """``succeed`` reached too few standby members: those that signed are fenced for a body without
    compaction. ``rotate``, which compacts by default, must complete that body, or freeze nobody."""

    def setUp(self):
        self.sim = sim = Network()
        self.keys = [KeyPair.generate() for _ in range(4)]
        self.X = sim.create_constellation("orion", successor={"keys": self.keys, "dead_man": 100})
        self.old = sim.all_witnesses(self.X)
        self.standbys = sim.committees[self.X]
        for m in self.old + self.standbys:
            m.registry = self.registry_of()
        self.new = [Witness(KeyPair.generate(), self.registry_of(), sim.clock) for _ in range(4)]
        self.urls = [self.serve(w) for w in self.new]
        self.mirrors = [self.serve(m, StandbyServer) for m in self.standbys]
        self.net = RemoteNetwork({self.X: [self.serve(w) for w in self.old]}, committees={self.X: self.mirrors})
        alice, bob = Wallet("alice", self.net, self.X), Wallet("bob", self.net, self.X)
        usd = alice.issue("USD", 100)
        for amount in (40, 5):
            alice.pay(bob, usd, amount)

    registry_of = lambda self: Driver.registry_of(self, self.X)      # noqa: E731

    def serve(self, obj, cls=WitnessServer) -> str:
        server = cls(obj, admin_token=TOKEN).start()
        self.addCleanup(server.stop)
        return server.url

    def half_take_over(self, reached: int) -> None:
        self.sim.clock.advance(101)
        real = RemoteStandby.succeed
        lost = set(self.mirrors[reached:])

        def succeed(m, *args, **kw):
            if m.url in lost:
                raise Unreachable("lost")
            return real(m, *args, **kw)

        # All four agree the version is dead; the request reaches only some.
        with mock.patch.object(RemoteStandby, "succeed", succeed), \
                self.assertRaisesRegex(RuntimeError, f"only {reached} of 3.*compact=False"):
            self.net.succeed(self.X, self.urls, TOKEN, committee_urls=self.mirrors, dead_man=100)

    def test_rotate_completes_the_body_the_standbys_signed(self):
        self.half_take_over(2)
        self.assertEqual(self.net.rotate(self.X, self.urls, TOKEN, committee_urls=self.mirrors, dead_man=100), 1)
        self.assertNotIn("checkpoint", self.net.registry.latest(self.X))
        self.assertEqual([w.version for w in self.new], [1] * 4)

    def test_rotate_to_another_body_freezes_nobody(self):
        self.half_take_over(2)
        with self.assertRaisesRegex(RuntimeError, "different successor.*compact=False"):
            self.net.rotate(self.X, self.urls[:3], TOKEN, committee_urls=self.mirrors, dead_man=100)
        self.assertFalse(any(w.frozen for w in self.old))

    def test_rotate_still_compacts_when_a_quorum_can_sign(self):
        self.half_take_over(1)
        self.assertEqual(self.net.rotate(self.X, self.urls, TOKEN, committee_urls=self.mirrors, dead_man=100), 1)
        self.assertIn("checkpoint", self.net.registry.latest(self.X))


class Driver(unittest.TestCase):
    """``RemoteNetwork.rotate`` against servers: pages only to members that all take them, and the charter
    chains the evidence cites go to the new members before anything is frozen."""

    def setUp(self):
        self.sim = sim = Network()
        self.X = sim.create_constellation("orion")
        self.old = sim.all_witnesses(self.X)
        for w in self.old:          # separate processes have separate registries
            w.registry = self.registry_of(self.X)
        self.new = [Witness(KeyPair.generate(), self.registry_of(self.X), sim.clock) for _ in range(4)]
        self.servers = {}
        self.urls = [self.serve(w) for w in self.new]
        self.net = RemoteNetwork({self.X: [self.serve(w) for w in self.old]})
        self.alice, self.bob = Wallet("alice", self.net, self.X), Wallet("bob", self.net, self.X)
        self.usd = self.alice.issue("USD", 100)
        for amount in (40, 5, 3):
            self.alice.pay(self.bob, self.usd, amount)

    def registry_of(self, *cids) -> Registry:
        reg = Registry()
        for cid in cids:
            reg.add_chain(cid, self.sim.registry.chain(cid))
        return reg

    def serve(self, w) -> str:
        server = WitnessServer(w, admin_token=TOKEN).start()
        self.addCleanup(server.stop)
        self.servers[w.pk] = server
        return server.url

    def rotate(self) -> list:
        sent = []
        real = RemoteWitness.handover

        def spy(w, cid, version, charter, pages, checkpoint=None):
            sent.append(w.url)
            return real(w, cid, version, charter, pages, checkpoint)

        with mock.patch("sigil.paging.PAGE_BYTES", TINY), mock.patch.object(RemoteWitness, "handover", spy):
            self.assertEqual(self.net.rotate(self.X, self.urls, TOKEN, compact=False), 1)
        return sent

    def test_in_pages_when_every_new_member_takes_them(self):
        self.assertEqual(sorted(self.rotate()), sorted(self.urls))
        self.assertEqual([w.version for w in self.new], [1] * 4)
        self.alice.pay(self.bob, self.usd, 2)
        self.assertEqual(self.bob.balance(self.usd), 50)

    def test_in_one_request_if_any_new_member_does_not(self):
        server = self.servers[self.new[2].pk]
        info = server.info
        server.info = lambda *a: dict(info(*a), features=[f for f in info(*a)["features"] if f != paging.FEATURE])
        self.assertEqual(self.rotate(), [])
        self.assertEqual([w.version for w in self.new], [1] * 4)

    def cite(self, cid: str) -> None:
        """Every old member holds a release entry that cites ``cid``'s charter."""
        for w in self.old:
            rec = next(iter(w.records.values()))
            rec.log.append({"kind": "release", "gen": 0, "tid": "ab" * 32,
                            "proof": {"parcel": {"home": cid}}})

    def test_a_cited_chain_the_driver_does_not_know_goes_to_the_new_members(self):
        there = self.sim.create_constellation("elsewhere")
        for w in self.old:
            w.registry.add_chain(there, self.sim.registry.chain(there))
        self.cite(there)
        self.assertNotIn(there, self.net.registry)
        self.rotate()
        for w in self.new:
            self.assertEqual(w.registry.chain(there), self.sim.registry.chain(there))

    def test_nothing_is_frozen_if_a_cited_chain_cannot_be_had(self):
        self.cite("cd" * 32)
        with self.assertRaisesRegex(RuntimeError, "nothing was frozen"):
            self.rotate()
        self.assertFalse(any(w.frozen for w in self.old))

    def test_nothing_is_frozen_if_a_new_member_cannot_be_given_a_cited_chain(self):
        there = self.sim.create_constellation("elsewhere")
        for w in self.old:
            w.registry.add_chain(there, self.sim.registry.chain(there))
        self.cite(there)
        real = RemoteWitness.gossip

        def gossip(w, msg):
            if w.url == self.urls[1] and there in msg.get("charters", {}):
                raise Unreachable("lost")
            return real(w, msg)

        with mock.patch.object(RemoteWitness, "gossip", gossip):
            with self.assertRaisesRegex(RuntimeError, "nothing was frozen"):
                self.rotate()
        self.assertFalse(any(w.frozen for w in self.old))


if __name__ == "__main__":
    unittest.main()
