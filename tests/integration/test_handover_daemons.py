"""The size of a hand-over against real daemons (docs/design/HANDOVER_SIZE.md).

Sent merged, a hand-over leaves Python and Rust adopters with exactly what the separate snapshots leave them
with; a hand-over too large for one ADOPT is refused while the home is still whole; and ``check-home`` with
the operator token says how large the next one is.
"""

import json
import os
import re
import sqlite3
import subprocess
import unittest
from unittest import mock

from sigil import model, paging, wallet_store
from sigil.charter import charter_body, charter_hash
from sigil.server import Rejected, RemoteStandby, RemoteWitness
from sigil.succession import merge_snapshots
from sigil.wallet import Wallet, find_death_proof
from tests.integration.harness import MIXED, RUST_BIN, IntegrationCase, manual_spend, wait_until

OTHER = ["python", "rust", "python", "rust"]


def stored(w: dict) -> dict:
    """``{"kind key": canonical value}`` of a stopped daemon's store. Both keep the last value
    written for a ``(kind, key)``: Python as the newest row of its log, Rust as its table."""
    if w["kind"] == "rust":
        return json.loads(subprocess.run([RUST_BIN, "dump-store", "--store", w["store"]],
                                         check=True, capture_output=True).stdout)
    db = sqlite3.connect(w["store"])
    try:
        return {f"{kind} {key}": value
                for kind, key, value in db.execute("SELECT kind, key, value FROM log ORDER BY seq")}
    finally:
        db.close()


class HandoverDaemons(IntegrationCase):
    def home(self):
        c = self.c
        S, idx = c.constellation("big", MIXED, committee=OTHER, dead_man=600, start=False)
        ks = c.indices(S, role="standby")
        c.start_all(idx + ks)
        self.ks = c.urls(ks)
        net = self.net({S: c.urls(idx)}, committees={S: self.ks})
        alice = Wallet("alice", net, S, pledge_ttl=4, max_skew=1)
        bob = Wallet("bob", net, S)
        alice.auto_settle = False       # settled sigils are compacted away and need no hand-over
        usd = alice.issue("USD", 100)
        # One payment that reaches nobody and is released (a certificate), then some that complete.
        header, body, _tid = alice.prepare(*alice.payment_outputs(usd, 10, bob.address()))
        alice.authorise(header, body)
        sigil = header["inputs"][0][0]
        wait_until(alice.pledged[sigil][2] + 2.5, "the authorisation to expire")
        self.assertEqual(alice.release_expired_pledges(), [sigil])
        for amount in (5, 3, 2):
            alice.pay(bob, usd, amount)
        return S, idx, ks, net, alice, bob, usd

    def test_merged_and_separate_leave_the_same_state_in_both_languages(self):
        c = self.c
        S, idx, ks, net, *_ = self.home()
        first = c.add_members(S, ["python"], c.admin())
        key = c.witnesses[first[0]]["key"]
        adopters = first + c.add_members(S, ["python", "rust", "rust"], c.admin(), keys=[key] * 3)
        c.start_all(adopters)
        chain = net.registry.chain(S)
        cur = chain[-1]["body"]
        nxt = charter_body(cur["name"], 1, [c.expected_pk(adopters[0])], charter_hash(cur))
        token = c.token
        olds = [RemoteWitness(u, admin_token=token) for u in c.urls(idx)]
        sizes = [w.handover_size([]) for w in olds]
        standby_sizes = [RemoteStandby(u, admin_token=token).handover_size([]) for u in self.ks]
        sigs, snapshots = {}, []
        for w in olds:
            sigs[w.pk], snap = w.freeze(nxt)
            snapshots.append(snap)
        for u in self.ks:
            m = RemoteStandby(u, admin_token=token)
            sigs[m.pk], snap = m.succeed(nxt, dict(sigs))
            snapshots.append(snap)
        chain = chain + [{"body": nxt, "sigs": sigs}]
        merged = [merge_snapshots(snapshots)]
        self.assertEqual({s["sigils"] for s in sizes + standby_sizes}, {len(merged[0])})
        results = []
        # python/separate, python/merged, rust/separate, rust/merged
        for i, sent in zip(adopters, (snapshots, merged, snapshots, merged)):
            w = RemoteWitness(c.urls([i])[0], admin_token=token)
            w.gossip({"charters": {S: chain}})
            w.adopt(S, 1, sent)
            after = charter_body(cur["name"], 2, [w.pk], charter_hash(nxt))
            results.append((w.handover_size([]), w.freeze(after)[1],
                            {s: w.status(s)["tid"] for s in sorted(merged[0])}))
        for other in results[1:]:
            self.assertEqual(other, results[0])
        self.assertTrue(any(e.get("kind") == "expired" for log in results[0][1].values() for e in log))

    def test_too_large_a_handover_is_refused_before_anything_is_frozen(self):
        c = self.c
        S, idx, ks, net, alice, bob, usd = self.home()
        new = c.add_members(S, OTHER, c.admin())
        c.start_all(new)
        for i in new:
            c.witnesses[i]["pending"] = False
        # Both limits: these daemons take pages, whose total has its own.
        with mock.patch("sigil.server.MAX_ADMIN_BODY", 2000), mock.patch("sigil.paging.MAX_HANDOVER_BYTES", 2000):
            with self.assertRaisesRegex(RuntimeError, "nothing was frozen"):
                net.rotate(S, c.urls(new), c.token, committee_urls=self.ks, dead_man=600)
        for u in c.urls(idx):
            self.assertFalse(RemoteWitness(u).retired(), u)
        for u in self.ks:
            self.assertFalse(RemoteStandby(u).retired(), u)
        alice.pay(bob, usd, 1)                               # the home is whole

        with open(self.directory_file, "w") as f:
            json.dump({"constellations": c.directory(), "committees": {S: self.ks}}, f)
        alice_dir = self.wpath("alice")
        wallet_store.save(alice, alice_dir)
        out = self.cli("alice", "check-home", S, "--admin-token", c.token_file)
        self.assertEqual(out["handover"]["answered"], 8, out)
        report = net.handover_report(S, c.token)
        self.assertEqual(report["answered"], 8)
        self.assertGreater(report["estimated_bytes"], 2000)
        self.assertIsNone(report["warning"])
        with mock.patch("sigil.paging.MAX_HANDOVER_BYTES", report["estimated_bytes"]):
            self.assertIn("next hand-over", net.handover_report(S, c.token)["warning"])

    def test_separate_merged_and_paged_leave_the_same_store_in_both_languages(self):
        """The stores themselves: rows and value bytes, across the three ways of sending and the two
        languages. Beyond ``stored`` one thing is normalised: ``since`` in a standby member's ``standby``
        row, its own clock when it entered."""
        c = self.c
        S, idx, ks, net, *_ = self.home()
        first = c.add_members(S, ["python"], c.admin())
        key = c.witnesses[first[0]]["key"]
        members = first + c.add_members(S, ["rust", "python", "rust", "python", "rust"], c.admin(), keys=[key] * 5)
        standbys = c.add_standbys(S, ["python", "rust"] * 3, c.admin())
        for i in standbys:
            c.witnesses[i]["key"] = c.witnesses[standbys[0]]["key"]
        c.start_all(members + standbys)
        chain = net.registry.chain(S)
        cur = chain[-1]["body"]
        nxt = charter_body(cur["name"], 1, [c.expected_pk(members[0])], charter_hash(cur),
                           {"committee": [c.expected_pk(standbys[0])], "dead_man": 600})
        sigs, snapshots = {}, []
        for u in c.urls(idx):
            w = RemoteWitness(u, admin_token=c.token)
            sigs[w.pk], snap = w.freeze(nxt)
            snapshots.append(snap)
        for u in self.ks:
            m = RemoteStandby(u, admin_token=c.token)
            sigs[m.pk], snap = m.succeed(nxt, dict(sigs))
            snapshots.append(snap)
        chain = chain + [{"body": nxt, "sigs": sigs}]
        merged = paging.Merged()
        for snap in snapshots:
            merged.add(snap)
        pages = merged.pages(700)
        self.assertGreater(len(pages), 2 * len(merged.logs))
        for group, cls in ((members, RemoteWitness), (standbys, RemoteStandby)):
            for n, i in enumerate(group):       # python, rust: separate; then merged; then paged
                w = cls(c.urls([i])[0], admin_token=c.token)
                w.gossip({"charters": {S: chain}})
                if n < 4:
                    send = w.adopt if cls is RemoteWitness else w.enter
                    send(S, 1, snapshots if n < 2 else [merge_snapshots(snapshots)], [])
                else:
                    w.handover(S, 1, charter_hash(nxt), pages, [])
            for i in group:
                c.kill(i)
            stores = [stored(c.witnesses[i]) for i in group]
            if cls is RemoteStandby:
                for st in stores:
                    # The one normalisation: the second at which this member entered standby.
                    st["standby "], n = re.subn(r'"since":\d+', '"since":0', st["standby "])
                    self.assertEqual(n, 1)
            evidence = "record " if cls is RemoteWitness else "mirror "
            self.assertTrue(any(k.startswith(evidence) for k in stores[0]), stores[0].keys())
            for i, other in zip(group[1:], stores[1:]):
                with self.subTest(kind=c.witnesses[i]["kind"], role=cls.__name__, mode=group.index(i) // 2):
                    self.assertEqual(other, stores[0])

    def test_the_driver_pages_a_large_handover_through_the_daemons(self):
        c = self.c
        S, idx, ks, net, alice, bob, usd = self.home()
        new = c.add_members(S, OTHER, c.admin())
        heirs = c.add_standbys(S, MIXED, c.admin())
        c.start_all(new + heirs)
        for i in new:
            c.witnesses[i]["pending"] = False
        sent = []
        real = RemoteWitness.handover

        def spy(w, cid, version, charter, pages, checkpoint=None):
            sent.append((w.url, len(pages)))
            return real(w, cid, version, charter, pages, checkpoint)

        cur = net.registry.latest(S)
        with mock.patch("sigil.paging.PAGE_BYTES", 700), mock.patch.object(RemoteWitness, "handover", spy):
            net.rotate(S, c.urls(new), c.token,
                       committee_urls=c.urls(heirs), dead_man=600)
        self.assertEqual(net.registry.latest(S)["version"], cur["version"] + 1)
        self.assertEqual({u for u, _ in sent}, set(c.urls(new) + c.urls(heirs)))
        self.assertTrue(all(n > 1 for _, n in sent))
        alice.pay(bob, usd, 4)
        self.assertEqual(bob.balance(usd), 14)

    def test_a_certificate_stored_just_before_the_freeze_reaches_the_adopters_in_pages(self):
        """SPEC §5.8: what an honest member stored before it froze, it hands over. The pages are cut from the
        frozen log, so nothing is stored or changes between them."""
        c = self.c
        S, idx = c.constellation("cert", MIXED, start=False)
        c.start_all(idx)
        net = self.net({S: c.urls(idx)})
        alice = Wallet("alice", net, S, pledge_ttl=4, max_skew=1)
        bob = Wallet("bob", net, S)
        alice.auto_settle = False
        olds = [RemoteWitness(u, admin_token=c.token) for u in c.urls(idx)]
        certs = {}
        for holder in (0, 1):                       # a Python member, then a Rust member
            usd = alice.issue("USD", 100)
            header, body, tid = alice.prepare(*alice.payment_outputs(usd, 10, bob.address()))
            alice.authorise(header, body)
            sigil = header["inputs"][0][0]
            certs[sigil] = (holder, tid, alice.pledged[sigil])
        cur = net.registry.latest(S)
        new = c.add_members(S, MIXED, c.admin())
        c.start_all(new)
        for i in new:
            c.witnesses[i]["pending"] = False
        wait_until(max(p[2] for _h, _t, p in certs.values()) + 2.5, "the authorisations to expire")
        stored_certs = {}
        for sigil, (holder, tid, pledge) in certs.items():
            h = next(h for h in alice.holdings.values() if h["sigil"] == sigil)
            req = dict(alice._release_auth(h, sigil, tid, pledge[2]), version=0)
            cert = {"kind": "expired", "version": 0, "gen": 0, "tid": tid, "expires": req["unlock"]["expires"],
                    "sigs": {w.pk: w.unheld(req)["sig"] for w in olds}, "standby": {}}
            stored_certs[sigil] = cert
        # Stored at one member each, and the next thing that happens to the home is the rotation.
        for sigil, (holder, *_rest) in certs.items():
            olds[holder].expire(sigil, stored_certs[sigil])
        fetched, sent = [], []
        real_fetch, real_send = RemoteWitness._fetch_pages, RemoteWitness.handover

        def fetch(w, name, n, merged):
            fetched.append((w.url, name, n))
            # Between the freeze and the pages nothing can be stored, and asking again cuts the same pages.
            with self.assertRaises(Rejected):
                w.expire(next(iter(stored_certs)), stored_certs[next(iter(stored_certs))])
            return real_fetch(w, name, n, merged)

        def send(w, *args, **kw):
            sent.append(w.url)
            return real_send(w, *args, **kw)

        with mock.patch("sigil.paging.PAGE_BYTES", 700), mock.patch.object(RemoteWitness, "_fetch_pages", fetch), \
                mock.patch.object(RemoteWitness, "handover", send):
            net.rotate(S, c.urls(new), c.token)
        # Only those two have anything to hand over.
        self.assertEqual({u for u, _n, _k in fetched}, set(c.urls(idx[:2])))
        self.assertEqual(set(sent), set(c.urls(new)))
        nxt = net.registry.latest(S)
        for u, name, n in fetched:
            w = RemoteWitness(u, admin_token=c.token)
            again = w._call("freeze", {"charter": nxt, "page_bytes": 700})
            self.assertEqual((again["capture"], again["pages"]), (name, n), u)
        after = charter_body(cur["name"], 2, cur["witnesses"], charter_hash(nxt))
        for u in c.urls(new):
            snap = RemoteWitness(u, admin_token=c.token).freeze(after)[1]
            for sigil, cert in stored_certs.items():
                self.assertIn(cert, snap.get(sigil, []), u)

    def test_the_new_members_get_the_charter_chains_the_evidence_cites(self):
        """A release certificate that cites another home's rotated charter: the driver, which knows
        nothing of that home, takes its chain from the old members to the new ones."""
        c = self.c
        S, idx = c.constellation("here", MIXED)
        T, _ = c.constellation("there", OTHER)
        both = self.net({S: c.urls(idx), T: c.urls(c.indices(T))})
        moved = c.add_members(T, MIXED, c.admin())
        c.start_all(moved)
        for i in moved:
            c.witnesses[i]["pending"] = False
        both.rotate(T, c.urls(moved), c.token)
        alice, bob = Wallet("alice", both, S), Wallet("bob", both, S)
        usd, eur = alice.issue("USD", 10), Wallet.issue(alice, "EUR", 10, T)
        pairs = [alice.payment_outputs(a, 10, bob.address()) for a in (usd, eur)]
        header, body, _unlocks, reqs = manual_spend(alice, pairs[0][0] + pairs[1][0],
                                                    pairs[0][1] + pairs[1][1])
        here = both.witnesses(S)
        for w in here:
            w.spend(next(r for r in reqs if r["home"] == S))
        other = manual_spend(alice, pairs[1][0], pairs[1][1], memo="elsewhere")[3]
        for w in both.witnesses(T):
            w.spend(other[0])
        parcels = {model.sigil_of(p): p for p in (alice.dossier.output(a[0][0]) for a in pairs)}
        proof = find_death_proof(both, header, model.transition_id(header), parcels)
        self.assertIsNotNone(proof)
        sigil = next(r for r in reqs if r["home"] == S)["sigil"]
        for w in here:
            w.gossip({"charters": {T: both.registry.chain(T)}})
            w.release(sigil, proof)

        new = c.add_members(S, MIXED[::-1], c.admin())
        c.start_all(new)
        for i in new:
            c.witnesses[i]["pending"] = False
        operator = self.net({S: c.urls(idx)})
        self.assertLess(len(operator.registry.chain(T)) if T in operator.registry else 0, 2)
        operator.rotate(S, c.urls(new), c.token)
        for u in c.urls(new):
            self.assertEqual(len(RemoteWitness(u).chain(T)), 2, u)


@unittest.skipUnless(os.environ.get("SIGIL_OLD_WITNESS_BIN"),
                     "set SIGIL_OLD_WITNESS_BIN to a Rust witness built before paged hand-overs (commit 5972adc)")
class AHomeFromBeforePagedHandover(IntegrationCase):
    """Mixed builds: pages only between daemons that both know them, one request with any other."""

    home = HandoverDaemons.home

    def make_old(self, idx) -> None:
        for i in idx:
            self.c.witnesses[i]["kind"] = "rust_old"

    def rotate(self, old_members: bool) -> list:
        c = self.c
        S, idx = c.constellation("big", MIXED, committee=OTHER, dead_man=600, start=False)
        ks = c.indices(S, role="standby")
        if old_members:
            self.make_old([i for i in idx if c.witnesses[i]["kind"] == "rust"])
        c.start_all(idx + ks)
        net = self.net({S: c.urls(idx)}, committees={S: c.urls(ks)})
        alice, bob = Wallet("alice", net, S), Wallet("bob", net, S)
        alice.auto_settle = False
        usd = alice.issue("USD", 100)
        for amount in (5, 3, 2):
            alice.pay(bob, usd, amount)
        new = c.add_members(S, OTHER, c.admin())
        if not old_members:
            self.make_old(new[1:2])
        c.start_all(new)
        for i in new:
            c.witnesses[i]["pending"] = False
        sent = []
        real = RemoteWitness.handover

        def spy(w, cid, version, charter, pages, checkpoint=None):
            sent.append(w.url)
            return real(w, cid, version, charter, pages, checkpoint)

        with mock.patch("sigil.paging.PAGE_BYTES", 700), mock.patch.object(RemoteWitness, "handover", spy):
            net.rotate(S, c.urls(new), c.token)
        alice.pay(bob, usd, 4)
        self.assertEqual(bob.balance(usd), 14)
        for u in c.urls(new):
            self.assertEqual(RemoteWitness(u).version, 1)
        return [sent, c.urls(new)]

    def test_old_members_hand_over_whole_and_new_ones_take_pages(self):
        sent, new = self.rotate(old_members=True)
        self.assertEqual(set(sent), set(new))

    def test_one_old_adopter_means_one_request_for_all(self):
        sent, _new = self.rotate(old_members=False)
        self.assertEqual(sent, [])
