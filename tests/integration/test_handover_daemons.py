"""The size of a hand-over against real daemons (docs/design/HANDOVER_SIZE.md).

Sent merged, a hand-over leaves Python and Rust adopters with exactly what the separate snapshots leave them
with; a hand-over too large for one ADOPT is refused while the home is still whole; and ``check-home`` with
the operator token says how large the next one is.
"""

import json
from unittest import mock

from sigil import wallet_store
from sigil.charter import charter_body, charter_hash
from sigil.server import RemoteStandby, RemoteWitness
from sigil.succession import merge_snapshots
from sigil.wallet import Wallet
from tests.integration.harness import MIXED, IntegrationCase, wait_until

OTHER = ["python", "rust", "python", "rust"]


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
        with mock.patch("sigil.server.MAX_ADMIN_BODY", 2000):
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
        with mock.patch("sigil.server.MAX_ADMIN_BODY", report["estimated_bytes"]):
            self.assertIn("next hand-over", net.handover_report(S, c.token)["warning"])
