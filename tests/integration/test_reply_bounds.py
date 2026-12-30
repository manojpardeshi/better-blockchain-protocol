"""The largest STATUS reply, measured on real Python and Rust daemons (SPEC §5.3 "Reply size").

A SPEND takes an authorisation of at most ``MAX_AUTH_BYTES``, and a STATUS returns at most four, so what
honest members bound fits the 256 KiB a client reads even at the largest. A handover has no size limit (it
must not lose a binding), so a faulty predecessor can give a new member an authorisation whose *signed* parts
are of any size, which the holder signed: it was returned in STATUS as it stood, and the member counted as
silent. It is now reported without evidence.
"""

import json
import unittest
import urllib.request
from unittest import mock

from sigil import locks, model
from sigil.encoding import canonical
from sigil.protections import home_report
from sigil.server import MAX_REPLY, RemoteNetwork, RemoteWitness
from sigil.wallet import Wallet
from sigil.witness import CONTESTED, FEATURES, MAX_AUTH_BYTES, MAX_STATUS_AUTHS, Rejected
from tests.integration.compat_harness import requires_rust
from tests.integration.harness import IntegrationCase

SMALL = 4 << 10


def status_bytes(url: str, sigil: str) -> bytes:
    req = urllib.request.Request(url.rstrip("/") + "/v0/status", json.dumps({"sigil": sigil, "gen": 0}).encode(),
                                 {"Content-Type": "application/json"})
    with urllib.request.urlopen(req, timeout=10) as r:
        return r.read()


class StatusReplySize(IntegrationCase):
    def _scenario(self, kinds: list, name: str):
        c = self.c
        R, old = c.constellation(name, ["python"] * 4, evidence=True)
        urls = c.urls(old)
        net = RemoteNetwork({R: urls}, timeout=10)
        alice, bob = Wallet("alice", net, R), Wallet("bob", net, R)
        usd = alice.issue("USD", 100)
        h = next(iter(alice.holdings.values()))
        sigil, ref = h["sigil"], h["ref"]
        out = alice.dossier.output(ref)
        addr = bob.address()
        header, body, _ = alice.prepare([ref], [{"asset": usd, "amount": 100, "lock": addr["lock"], "home": R,
                                                  "salt": addr["salt"]}])
        expires = int(alice.clock()) + 3600
        (kp,) = [k for pk, k in alice.keys.items() if pk == out["lock"]["pk"]]

        def request(extra_header: dict) -> dict:
            hd = dict(header, **extra_header)
            u = locks.empty_unlock(expires)
            u["sigs"][kp.pk] = locks.sign_unlock(kp, sigil, model.transition_id(hd), expires)
            return {"sigil": sigil, "header": hd, "home": R, "unlock": u, "lock": out["lock"], "salt": out["salt"]}

        def largest(n: int, over_by: int = 0) -> dict:
            """An authorisation of exactly MAX_AUTH_BYTES (plus ``over_by``), of small numbers (the longest once a reply puts a
            blank after each comma)."""
            size = lambda r: len(canonical({k: v for k, v in r.items() if k != "sigil"}))  # noqa: E731
            r = request({"n": n, "pad": [], "tail": ""})
            count = (MAX_AUTH_BYTES - size(r)) // 2 - 2
            r = request({"n": n, "pad": [1] * count, "tail": ""})
            r = request({"n": n, "pad": [1] * count, "tail": "t" * (MAX_AUTH_BYTES - size(r) + over_by)})
            self.assertEqual(size(r), MAX_AUTH_BYTES + over_by)
            return r

        full = [largest(i) for i in range(MAX_STATUS_AUTHS)]
        over = request({"tail": "t" * (MAX_REPLY + 1)})

        # At the entrance: one byte more than the limit is refused.
        with self.assertRaisesRegex(Rejected, "authorisation too large"):
            RemoteWitness(urls[0]).spend(largest(9, 1))
        RemoteWitness(urls[0]).spend(full[0])

        new_idx = c.add_members(R, kinds, c.admin())
        c.start_all(new_idx)
        for i in new_idx:
            c.witnesses[i]["pending"] = False
        new = c.urls(new_idx)
        freeze = RemoteWitness.freeze
        hand = []

        def padding(w, *args, **kw):
            sig, snap = freeze(w, *args, **kw)
            if w.url.rstrip("/") == urls[0].rstrip("/"):
                snap[sigil] = [{"kind": "bind", "gen": 0, "auth": {k: v for k, v in r.items() if k != "sigil"}}
                               for r in hand]
            return sig, snap

        hand[:] = full      # four transitions of one coin, each the largest a SPEND takes: a contested record
        with mock.patch.object(RemoteWitness, "freeze", padding):
            self.assertEqual(net.rotate(R, new, c.token), 1)
        sizes = []
        for u in new:
            raw = status_bytes(u, sigil)
            st = json.loads(raw)["ok"]
            self.assertEqual((st["tid"], len(st["auths"])), (CONTESTED, MAX_STATUS_AUTHS))
            sizes.append(len(raw))
        print(f"\nlargest STATUS reply, {name}: {sizes} of {MAX_REPLY} bytes")
        self.assertLess(max(sizes), MAX_REPLY)
        self.assertGreater(min(sizes), MAX_STATUS_AUTHS * MAX_AUTH_BYTES)

        # And one whose signed parts alone are over the reply cap, handed over at the next rotation.
        net.urls[R] = new
        newer_idx = c.add_members(R, kinds, c.admin())
        c.start_all(newer_idx)
        for i in newer_idx:
            c.witnesses[i]["pending"] = False
        newer = c.urls(newer_idx)
        urls = new
        hand[:] = [over]
        with mock.patch.object(RemoteWitness, "freeze", padding):
            self.assertEqual(net.rotate(R, newer, c.token), 2)
        replies = [status_bytes(u, sigil) for u in newer]
        print(f"handed over {len(canonical(over))} signed bytes, STATUS replies: {[len(r) for r in replies]}")
        for u, raw in zip(newer, replies):
            self.assertLess(len(raw), MAX_REPLY, "a member whose reply is over the cap counts as silent")
            st = RemoteWitness(u).status(sigil, 0)     # readable: the record is reported
            self.assertEqual(st["tid"], CONTESTED)
            self.assertNotIn(model.transition_id(over["header"]), [a["tid"] for a in st["auths"]])

    @requires_rust
    def test_python_and_rust_daemons_announce_the_same_protections(self):
        c = self.c
        kinds = ["python", "rust", "python", "rust"]
        R, idx = c.constellation("replies-info", kinds, committee=kinds, dead_man=600)
        standbys = [i for i, w in enumerate(c.witnesses) if w.get("role") == "standby" and w["cid"] == R]
        c.start_all(standbys)
        net = RemoteNetwork({R: c.urls(idx)}, committees={R: c.urls(standbys)}, timeout=10)
        for m in net.all_witnesses(R) + net.committee(R):
            self.assertEqual(m.features, FEATURES)
        report = home_report(net, R)
        self.assertEqual([m["missing"] for m in report["members"]], [[]] * 8)
        self.assertFalse(report["exposed"])

    def test_python_daemons(self):
        self._scenario(["python"] * 4, "replies-python")

    @requires_rust
    def test_rust_daemons(self):
        self._scenario(["rust"] * 4, "replies-rust")


if __name__ == "__main__":
    unittest.main()
