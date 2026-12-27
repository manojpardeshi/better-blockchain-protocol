"""What a faulty predecessor hands over is stored bounded and once, on real Python and Rust daemons
(SPEC §5.3, §5.4).

The parts of an owner authorisation that no signature covers (extra keys of ``auth`` and of ``unlock``)
can be padded to any size by whoever hands it over. Stored as received, one such entry pushed every
later member's STATUS reply past the 256 KiB a client reads, so a holder counted the honest members as
silent and signed a second transition of a coin they held bound. The same predecessor could repeat an
authorisation under as many variants as it liked, which every later version carried.
"""

import unittest
from unittest import mock

from sigil.encoding import canonical
from sigil.server import MAX_REPLY, RemoteNetwork, RemoteWitness
from sigil.wallet import Wallet
from tests.integration.compat_harness import requires_rust
from tests.integration.harness import IntegrationCase

COPIES = 100


class AdoptedEvidenceIsBounded(IntegrationCase):
    def _scenario(self, kinds: list, name: str):
        c = self.c
        R, old = c.constellation(name, ["python"] * 4, evidence=True)
        urls = c.urls(old)
        net = RemoteNetwork({R: urls}, timeout=10)
        alice, bob = Wallet("alice", net, R), Wallet("bob", net, R)
        usd = alice.issue("USD", 100)
        h = next(iter(alice.holdings.values()))
        sigil, ref = h["sigil"], h["ref"]

        def output():
            addr = bob.address()
            return {"asset": usd, "amount": 100, "lock": addr["lock"], "home": R, "salt": addr["salt"]}

        header, body, tid = alice.prepare([ref], [output()])
        unlocks = alice.authorise(header, body)
        out = alice.dossier.output(ref)
        request = {"sigil": sigil, "header": header, "home": R, "unlock": unlocks[sigil],
                   "lock": out["lock"], "salt": out["salt"]}
        for u in urls[:2]:
            RemoteWitness(u).spend(request)

        new_idx = c.add_members(R, kinds, c.admin())
        c.start_all(new_idx)
        for i in new_idx:
            c.witnesses[i]["pending"] = False
        new = c.urls(new_idx)
        freeze = RemoteWitness.freeze

        def padding(w, *args, **kw):
            sig, snap = freeze(w, *args, **kw)
            if w.url.rstrip("/") == urls[0].rstrip("/"):
                e = next(e for e in snap[sigil] if e["kind"] == "bind")
                auth = e["auth"]
                big = dict(e, auth=dict(auth, junk="j" * MAX_REPLY,
                                        unlock=dict(auth["unlock"], junk="j" * MAX_REPLY)))
                copies = [dict(e, pad=i, auth=dict(auth, unlock=dict(auth["unlock"], pad=i))) for i in range(COPIES)]
                snap[sigil] = [big] + copies + snap[sigil]
            return sig, snap

        with mock.patch.object(RemoteWitness, "freeze", padding):
            self.assertEqual(net.rotate(R, new, c.token), 1)
        net.urls[R] = new

        for u in new:
            st = RemoteWitness(u).status(sigil, 0)     # a reply over the cap is Unreachable
            self.assertEqual(st["tid"], tid)
            self.assertEqual([a["tid"] for a in st["auths"]], [tid])
        alice.pledged.clear()
        alice.pending.clear()
        other, other_body, _ = alice.prepare([ref], [output()])
        with self.assertRaisesRegex(ValueError, "already bound to another transition"):
            alice.authorise(other, other_body)

        # What each new member would hand on: one bind entry, of bounded size.
        cur = net.registry.latest(R)
        next_body = dict(cur, version=2, prev=_hash(cur))
        logs = []
        for u in new:
            _sig, snap = RemoteWitness(u, admin_token=c.token).freeze(next_body)
            binds = [e for e in snap[sigil] if e["kind"] == "bind"]
            self.assertEqual(len(binds), 1)
            self.assertLess(len(canonical(binds[0])), 2048)
            logs.append(canonical(binds[0]))
        self.assertEqual(len(set(logs)), 1, "both implementations keep the same entry, byte for byte")

    def test_python_daemons(self):
        self._scenario(["python"] * 4, "bounds-python")

    @requires_rust
    def test_rust_daemons(self):
        self._scenario(["rust"] * 4, "bounds-rust")

    @requires_rust
    def test_mixed_daemons_keep_identical_entries(self):
        self._scenario(["python", "rust", "python", "rust"], "bounds-mixed")


def _hash(body):
    from sigil.charter import charter_hash
    return charter_hash(body)


if __name__ == "__main__":
    unittest.main()
