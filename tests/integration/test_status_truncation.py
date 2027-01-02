"""STATUS evidence behind a padded handover log, on real Python and Rust daemons (SPEC §5.3).

ADOPT keeps every verified ``bind`` entry it is handed, so one faulty predecessor can repeat one old
authorisation of a coin as often as it likes, and every later member carries the copies. A member that
then binds the coin must still return the authorisation of that binding: without it a holder that lost
its pledge, at a home that requires evidence, sets the report aside and signs a second transition
(SPEC §4 rule 3b).
"""

import unittest
from unittest import mock

from sigil.server import RemoteNetwork, RemoteWitness
from sigil.wallet import Wallet
from sigil.witness import MAX_STATUS_SCAN
from tests.integration.compat_harness import requires_rust
from tests.integration.harness import IntegrationCase


class StatusEvidenceBehindAPaddedLog(IntegrationCase):
    def _scenario(self, kind: str):
        c = self.c
        R, old = c.constellation(f"pad-{kind}", [kind] * 4, evidence=True)
        urls = c.urls(old)
        net = RemoteNetwork({R: urls}, timeout=10)
        alice, bob = Wallet("alice", net, R), Wallet("bob", net, R)
        usd, eur = alice.issue("USD", 100), alice.issue("EUR", 100)
        coin = {alice.dossier.output(h["ref"])["asset"]: h for h in alice.holdings.values()}
        sigil, ref = coin[usd]["sigil"], coin[usd]["ref"]

        def request(header, unlocks):
            out = alice.dossier.output(ref)
            return {"sigil": sigil, "header": header, "home": R, "unlock": unlocks[sigil],
                    "lock": out["lock"], "salt": out["salt"]}

        def output(asset):
            addr = bob.address()
            return {"asset": asset, "amount": 100, "lock": addr["lock"], "home": R, "salt": addr["salt"]}

        # One aborted transition: two inputs, the second spent elsewhere. The coin moves to generation 1.
        header, body, _ = alice.prepare([ref, coin[eur]["ref"]], [output(usd), output(eur)])
        unlocks = alice.authorise(header, body)
        for u in urls:
            RemoteWitness(u).spend(request(header, unlocks))
        del alice.pledged[coin[eur]["sigil"]]
        h2, b2, _ = alice.prepare([coin[eur]["ref"]], [output(eur)])
        alice.seal(h2, b2, alice.authorise(h2, b2))
        self.assertEqual(alice.abort(header), [sigil])

        # A handover in which the snapshot of one old member repeats the dead bind.
        new_idx = c.add_members(R, [kind] * 4, c.admin())
        c.start_all(new_idx)
        for i in new_idx:
            c.witnesses[i]["pending"] = False
        new = c.urls(new_idx)
        freeze = RemoteWitness.freeze

        def padding(w, *args, **kw):
            sig, snap = freeze(w, *args, **kw)
            if w.url.rstrip("/") == urls[0].rstrip("/"):
                log = snap[sigil]
                dead = next(e for e in log if e["kind"] == "bind")
                snap[sigil] = [dict(dead, pad=i) for i in range(MAX_STATUS_SCAN)] + log
            return sig, snap

        with mock.patch.object(RemoteWitness, "freeze", padding):
            self.assertEqual(net.rotate(R, new, c.token), 1)
        net.urls[R] = new

        # The owner binds the coin again; only one member gets the request, and the pledge is lost.
        outs = [output(usd)]
        header, body, live = alice.prepare([ref], outs)
        RemoteWitness(new[0]).spend(request(header, alice.authorise(header, body)))
        st = RemoteWitness(new[0]).status(sigil, 1)
        self.assertEqual(st["tid"], live)
        self.assertEqual([a["tid"] for a in st["auths"]], [live])
        alice.pledged.clear()
        alice.pending.clear()
        other, other_body, _ = alice.prepare([ref], [output(usd)])
        with self.assertRaisesRegex(ValueError, "already bound to another transition"):
            alice.authorise(other, other_body)

    def test_python_daemons(self):
        self._scenario("python")

    @requires_rust
    def test_rust_daemons(self):
        self._scenario("rust")


if __name__ == "__main__":
    unittest.main()
