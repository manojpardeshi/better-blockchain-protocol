"""A release that never becomes final, against real daemons (SPEC §5.8): interrupted and resumed, and a coin a
replay has left stuck, reported by ``cli releases`` and recovered by ``cli complete-released``.

A member "without storage receipts" is played by the client refusing to ask it (``RemoteWitness.receipt``
raises ``Unsupported``), so the wallet releases on the bare certificate, as it would against such a build.
"""

import json
from unittest import mock

from sigil import model, wallet_store
from sigil.server import RemoteStandby, RemoteWitness, Unreachable, Unsupported
from sigil.validate import Dossier
from sigil.wallet import Wallet
from sigil.witness import Rejected
from tests.integration.harness import MIXED
from tests.integration.test_release_certificate_daemons import Case


class ReleaseProgressDaemons(Case):
    def run_stuck(self, kinds: list, standby_kinds: list, new_kind: str):
        c = self.c
        S, old, ks, net, alice, sigil, tid, req = self.home(kinds, standby_kinds)
        older, real = set(c.urls(old)[2:]), RemoteWitness.receipt

        def receipt(remote, s, cert):
            if remote.url in older:
                raise Unsupported("unknown method 'receipt'")
            return real(remote, s, cert)

        with mock.patch.object(RemoteWitness, "receipt", receipt):
            self.assertEqual(alice.release_expired_pledges(), [sigil])
        self.assertEqual(alice.releasing, {})

        new = c.add_members(S, [new_kind], c.admin())
        c.start_all(new)
        for i in new:
            c.witnesses[i]["pending"] = False
        entry = {"kind": "bind", "gen": 0, "auth": {k: req[k] for k in ("home", "lock", "salt", "unlock", "header")}}
        faulty = {c.urls(old)[3], c.urls(ks)[3]}

        def lying(original):
            def call(remote, *args, **kw):
                sig, snapshot = original(remote, *args, **kw)
                if remote.url in faulty:
                    snapshot = dict(snapshot, **{sigil: snapshot.get(sigil, []) + [entry]})
                return sig, snapshot
            return call

        with mock.patch.object(RemoteWitness, "freeze", lying(RemoteWitness.freeze)), \
             mock.patch.object(RemoteStandby, "succeed", lying(RemoteStandby.succeed)):
            net.rotate(S, c.urls(new), c.token)
        member = RemoteWitness(c.urls(new)[0])
        self.assertEqual(member.status(sigil)["tid"], tid)
        with self.assertRaisesRegex(Rejected, "released by a certificate"):
            member.spend(dict(req, mirror=[]))

        wallet_store.save(alice, self.wpath("alice"))
        self.write_directory(c.directory())
        (row,) = self.cli("alice", "releases")["releases"]
        self.assertEqual((row["state"], row["tid"]), ("stuck", tid), row)
        out = self.file("payment.json")
        self.assertEqual(self.cli("alice", "complete-released", tid, "--out", out)["tid"], tid)
        self.assertEqual(self.cli("alice", "releases")["releases"], [])
        with open(out) as f:
            payment = json.load(f)
        self.assertIn(tid, {model.transition_id(t["header"]) for t in payment["dossier"]["transitions"].values()})
        self.assertEqual(self.cli_balance("alice", self.asset_of(payment)), 90)
        Dossier.from_json(json.dumps(payment["dossier"]))

    def asset_of(self, payment: dict) -> str:
        (ref,) = payment["refs"]
        return Dossier.from_json(json.dumps(payment["dossier"])).output(ref)["asset"]

    def run_interrupted(self, kinds: list, standby_kinds: list):
        S, old, _ks, net, alice, sigil, tid, _req = self.home(kinds, standby_kinds)
        silent, real = self.c.urls(old)[3], RemoteWitness.receipt

        def receipt(remote, s, cert):
            if remote.url == silent:
                raise Unreachable("no answer")
            return real(remote, s, cert)

        directory = self.wpath("alice")
        alice.on_pledge = lambda w: wallet_store.save(w, directory)
        with mock.patch.object(RemoteWitness, "receipt", receipt):
            self.assertEqual(alice.release_expired_pledges(), [])
        again: Wallet = wallet_store.load(directory, net)          # the wallet process died here
        self.assertEqual(len(again.releasing[sigil]["receipts"]), 3)
        self.assertIn(sigil, again.pledged)
        with mock.patch.object(RemoteWitness, "unheld", side_effect=AssertionError("asked again")):
            self.assertTrue(again.unpledge_if_unbound(sigil))
        for u in self.c.urls(old):
            self.assertIsNone(RemoteWitness(u).status(sigil)["tid"])
        self.assertEqual(again.releasing, {})

    def test_stuck_coin_in_a_mixed_home(self):
        self.run_stuck(MIXED, ["python", "rust", "python", "rust"], "python")

    def test_stuck_coin_in_a_rust_successor(self):
        self.run_stuck(["python", "rust", "python", "rust"], MIXED, "rust")

    def test_an_interrupted_release_resumes(self):
        self.run_interrupted(MIXED, ["python", "rust", "python", "rust"])
