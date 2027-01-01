"""A release while a rotation or takeover is incomplete, against real daemons (SPEC §4 rule 3, §5.8).

One member is frozen by a rotation that did not complete, or one standby member is fenced by a takeover that did
not: the wallet releases its expired pledge. The same rotation or takeover is completed afterwards, with the
frozen (fenced) member lying about what it holds: no new member votes the released payment, and the coin is paid
to somebody else once. A wallet that still sees a version really replaced keeps its pledge.

With ``SIGIL_OLD_WITNESS_BIN`` (commit 5972adc, before frozen members signed): an older frozen member keeps the
pledge until the rotation completes, and ``check-home`` says so without calling the home exposed.
"""

import os
import signal
import unittest
from unittest import mock

from sigil import model
from sigil.charter import Registry
from sigil.protections import home_report
from sigil.server import RemoteStandby, RemoteWitness
from sigil.wallet import Wallet
from sigil.witness import Rejected
from tests.integration.harness import MIXED, IntegrationCase, poll, wait_until

TTL = 6
SKEW = 1
DEAD_MAN = 3
OTHER = ["python", "rust", "python", "rust"]


class Case(IntegrationCase):
    def home(self, kinds: list, standby_kinds: list | None = None, old: int = 0):
        """A home, and bob with two coins of it, each authorised in a payment that reached nobody."""
        c = self.c
        S, idx = c.constellation("inc", kinds, committee=standby_kinds, dead_man=DEAD_MAN if standby_kinds else None,
                                 start=False)
        for i in idx[:old]:
            c.witnesses[i]["kind"] = "rust_old"
        c.start_all(idx)
        ks = c.indices(S, role="standby") if standby_kinds else []
        for i in ks:
            c.witnesses[i]["args"] += ["--members", *c.urls(idx), "--probe-every", "0.5"]
        c.start_all(ks)
        net = self.net({S: c.urls(idx)}, committees={S: c.urls(ks)} if ks else {})
        alice, bob = Wallet("alice", net, S), Wallet("bob", net, S, pledge_ttl=TTL, max_skew=SKEW)
        usd = alice.issue("USD", 100)
        tid = alice.transact(*alice.payment_outputs(usd, 100, bob.address()))
        bob.receive(alice.dossier.ancestry([tid]), [model.ref(tid, 0)])
        return S, idx, ks, net, alice, bob, usd

    def pledge(self, net, alice, bob, S, usd):
        held = next(iter(bob.holdings.values()))
        header, body, tid = bob.prepare(*bob.payment_outputs(usd, 100, alice.address()))
        unlocks = bob.authorise(header, body)
        parcel = held["parcel"]
        return held["sigil"], tid, {"sigil": held["sigil"], "header": header, "home": S, "lock": parcel["lock"],
                                    "salt": parcel["salt"], "unlock": unlocks[held["sigil"]]}

    def expire(self, bob, sigil):
        wait_until(bob.pledged[sigil][2] + SKEW + 1.5, "the authorisation to expire")

    def new_members(self, S: str, kinds: list) -> list:
        c = self.c
        new = c.add_members(S, kinds, c.admin())
        c.start_all(new)
        for i in new:
            c.witnesses[i]["pending"] = False
        return new

    def after_completion(self, net, alice, bob, usd, sigil, req, new: list):
        """The released payment is never voted; the coin is paid to alice instead, once."""
        members = [RemoteWitness(u) for u in self.c.urls(new)]

        def never():
            for w in members:
                with self.assertRaises(Rejected):
                    w.spend(req)
        never()
        # Members hold the replayed binding (a bare certificate drops nothing): signing it again is the way out
        # (SPEC §5.8, limitation 3), and it is the payment bob then completes.
        self.assertEqual({w.status(sigil)["tid"] for w in members}, {model.transition_id(req["header"])})
        tid = bob.complete_released(model.transition_id(req["header"]))
        alice.receive(bob.dossier.ancestry([tid]), [model.ref(tid, 0)])
        self.assertEqual(alice.balance(usd), 100)

    def spend_instead(self, alice, bob, usd, req):
        carol = Wallet("carol", bob.network, next(iter(bob.holdings.values()))["parcel"]["home"])
        tid = bob.transact(*bob.payment_outputs(usd, 100, carol.address()))
        carol.receive(bob.dossier.ancestry([tid]), [model.ref(tid, 0)])
        self.assertEqual(carol.balance(usd), 100)
        return tid


class Frozen(Case):
    def run_frozen(self, kinds: list, new_kinds: list, *, lying: bool):
        c = self.c
        S, idx, _ks, net, alice, bob, usd = self.home(kinds)
        new = self.new_members(S, new_kinds)
        freeze = RemoteWitness.freeze
        frozen_url = c.urls(idx)[0]

        def only_one(remote, *args, **kw):
            if remote.url != frozen_url:
                raise Rejected("not reached")
            return freeze(remote, *args, **kw)

        with mock.patch.object(RemoteWitness, "freeze", only_one), self.assertRaises(RuntimeError):
            net.rotate(S, c.urls(new), c.token)
        first = RemoteWitness(frozen_url)
        self.assertTrue(first.retired())
        sigil, tid, req = self.pledge(net, alice, bob, S, usd)
        self.expire(bob, sigil)
        with self.assertRaisesRegex(Rejected, "not active"):
            first.unheld(dict(req, version=0))                    # only when asked for
        self.assertTrue(bob.unpledge_if_unbound(sigil))
        entry = {"kind": "bind", "gen": 0, "auth": {k: req[k] for k in ("home", "lock", "salt", "unlock", "header")}}

        def lie(remote, *args, **kw):
            sig, snapshot = freeze(remote, *args, **kw)
            if remote.url == frozen_url:
                snapshot = dict(snapshot, **{sigil: snapshot.get(sigil, []) + [entry]})
            return sig, snapshot

        if lying:
            with mock.patch.object(RemoteWitness, "freeze", lie):
                net.rotate(S, c.urls(new), c.token)
            self.after_completion(net, alice, bob, usd, sigil, req, new)
        else:
            paid = self.spend_instead(alice, bob, usd, req)       # before the rotation completes
            net.rotate(S, c.urls(new), c.token)
            for u in c.urls(new):
                w = RemoteWitness(u)
                self.assertEqual(w.status(sigil)["tid"], paid)
                with self.assertRaises(Rejected):
                    w.spend(req)

    def again(self):
        self.doCleanups()
        self.setUp()

    def test_rust_daemons(self):
        self.run_frozen(["rust"] * 4, ["rust"] * 4, lying=True)

    def test_python_daemons(self):
        self.run_frozen(["python"] * 4, ["python"] * 4, lying=True)

    def test_mixed_daemons(self):
        self.run_frozen(MIXED, OTHER, lying=True)
        self.again()
        self.run_frozen(OTHER, MIXED, lying=False)

    def test_a_wallet_behind_a_completed_rotation_keeps_the_pledge(self):
        c = self.c
        S, idx, _ks, net, alice, bob, usd = self.home(MIXED)
        sigil, _tid, _req = self.pledge(net, alice, bob, S, usd)
        chain = net.registry.chain(S)
        new = self.new_members(S, OTHER)
        net.rotate(S, c.urls(new), c.token)
        self.expire(bob, sigil)
        stale = self.net({S: c.urls(idx)})
        stale.registry = Registry()
        stale.registry.add_chain(S, chain)
        stale.refresh_charters = lambda _cid: None
        bob.network = stale
        self.assertFalse(bob.unpledge_if_unbound(sigil))


class Fenced(Case):
    def run_fenced(self, kinds: list, standby_kinds: list, new_kinds: list):
        c = self.c
        S, idx, ks, net, alice, bob, usd = self.home(kinds, standby_kinds)
        new = self.new_members(S, new_kinds)
        nk = c.add_standbys(S, OTHER, c.admin())
        c.start_all(nk)
        succeed = RemoteStandby.succeed
        committee = c.urls(ks)

        def only_one(remote, *args, **kw):
            if remote.url != committee[0]:
                raise Rejected("not reached")
            return succeed(remote, *args, **kw)

        for i in idx:
            c.kill(i, signal.SIGKILL)
        poll(lambda: all(RemoteStandby(u).info()["dead"] for u in committee), timeout=DEAD_MAN + 30,
             interval=0.5, what="the dead man")
        with mock.patch.object(RemoteStandby, "succeed", only_one), self.assertRaisesRegex(RuntimeError, "fenced"):
            net.succeed(S, c.urls(new), c.token, committee_urls=c.urls(nk), dead_man=DEAD_MAN)
        for i in idx:
            c.restart(i)
        fenced = RemoteStandby(committee[0])
        self.assertTrue(fenced.retired())
        sigil, _tid, req = self.pledge(net, alice, bob, S, usd)
        self.expire(bob, sigil)
        with self.assertRaisesRegex(Rejected, "fenced"):
            fenced.unheld(dict(req, version=0))
        self.assertTrue(bob.unpledge_if_unbound(sigil))
        entry = {"kind": "bind", "gen": 0, "auth": {k: req[k] for k in ("home", "lock", "salt", "unlock", "header")}}

        def lie(remote, *args, **kw):
            sig, snapshot = succeed(remote, *args, **kw)
            if remote.url == committee[0]:
                snapshot = dict(snapshot, **{sigil: snapshot.get(sigil, []) + [entry]})
            return sig, snapshot

        with mock.patch.object(RemoteStandby, "succeed", lie):   # the same successor, completed cooperatively
            # compact=False: a takeover carries the checkpoint as it is, and this must be the same charter body
            net.rotate(S, c.urls(new), c.token, committee_urls=c.urls(nk), dead_man=DEAD_MAN, compact=False)
        self.after_completion(net, alice, bob, usd, sigil, req, new)

    def again(self):
        self.doCleanups()
        self.setUp()

    def test_rust_daemons(self):
        self.run_fenced(["rust"] * 4, ["rust"] * 4, ["rust"] * 4)

    def test_python_daemons(self):
        self.run_fenced(["python"] * 4, ["python"] * 4, ["python"] * 4)

    def test_mixed_daemons(self):
        self.run_fenced(MIXED, OTHER, OTHER)
        self.again()
        self.run_fenced(OTHER, MIXED, MIXED)


@unittest.skipUnless(os.environ.get("SIGIL_OLD_WITNESS_BIN"),
                     "set SIGIL_OLD_WITNESS_BIN to a Rust witness built before frozen members signed (commit 5972adc)")
class AFrozenOlderMember(Case):
    def test_it_keeps_the_pledge_and_check_home_says_why(self):
        S, idx, _ks, net, alice, bob, usd = self.home(["rust"] * 4, old=1)
        row = home_report(net, S)["protections"]["frozen-statements"]
        self.assertEqual((row["lacking_members"], row["exposed"]), (1, False))
        new = self.new_members(S, ["rust"] * 4)
        freeze, urls = RemoteWitness.freeze, self.c.urls(idx)

        def only_old(remote, *args, **kw):
            if remote.url != urls[0]:
                raise Rejected("not reached")
            return freeze(remote, *args, **kw)

        with mock.patch.object(RemoteWitness, "freeze", only_old), self.assertRaises(RuntimeError):
            net.rotate(S, self.c.urls(new), self.c.token)
        sigil, _tid, _req = self.pledge(net, alice, bob, S, usd)
        self.expire(bob, sigil)
        self.assertFalse(bob.unpledge_if_unbound(sigil))
        net.rotate(S, self.c.urls(new), self.c.token)
        self.assertTrue(bob.unpledge_if_unbound(sigil))


if __name__ == "__main__":
    unittest.main()
