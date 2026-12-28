"""Release certificates against real daemons (SPEC §5.8): the replay of a released pledge is refused.

The wallet authorises a payment nobody receives, releases it once it expires, and the home rotates. A faulty
old member and a faulty old standby member add the authorisation back to what they hand over. The new member
must not take it. The control shows that without the certificate (an older wallet) the same hand-over makes
the new member vote the released payment.

With ``SIGIL_OLD_WITNESS_BIN`` (a Rust witness from before the certificate, e.g. commit 36cfa65): a home of
older daemons still releases.
"""

import os
import unittest
from unittest import mock

from sigil.server import RemoteStandby, RemoteWitness, Unsupported
from sigil.wallet import Wallet
from sigil.witness import Rejected
from tests.integration.harness import MIXED, IntegrationCase, wait_until

TTL = 4
SKEW = 1


class Case(IntegrationCase):
    def home(self, kinds: list, standby_kinds: list, old_kind: str | None = None, old: int = 0, mirror=None):
        c = self.c
        S, idx = c.constellation("rel", kinds, committee=standby_kinds, dead_man=600, start=False)
        ks = [i for i, w in enumerate(c.witnesses) if w.get("role") == "standby"]
        for i in idx[:old]:
            c.witnesses[i]["kind"] = old_kind
        c.start_all(idx + ks)
        net = self.net({S: c.urls(idx)}, committees={S: c.urls(ks)})
        alice = Wallet("alice", net, S, pledge_ttl=TTL, max_skew=SKEW)
        bob = Wallet("bob", net, S)
        usd = alice.issue("USD", 100)
        sigil = next(h["sigil"] for h in alice.holdings.values())
        header, body, tid = alice.prepare(*alice.payment_outputs(usd, 10, bob.address()))
        unlocks = alice.authorise(header, body)           # authorised, and it reaches nobody
        parcel = alice.dossier.output(body["inputs"][0])
        req = {"sigil": sigil, "header": header, "home": S, "lock": parcel["lock"], "salt": parcel["salt"],
               "unlock": unlocks[sigil]}
        if mirror is not None:                            # ... but one standby member, while it is live
            RemoteStandby(c.urls(ks)[mirror]).mirror_bind(dict(req, version=0))
        wait_until(alice.pledged[sigil][2] + SKEW + 1.5, "the authorisation to expire")
        return S, idx, ks, net, alice, sigil, tid, req


class ReleaseCertificateDaemons(Case):
    def run_case(self, kinds: list, standby_kinds: list, new_kind: str, *, certificate: bool = True):
        c = self.c
        S, old, ks, net, alice, sigil, tid, req = self.home(kinds, standby_kinds)
        if not certificate:
            alice._certify = lambda *a: True
        self.assertTrue(alice.unpledge_if_unbound(sigil))
        new = c.add_members(S, [new_kind], c.admin())
        c.start_all(new)
        for i in new:
            c.witnesses[i]["pending"] = False

        entry = {"kind": "bind", "gen": 0, "auth": {k: req[k] for k in ("home", "lock", "salt", "unlock", "header")}}
        handed, faulty = [], {c.urls(old)[3], c.urls(ks)[3]}

        def lying(original):
            def call(remote, *args, **kw):
                sig, snapshot = original(remote, *args, **kw)
                if remote.url in faulty:
                    snapshot = dict(snapshot, **{sigil: snapshot.get(sigil, []) + [entry]})
                handed.append(snapshot)
                return sig, snapshot
            return call

        with mock.patch.object(RemoteWitness, "freeze", lying(RemoteWitness.freeze)), \
             mock.patch.object(RemoteStandby, "succeed", lying(RemoteStandby.succeed)):
            net.rotate(S, c.urls(new), c.token)
        self.assertGreaterEqual(sum(entry in s.get(sigil, []) for s in handed), 1, "the forgery was not handed over")
        member = RemoteWitness(c.urls(new)[0])
        if certificate:
            self.assertTrue(any(e.get("kind") == "expired" and e["tid"] == tid
                                for s in handed for e in s.get(sigil, [])))
            self.assertIsNone(member.status(sigil)["tid"])
            with self.assertRaisesRegex(Rejected, "expired"):
                member.spend(req)
        else:
            self.assertEqual(member.status(sigil)["tid"], tid)
            self.assertEqual(member.spend(req)["tid"], tid)

    def run_standby_holder(self, kinds: list, standby_kinds: list, new_kind: str, holder: int = 0):
        """A standby member alone holds the binding. A holder that skips STATUS collects every statement it
        can once the authorisation expired: no daemon may take a certificate from that, and the binding must
        reach the next version."""
        c = self.c
        S, old, ks, net, alice, sigil, tid, req = self.home(kinds, standby_kinds, mirror=holder)
        expires = alice.pledged[sigil][2]
        members, committee = [RemoteWitness(u) for u in c.urls(old)], [RemoteStandby(u) for u in c.urls(ks)]
        sigs = {w.pk: w.unheld(dict(req, version=0))["sig"] for w in members}
        standby = {}
        for i, m in enumerate(committee):
            if i == holder:
                with self.assertRaisesRegex(Rejected, "holds the binding"):
                    m.unheld(dict(req, version=0))
            else:
                standby[m.pk] = m.unheld(dict(req, version=0))["sig"]
        cert = {"kind": "expired", "version": 0, "gen": 0, "tid": tid, "expires": expires,
                "sigs": sigs, "standby": standby}
        self.assertEqual(len(standby), 3)
        taken = []
        for w in [*members, *committee]:
            try:
                w.expire(sigil, cert)
                taken.append(w.url)
            except Rejected:
                pass

        new = c.add_members(S, [new_kind], c.admin())
        c.start_all(new)
        for i in new:
            c.witnesses[i]["pending"] = False
        faulty = c.urls(ks)[(holder + 1) % 4]

        def lying(original):
            def call(remote, *args, **kw):
                sig, snapshot = original(remote, *args, **kw)
                if remote.url == faulty:                  # a faulty one hands the certificate over anyway
                    snapshot = dict(snapshot, **{sigil: snapshot.get(sigil, []) + [cert]})
                return sig, snapshot
            return call

        with mock.patch.object(RemoteStandby, "succeed", lying(RemoteStandby.succeed)):
            net.rotate(S, c.urls(new), c.token)
        member = RemoteWitness(c.urls(new)[0])
        self.assertEqual(member.status(sigil)["tid"], tid, "the mirrored binding was voided")
        self.assertEqual(member.spend(req)["tid"], tid)
        self.assertEqual(taken, [], "a certificate without every standby member was taken")

    def again(self):
        self.doCleanups()
        self.setUp()

    def test_rust_daemons(self):
        self.run_case(["rust"] * 4, ["rust"] * 4, "rust")

    def test_python_daemons(self):
        self.run_case(["python"] * 4, ["python"] * 4, "python")

    def test_mixed_daemons(self):
        standby = ["python", "rust", "python", "rust"]
        self.run_case(MIXED, standby, "python")
        self.again()
        self.run_case(standby, MIXED, "rust")

    def test_a_binding_one_rust_standby_member_holds_survives(self):
        self.run_standby_holder(["rust"] * 4, ["rust"] * 4, "rust")

    def test_a_binding_one_python_standby_member_holds_survives(self):
        self.run_standby_holder(["python"] * 4, ["python"] * 4, "python")

    def test_a_binding_one_standby_member_holds_survives_in_a_mixed_home(self):
        standby = ["python", "rust", "python", "rust"]
        self.run_standby_holder(MIXED, standby, "python", holder=1)      # a Rust holder
        self.again()
        self.run_standby_holder(standby, MIXED, "rust", holder=1)        # a Python holder

    def test_control_without_a_certificate_the_replay_completes(self):
        self.run_case(MIXED, MIXED, "rust", certificate=False)
        self.again()
        self.run_case(MIXED, MIXED, "python", certificate=False)

    def test_a_forged_certificate_and_an_unknown_call(self):
        S, old, _ks, _net, alice, sigil, tid, req = self.home(MIXED, MIXED)
        urls = self.c.urls(old)
        expires = alice.pledged[sigil][2]
        for url in urls[:2]:                                   # one Rust, one Python
            w = RemoteWitness(url)
            forged = {"kind": "expired", "version": 0, "gen": 0, "tid": tid, "expires": expires,
                      "sigs": {w.pk: "00" * 64}, "standby": {}}
            with self.assertRaisesRegex(Rejected, "invalid release certificate"):
                w.expire(sigil, forged)
            with self.assertRaisesRegex(Rejected, "not serving"):
                w.unheld(dict(req, version=1))
            with self.assertRaises(Unsupported):
                w._call("no_such_call", {})


@unittest.skipUnless(os.environ.get("SIGIL_OLD_WITNESS_BIN"),
                     "set SIGIL_OLD_WITNESS_BIN to a Rust witness built before release certificates (commit 36cfa65)")
class AHomeOfOlderDaemons(Case):
    def test_it_releases_as_before(self):
        *_, alice, sigil, _tid, _req = self.home(["rust"] * 4, ["rust"] * 4, "rust_old", old=4)
        self.assertTrue(alice.unpledge_if_unbound(sigil))

    def test_one_older_member_holds_the_pledge(self):
        *_, alice, sigil, _tid, _req = self.home(["rust"] * 4, ["rust"] * 4, "rust_old", old=1)
        self.assertFalse(alice.unpledge_if_unbound(sigil))


if __name__ == "__main__":
    unittest.main()
