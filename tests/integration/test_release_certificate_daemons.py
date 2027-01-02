"""Release certificates against real daemons (SPEC §5.8): the replay of a released pledge is refused.

The wallet authorises a payment nobody receives, releases it once it expires, and the home rotates. A faulty
old member and a faulty old standby member add the authorisation back to what they hand over. The new member
must not take it. The control shows that without the certificate (an older wallet) the same hand-over makes
the new member vote the released payment.

And one seal per coin (formal/MC_lrotd.tla): three versions, a member of the second that adopts after the
certificate was stored at one member, a hostile owner, and one faulty key.

And a dead payment that a member ever held is certified by nobody, so members that cannot verify why it died
keep it bound and the coin is never sealed twice (formal/SigilCertHistory.tla).

And a certificate of a LATER version than an adopter's own drops nothing there (formal/MC_lroth.tla): split
votes make a second payment dead by proof; members that adopt a superseded version only after its successors
certified the first payment must keep it bound, or the dead one is sealed.

With ``SIGIL_OLD_WITNESS_BIN``: a home of older daemons still releases. From before the certificate (commit
36cfa65), or from before storage receipts (commit 2a7a2d8), where only the bare certificate is stored. A home of members from before the history rule
(commit f5ddf57) is still exposed; one upgraded member in the certificate's version is enough.
"""

import json
import os
import time
import unittest
from unittest import mock

from sigil import model
from sigil.charter import charter_body, charter_hash, successor_clause
from sigil.proofs import proves_dead, release_cert_key, verify_seal
from sigil.protections import home_report
from sigil.server import RemoteNetwork, RemoteStandby, RemoteWitness, Unsupported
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


class DeadPayment(IntegrationCase):
    """Homes x and y, nobody faulty. A spends a coin of x and one of y; x seals A, y seals a rival for its coin,
    so A is dead and x's members release it with that proof. The home rotates to v1 (which knows y) and then
    to v2, whose members know nothing of y and so cannot verify the release that was handed to them."""

    def scene(self, v0: list, v1: list, v2: list, *, old: int = 0):
        """Up to the point where v1 serves. ``old``: how many members of v1 are ``rust_old``."""
        c = self.c
        S, ix = c.constellation("x", v0, start=False)
        Y, iy = c.constellation("y", v0, start=False)
        c.start_all(ix + iy)
        net = self.net({S: c.urls(ix), Y: c.urls(iy)})
        alice, bob = Wallet("alice", net, S, pledge_ttl=TTL, max_skew=SKEW), Wallet("bob", net, S)
        alice._bound_elsewhere = lambda *a: False             # hostile: signs two spends of one coin
        usd = alice.issue("USD", 100)
        eur, gbp = alice.issue("EUR", 100, home=Y), alice.issue("GBP", 100, home=Y)
        s, s2 = (next(h["sigil"] for h in alice.holdings.values() if h["parcel"]["asset"] == a) for a in (usd, eur))

        def sign(*assets):
            alice.pledged.clear()
            refs, outs = [], []
            for a in assets:
                r, o = alice.payment_outputs(a, 100, bob.address())
                refs, outs = refs + r, outs + o
            header, body, tid = alice.prepare(refs, outs)
            unlocks, reqs = alice.authorise(header, body), {}
            for ref in body["inputs"]:
                p = alice.dossier.output(ref)
                sigil = model.sigil_of(p)
                reqs[sigil] = {"sigil": sigil, "header": header, "home": p["home"], "lock": p["lock"],
                               "salt": p["salt"], "unlock": unlocks[sigil]}
            return tid, body, reqs

        tid_a, _body, a = sign(usd, eur)
        _tid_u, body_u, u = sign(eur)
        x0 = [RemoteWitness(url) for url in c.urls(ix)]
        for w in x0[:3]:
            w.spend(a[s])
        seal_u = model.seal_from_votes([RemoteWitness(url).spend(u[s2]) for url in c.urls(iy)[:3]])
        self.assertTrue(verify_seal(seal_u, net.registry))
        death = {"kind": "seal", "sigil": s2, "gen": 0, "parcel": alice.dossier.output(body_u["inputs"][0]),
                 "seal": seal_u}
        for w in x0[:3]:
            self.assertEqual(w.release(s, death), 1)
        wait_until(a[s]["unlock"]["expires"] + SKEW + 1.5, "A's authorisation to expire")

        # The driver knows x only and never passes y's chain on, as one of a build from before it took cited
        # chains from the old members to the new (or an operator rotating by hand). The history rule is about
        # members that cannot verify the release.
        older = mock.patch.multiple(RemoteNetwork, _charters_first=lambda *a: None, _fetch_chains=lambda *a: {})
        older.start()
        self.addCleanup(older.stop)
        driver = self.net({S: c.urls(ix)})
        new1, new2 = c.add_members(S, v1, c.admin()), c.add_members(S, v2, c.admin())
        for i in new1[:old]:
            c.witnesses[i]["kind"] = "rust_old"
        c.start_all(new1)
        with open(c.registry) as f:
            chains = json.load(f)
        full, c.registry = c.registry, c.registry + ".blind"  # v2 is started without y's chain
        with open(c.registry, "w") as f:
            json.dump({S: chains[S]}, f)
        c.start_all(new2)
        c.registry = full
        for i in new1 + new2:
            c.witnesses[i]["pending"] = False
        driver.rotate(S, c.urls(new1), c.token)

        def onward():
            driver.rotate(S, c.urls(new2), c.token)
            return [RemoteWitness(url) for url in c.urls(new2)]

        def second_spend():
            return sign(usd, gbp)[2][s]

        return {"S": S, "Y": Y, "net": net, "alice": alice, "s": s, "usd": usd, "tid": tid_a, "req": a[s],
                "death": death, "v1": [RemoteWitness(url) for url in c.urls(new1)], "onward": onward,
                "second_spend": second_spend, "sign": sign, "driver": driver}

    def certify(self, t: dict) -> int:
        """Ask every member of v1 for a certificate of the dead A, and finish it if all sign. Returns how many
        did."""
        req, sigs = dict(t["req"], version=1), {}
        for w in t["v1"]:
            try:
                sigs[w.pk] = w.unheld(req)["sig"]
            except Rejected as e:
                self.assertIn("holds the binding", str(e))
        if len(sigs) == 4:
            cert = {"kind": "expired", "version": 1, "gen": 0, "tid": t["tid"], "expires": req["unlock"]["expires"],
                    "sigs": sigs, "standby": {}}
            receipts = {w.pk: w.receipt(t["s"], cert)["sig"] for w in t["v1"]}
            for w in t["v1"]:
                w.expire(t["s"], dict(cert, stored=True, sigs=receipts))
        return len(sigs)

    def run_kept(self, v0: list, v1: list, v2: list):
        t = self.scene(v0, v1, v2)
        self.assertEqual(self.certify(t), 0, "a member signed for a binding its log held")
        fresh = t["onward"]()
        with self.assertRaises(Rejected):                     # they really cannot verify the release ...
            fresh[0].release(t["s"], t["death"])
        req_r = t["second_spend"]()
        for w in fresh:
            self.assertEqual(w.status(t["s"])["tid"], t["tid"], "the dead A was dropped")
            with self.assertRaises(Rejected):
                w.spend(req_r)
        # ... and once they can, the coin moves on.
        for w in fresh:
            w.gossip({"charters": {t["Y"]: t["net"].registry.chain(t["Y"])}})
            self.assertEqual(w.release(t["s"], t["death"]), 1)
        alice = t["alice"]
        next(h for h in alice.holdings.values() if h["sigil"] == t["s"])["gen"] = 1
        moved = t["sign"](t["usd"])[2][t["s"]]
        seal = model.seal_from_votes([w.spend(moved) for w in fresh])
        self.assertTrue(verify_seal(seal, t["driver"].registry))     # the net that knows the new version

    def test_rust_daemons(self):
        self.run_kept(["rust"] * 4, ["rust"] * 4, ["rust"] * 4)

    def test_python_daemons(self):
        self.run_kept(["python"] * 4, ["python"] * 4, ["python"] * 4)

    def test_mixed_daemons(self):
        other = ["python", "rust", "python", "rust"]
        self.run_kept(MIXED, other, MIXED)
        self.doCleanups()
        self.setUp()
        self.run_kept(other, MIXED, other)


@unittest.skipUnless(os.environ.get("SIGIL_OLD_WITNESS_BIN"),
                     "set SIGIL_OLD_WITNESS_BIN to a Rust witness built before the certificate history rule "
                     "(commit f5ddf57)")
class AHomeFromBeforeTheHistoryRule(DeadPayment):
    test_rust_daemons = test_python_daemons = test_mixed_daemons = None

    def test_a_version_of_older_members_is_exposed(self):
        t = self.scene(["rust"] * 4, ["rust"] * 4, ["rust"] * 4, old=4)
        self.assertEqual(self.certify(t), 4)
        fresh = t["onward"]()
        req_r = t["second_spend"]()
        seal = model.seal_from_votes([w.spend(req_r) for w in fresh])     # the coin's second seal
        self.assertTrue(verify_seal(seal, t["driver"].registry))

    def test_one_upgraded_member_protects_the_version(self):
        t = self.scene(["rust"] * 4, ["rust"] * 4, ["rust"] * 4, old=3)
        self.assertEqual(self.certify(t), 3)
        fresh = t["onward"]()
        req_r = t["second_spend"]()
        for w in fresh:
            self.assertEqual(w.status(t["s"])["tid"], t["tid"])
            with self.assertRaises(Rejected):
                w.spend(req_r)


class Superseded(IntegrationCase):
    """v0 = {a, b, c, z} with a committee K splits: a and z vote A, b votes B. Both expire and the owner signs
    T, which those three votes prove dead. v0 rotates to v1 = {d, e, g, h}, none of which has adopted yet; K
    mirrors T, takes over (they are silent) and v2 certifies that it never held A. Then v1 adopts, from v0's
    logs and that certificate, and is asked to vote T with K's acks."""

    def run_late(self, v0: list, standbys: list, v1: list, v2: list, *, old: int = 0, faulty: int = 0) -> int:
        """How many members of v1 vote T. ``old`` of them are ``rust_old``; ``faulty`` more are handed a
        hand-over without A, which is what a member that does as it likes amounts to."""
        c, dead_man = self.c, 3
        S, ix = c.constellation("late", v0, committee=standbys, dead_man=600, start=False)
        iks = [i for i, w in enumerate(c.witnesses) if w.get("role") == "standby"]
        c.start_all(ix + iks)
        net = self.net({S: c.urls(ix)}, committees={S: c.urls(iks)})
        alice, bob = Wallet("alice", net, S, pledge_ttl=6, max_skew=SKEW), Wallet("bob", net, S)
        alice._bound_elsewhere = lambda *x: False             # hostile: signs several spends of one coin
        usd = alice.issue("USD", 100)
        sigil = next(h["sigil"] for h in alice.holdings.values())

        def sign(amount):
            alice.pledged.clear()
            header, body, tid = alice.prepare(*alice.payment_outputs(usd, amount, bob.address()))
            unlocks = alice.authorise(header, body)
            parcel = alice.dossier.output(body["inputs"][0])
            return tid, body, {"sigil": sigil, "header": header, "home": S, "lock": parcel["lock"],
                               "salt": parcel["salt"], "unlock": unlocks[sigil]}

        a, b, third, z = [RemoteWitness(u, admin_token=c.token) for u in c.urls(ix)]
        committee = [RemoteStandby(u, admin_token=c.token) for u in c.urls(iks)]
        (tid_a, body_a, req_a), (_tid_b, _body, req_b) = sign(10), sign(20)
        votes = []
        for w, req in ((a, req_a), (b, req_b), (z, req_a)):
            acks = [m.mirror_bind(dict(req, version=0)) for m in committee[:3]]
            votes.append(w.spend(dict(req, mirror=acks)))
        wait_until(max(req_a["unlock"]["expires"], req_b["unlock"]["expires"]) + SKEW + 1.5, "A and B to expire")
        alice.pledge_ttl = 120
        tid_t, _body, req_t = sign(30)
        death = {"kind": "votes", "sigil": sigil, "gen": 0, "parcel": alice.dossier.output(body_a["inputs"][0]),
                 "votes": votes}
        self.assertTrue(proves_dead(req_t["header"], tid_t, death, net.registry))

        new1, new2 = c.add_members(S, v1, c.admin()), c.add_members(S, v2, c.admin())
        for i in new1[:old]:
            c.witnesses[i]["kind"] = "rust_old"
        c.start_all(new1 + new2)
        for i in new1 + new2:
            c.witnesses[i]["pending"] = False
        late = [RemoteWitness(u, admin_token=c.token) for u in c.urls(new1)]
        fresh = [RemoteWitness(u, admin_token=c.token) for u in c.urls(new2)]
        everyone = [a, b, third, z, *late, *fresh, *committee]

        def charter(members, successor=None):
            chain = net.registry.chain(S)
            cur = chain[-1]["body"]
            return chain, charter_body(cur["name"], cur["version"] + 1, [w.pk for w in members],
                                       charter_hash(cur), successor)

        def publish(chain, body, sigs):
            chain = chain + [{"body": body, "sigs": sigs}]
            net.registry.add_chain(S, chain)
            for w in everyone:
                w.gossip({"charters": {S: chain}})

        chain, nxt = charter(late, successor_clause([m.pk for m in committee], dead_man))
        sigs, snapshots = {}, []
        for w in (a, b, third):
            sigs[w.pk], snapshot = w.freeze(nxt)
            snapshots.append(snapshot)
        sa, sb, sc = snapshots
        # version 0 names a committee, so its signatures are what make the rotation
        publish(chain, nxt, {m.pk: m.succeed(nxt, sigs)[0] for m in committee[:3]})
        for m in committee[:3]:
            m.enter(S, 1, [sb, sc, {}])                       # this quorum of v0 carries B only
        acks = [m.mirror_bind(dict(req_t, version=1)) for m in committee[:3]]
        wait_until(time.time() + dead_man + 1.5, "the dead-man time")
        chain, nxt = charter(fresh)
        sigs, snapshots = {}, []
        for m in committee[:3]:
            sigs[m.pk], snapshot = m.succeed(nxt)
            snapshots.append(snapshot)
        publish(chain, nxt, sigs)
        for w in fresh:
            w.adopt(S, 2, snapshots)
        bare = {"kind": "expired", "version": 2, "gen": 0, "tid": tid_a, "expires": req_a["unlock"]["expires"],
                "sigs": {w.pk: w.unheld(dict(req_a, version=2))["sig"] for w in fresh}, "standby": {}}
        cert = dict(bare, stored=True, sigs={w.pk: w.receipt(sigil, bare)["sig"] for w in fresh})
        for w in fresh:
            w.expire(sigil, cert)

        for i, w in enumerate(late):
            handed = [sc] if old <= i < old + faulty else [sa, sc, {}, {sigil: [cert]}]
            w.adopt(S, 1, handed)
            if handed != [sc] and i >= old:
                self.assertEqual(w.status(sigil)["tid"], tid_a, "a later version's certificate dropped A")
        # A standby member of v1 that enters only now keeps A as well: it will not certify it.
        committee[3].enter(S, 1, [sa, sc, {}, {sigil: [cert]}])
        with self.assertRaisesRegex(Rejected, "holds the binding"):
            committee[3].unheld(dict(req_a, version=1))
        voted = 0
        for w in late:
            try:
                w.spend(dict(req_t, mirror=acks))
                voted += 1
            except Rejected:
                pass
        return voted

    def test_rust_daemons(self):
        self.assertEqual(self.run_late(*[["rust"] * 4] * 4), 0)

    def test_python_daemons(self):
        self.assertEqual(self.run_late(*[["python"] * 4] * 4), 0)

    def test_mixed_daemons(self):
        other = ["python", "rust", "python", "rust"]
        self.assertEqual(self.run_late(MIXED, other, MIXED, other), 0)
        self.doCleanups()
        self.setUp()
        self.assertEqual(self.run_late(other, MIXED, other, MIXED), 0)


@unittest.skipUnless(os.environ.get("SIGIL_OLD_WITNESS_BIN"),
                     "set SIGIL_OLD_WITNESS_BIN to a Rust witness built before certificate versions "
                     "(commit 5972adc)")
class AHomeFromBeforeCertificateVersions(Superseded):
    test_rust_daemons = test_python_daemons = test_mixed_daemons = None

    def test_one_older_member_beside_one_faulty_is_not_enough(self):
        self.assertEqual(self.run_late(*[["rust"] * 4] * 4, old=1, faulty=1), 2)   # a seal takes three

    def test_two_older_members_beside_one_faulty_seal_a_dead_payment(self):
        self.assertEqual(self.run_late(*[["rust"] * 4] * 4, old=2, faulty=1), 3)

    def test_they_are_reported(self):
        S, _ix = self.c.constellation("old", ["rust_old"] * 2 + ["rust", "python"])
        report = home_report(self.net({S: self.c.urls(_ix)}), S)
        row = report["protections"]["certificate-versions"]
        self.assertEqual((row["lacking_members"], row["exposed"]), (2, True))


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

    def run_one_seal(self, v0: list, v1: list, v2: list, *, stored_first: bool):
        """v0 = {a, b, c, z}, v1 = {d, e, g, h}, v2 = four new members; z and h stand for the faulty key (a
        daemon adopts once, so a member of v0 cannot serve v1). The hand-overs are made by hand, so that g
        adopts v1 after the certificate reached c."""
        c = self.c
        S, old, _ks, net, alice, sigil, tid_a, req_a = self.home(v0, [])
        alice.pledged.pop(sigil, None)                        # a hostile owner keeps no pledge
        bob = Wallet("bob", net, S)
        a, b, third, z = [RemoteWitness(u, admin_token=c.token) for u in c.urls(old)]
        new1, new2 = c.add_members(S, v1, c.admin()), c.add_members(S, v2, c.admin())
        c.start_all(new1 + new2)
        for i in new1 + new2:
            c.witnesses[i]["pending"] = False
        d, e, g, h = [RemoteWitness(u, admin_token=c.token) for u in c.urls(new1)]
        fresh = [RemoteWitness(u, admin_token=c.token) for u in c.urls(new2)]
        everyone = [a, b, third, z, d, e, g, h, *fresh]
        cert = {"kind": "expired", "version": 0, "gen": 0, "tid": tid_a, "expires": req_a["unlock"]["expires"],
                "sigs": {w.pk: w.unheld(dict(req_a, version=0))["sig"] for w in (a, b, third, z)}, "standby": {}}

        def rotate(signers, members):
            chain = net.registry.chain(S)
            cur = chain[-1]["body"]
            nxt = charter_body(cur["name"], cur["version"] + 1, [w.pk for w in members], charter_hash(cur))
            sigs, snapshots = {}, []
            for w in signers:
                sigs[w.pk], snapshot = w.freeze(nxt)
                snapshots.append(snapshot)
            chain = chain + [{"body": nxt, "sigs": sigs}]
            net.registry.add_chain(S, chain)
            for w in everyone:
                w.gossip({"charters": {S: chain}})
            return nxt["version"], snapshots

        poison = {sigil: [{"kind": "bind", "gen": 0,
                           "auth": {k: req_a[k] for k in ("home", "lock", "salt", "unlock", "header")}}]}
        first, (sa, sb, _) = rotate((a, b, z), (d, e, g, h))
        for w in (d, e, h):
            w.adopt(S, first, [sa, sb, poison])
        if stored_first:
            third.expire(sigil, cert)
        seal = model.seal_from_votes([w.spend(req_a) for w in (d, e, h)])
        self.assertTrue(verify_seal(seal, net.registry), "A was not sealed in v1")
        if not stored_first:
            third.expire(sigil, cert)
        _, sc = third.freeze(net.registry.charter(S, first))
        g.adopt(S, first, [sa, sc, poison])
        second, (sd, sg, _) = rotate((d, g, h), fresh)
        for w in fresh:
            w.adopt(S, second, [sd, sg])
            self.assertEqual(w.status(sigil)["tid"], tid_a, "the sealed binding was lost in the hand-over")
        # The second payment of the coin, signed only now (a live authorisation).
        net.urls[S] = c.urls(new2)
        alice._bound_elsewhere = lambda *x: False
        (held,) = [h for h in alice.holdings.values() if h["sigil"] == sigil]
        header, body, _tid = alice.prepare(*alice.payment_outputs(held["parcel"]["asset"], 10, bob.address()))
        unlocks = alice.authorise(header, body)
        req_b = dict(req_a, header=header, unlock=unlocks[sigil])
        votes = []
        for w in fresh:
            try:
                votes.append(w.spend(req_b))
            except Rejected:
                pass
        self.assertEqual(votes, [], "a second spend of one coin was voted")

    def run_bare_certificate(self, kind: str, new_kind: str):
        """The certificate reached every member but never in its final form: nothing is dropped, and every
        member that inherits the binding votes nothing."""
        c = self.c
        S, old, _ks, net, alice, sigil, tid, req = self.home([kind] * 4, [])
        members = [RemoteWitness(u) for u in c.urls(old)]
        cert = {"kind": "expired", "version": 0, "gen": 0, "tid": tid, "expires": alice.pledged[sigil][2],
                "sigs": {w.pk: w.unheld(dict(req, version=0))["sig"] for w in members}, "standby": {}}
        receipts = {w.pk: w.receipt(sigil, cert)["sig"] for w in members}
        self.assertIsNotNone(release_cert_key(sigil, dict(cert, stored=True, sigs=receipts), S, net.registry))
        with self.assertRaisesRegex(Rejected, "invalid release certificate"):
            members[0].expire(sigil, dict(cert, stored=True))         # statements are not receipts
        new = c.add_members(S, [new_kind], c.admin())
        c.start_all(new)
        for i in new:
            c.witnesses[i]["pending"] = False
        entry = {"kind": "bind", "gen": 0, "auth": {k: req[k] for k in ("home", "lock", "salt", "unlock", "header")}}
        faulty = c.urls(old)[3]

        def lying(original):
            def call(remote, *args, **kw):
                sig, snapshot = original(remote, *args, **kw)
                if remote.url == faulty:
                    snapshot = dict(snapshot, **{sigil: snapshot.get(sigil, []) + [entry]})
                return sig, snapshot
            return call

        with mock.patch.object(RemoteWitness, "freeze", lying(RemoteWitness.freeze)):
            net.rotate(S, c.urls(new), c.token)
        member = RemoteWitness(c.urls(new)[0])
        self.assertEqual(member.status(sigil)["tid"], tid)
        with self.assertRaisesRegex(Rejected, "released by a certificate"):
            member.spend(req)

    def again(self):
        self.doCleanups()
        self.setUp()

    def test_one_seal_with_rust_daemons(self):
        self.run_one_seal(["rust"] * 4, ["rust"] * 4, ["rust"] * 4, stored_first=False)

    def test_one_seal_with_python_daemons(self):
        self.run_one_seal(["python"] * 4, ["python"] * 4, ["python"] * 4, stored_first=False)

    def test_one_seal_in_mixed_homes(self):
        self.run_one_seal(MIXED, ["rust", "python", "rust", "python"], MIXED, stored_first=False)
        self.again()
        self.run_one_seal(MIXED, ["python", "rust", "python", "rust"], MIXED, stored_first=True)

    def test_a_bare_certificate_is_carried_and_vetoed_on(self):
        self.run_bare_certificate("rust", "python")
        self.again()
        self.run_bare_certificate("python", "rust")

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


@unittest.skipUnless(os.environ.get("SIGIL_OLD_WITNESS_BIN"),
                     "set SIGIL_OLD_WITNESS_BIN to a Rust witness built before storage receipts (commit 2a7a2d8)")
class AHomeOfDaemonsWithoutReceipts(Case):
    def test_it_releases_with_the_bare_certificate(self):
        _s, idx, *_, alice, sigil, _tid, req = self.home(["rust_old"] * 4, [], "rust_old", old=4)
        old = RemoteWitness(self.c.urls(idx)[0])
        old.unheld(dict(req, version=0))                  # this build has certificates ...
        with self.assertRaises(Unsupported):
            old.receipt(sigil, {})                        # ... and no receipts
        self.assertTrue(alice.unpledge_if_unbound(sigil))

    def test_one_of_them_holds_the_pledge(self):
        *_, alice, sigil, _tid, _req = self.home(["rust"] * 4, [], "rust_old", old=1)
        self.assertFalse(alice.unpledge_if_unbound(sigil))

    def test_they_are_reported_and_the_wallet_warns(self):
        """``release-receipts`` in ``/v0/info`` and ``check-home``; a release on a bare certificate is said."""
        S, idx, _ks, net, alice, sigil, _tid, _req = self.home(["rust_old"] * 4, [], "rust_old", old=4)
        # Commit 2a7a2d8 predates most feature names: it announces neither release protection, although it
        # does store certificates (the report errs towards "lacks"; the wallet asks the calls themselves).
        for url in self.c.urls(idx):
            self.assertEqual(RemoteWitness(url).features, ["checkpoint", "evidence"])
        report = home_report(net, S)
        self.assertTrue(report["protections"]["release-receipts"]["exposed"])
        self.assertTrue(all("release-receipts" in m["missing"] for m in report["members"]))
        with self.assertLogs("sigil.wallet", "WARNING"):
            self.assertTrue(alice.unpledge_if_unbound(sigil))
        self.assertIn("no final release certificate", alice.release_warnings[S])

    def test_one_of_them_among_current_ones_is_reported(self):
        S, _idx, _ks, net, _alice, _sigil, _tid, _req = self.home(["rust", "python", "rust", "python"], [],
                                                                  "rust_old", old=1)
        report = home_report(net, S)
        row = report["protections"]["release-receipts"]
        self.assertEqual((row["lacking_members"], row["blocks_release"], row["exposed"], report["exposed"]),
                         (1, True, False, False))
        self.assertEqual(sum(not m["missing"] for m in report["members"]), 3)   # current Rust and Python announce it


if __name__ == "__main__":
    unittest.main()
