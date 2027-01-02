"""A released pledge stays released across a succession, against real daemons (SPEC §5.5, MIRROR).

The owner signs a payment that reaches nobody, it expires, the wallet releases the pledge (SPEC §4 rule 3), and
someone then pushes the expired authorisation to the standby members. A standby member stores a new binding
only while the authorisation is live (or on a seal of exactly that binding), so the successor never learns of
it. Run once with every daemon in Rust and once in Python, then on a mixed home.
"""

import signal

from sigil import model
from sigil.server import RemoteStandby, RotationIncomplete
from sigil.wallet import SealFailed, Wallet, mirror_acks, request_seal
from sigil.witness import Rejected
from tests.integration.harness import MIXED, IntegrationCase, poll, wait_until

DEAD_MAN = 3
TTL = 3          # the authorisation's life, seconds
SKEW = 1         # the wallet's margin: every daemon shares this machine's clock


class ReleasedReplayDaemons(IntegrationCase):
    def committee_home(self, kinds: list, committee: list):
        c = self.c
        S, old = c.constellation("heir", kinds, committee=committee, dead_man=DEAD_MAN, start=False)
        c.start_all(old)
        ks = c.indices(S, role="standby")
        for i in ks:
            c.witnesses[i]["args"] += ["--members", *c.urls(old), "--probe-every", "0.5"]
        c.start_all(ks)
        self.committee = c.urls(ks)
        return S, old, self.net({S: c.urls(old)}, committees={S: self.committee})

    def run_case(self, kinds: list, committee: list):
        c = self.c
        S, old, net = self.committee_home(kinds, committee)
        alice = Wallet("alice", net, S, pledge_ttl=TTL, max_skew=SKEW)
        bob = Wallet("bob", net, S)
        usd = alice.issue("USD", 100)
        sigil = next(h["sigil"] for h in alice.holdings.values())
        # Signed, and seen by nobody.
        header, body, tid = alice.prepare(*alice.payment_outputs(usd, 10, bob.address()))
        unlocks = alice.authorise(header, body)
        p = alice.dossier.output(body["inputs"][0])
        req = {"sigil": sigil, "header": header, "home": S, "lock": p["lock"], "salt": p["salt"],
               "unlock": unlocks[sigil]}
        wait_until(unlocks[sigil]["expires"] + SKEW + 1.5, "the authorisation to expire")
        self.assertEqual(alice.release_expired_pledges(), [sigil])          # the real release path

        # Anyone who kept the request pushes it to the standby members.
        mreq = dict({k: req[k] for k in ("sigil", "header", "home", "lock", "salt", "unlock")}, version=0)
        for u in self.committee:
            with self.assertRaisesRegex(Rejected, "authorisation expired", msg=u):
                RemoteStandby(u).mirror_bind(mreq)
            self.assertEqual(RemoteStandby(u).status(sigil)["bindings"], [], u)
        self.assertEqual(mirror_acks(net, req), [])

        # The home dies and its committee takes over: the successor knows nothing of the payment.
        for i in old:
            c.kill(i, signal.SIGKILL)
        new = c.add_members(S, kinds, c.admin())
        c.start_all(new)
        for i in new:
            c.witnesses[i]["pending"] = False

        def takeover():
            if not all(RemoteStandby(u).info()["dead"] for u in self.committee):
                return None
            try:
                return net.succeed(S, c.urls(new), c.token)
            except RotationIncomplete:
                raise
            except RuntimeError:
                return None
        self.assertEqual(poll(takeover, timeout=DEAD_MAN + 30, interval=0.5, what="the takeover"), 1)
        for w in net.witnesses(S):
            self.assertIsNone(w.status(sigil)["tid"], w.url)
        with self.assertRaises(SealFailed):
            request_seal(net, req)
        for w in net.witnesses(S):
            self.assertNotIn(tid, {v["tid"] for v in w.status(sigil)["votes"]}, w.url)
        # The coin is the owner's again.
        alice.pay(bob, usd, 10)
        self.assertEqual(bob.balance(usd), 10)
        self.assertNotIn(model.seal_key(sigil, tid), alice.dossier.seals)

    def heal_case(self, late_standby: str):
        """The other side of the rule: a payment sealed with a quorum while one member and one standby member
        were away is healed after expiry. That member binds on the seal (SPEC §5.1 step 4a) and needs acks to
        vote, so the standby member that never stored the binding takes it on the same seal."""
        c = self.c
        kinds = ["python", "rust", "rust", "python"]
        S, old, net = self.committee_home(MIXED, kinds)
        alice = Wallet("alice", net, S, pledge_ttl=TTL)
        bob = Wallet("bob", net, S)
        usd = alice.issue("USD", 100)
        sigil = next(h["sigil"] for h in alice.holdings.values())
        ks = c.indices(S, role="standby")
        late = ks[kinds.index(late_standby)]
        away = old[2]
        c.kill(late, signal.SIGKILL)
        c.kill(away, signal.SIGKILL)
        header, body, tid = alice.prepare(*alice.payment_outputs(usd, 10, bob.address()))
        unlocks = alice.authorise(header, body)
        (seal,) = alice.seal(header, body, unlocks)
        for i in (late, away):
            c.start(i)
            c.wait_ready(i)
        wait_until(unlocks[sigil]["expires"] + 1.5, "the authorisation to expire")
        net = self.net({S: c.urls(old)}, committees={S: c.urls(ks)})
        p = alice.dossier.output(body["inputs"][0])
        req = {"sigil": sigil, "header": header, "home": S, "lock": p["lock"], "salt": p["salt"],
               "unlock": unlocks[sigil]}
        # Another standby member goes: a quorum of acks now needs the one that missed the binding.
        c.kill(next(i for i in ks if i != late), signal.SIGKILL)
        url = c.urls([late])[0]
        mreq = dict(req, version=0)
        with self.assertRaisesRegex(Rejected, "authorisation expired"):
            RemoteStandby(url).mirror_bind(mreq)
        with self.assertRaisesRegex(Rejected, "authorisation expired"):
            RemoteStandby(url).mirror_bind(dict(mreq, seal=dict(seal, votes=seal["votes"][:2])))
        self.assertEqual(len(mirror_acks(net, req)), 2)                     # without the seal: no quorum
        fresh = request_seal(net, dict(req, seal=seal))
        self.assertIn(c.expected_pk(away), {v["witness"] for v in fresh["votes"]})
        self.assertIn([0, tid], RemoteStandby(url).status(sigil)["bindings"])

    def test_a_late_python_standby_takes_the_binding_on_the_seal(self):
        self.heal_case("python")

    def test_a_late_rust_standby_takes_the_binding_on_the_seal(self):
        self.heal_case("rust")

    def test_rust_daemons(self):
        self.run_case(["rust"] * 4, ["rust"] * 4)

    def test_python_daemons(self):
        self.run_case(["python"] * 4, ["python"] * 4)

    def test_mixed_daemons(self):
        self.run_case(MIXED, ["python", "rust", "rust", "python"])
