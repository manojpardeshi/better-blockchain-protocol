"""A STANDBY that arrives after the pledge expired, against real daemons (SPEC §4 rule 3, §5.5).

One member of version 0 votes the owner's payment and is left out of the rotation whose snapshots version 1
adopts. The new standby member misses the install (``RotationIncomplete``); the operator later collects the
handover again, this time from a quorum that includes that member. Until the standby member stands by version 1
the wallet releases nothing, and from then on the standby member shows the binding, so the payment is never
reported failed. Only the holder of a standby member's admin token can send STANDBY at all.
"""

from unittest import mock

from sigil.server import RemoteStandby, RemoteWitness, RotationIncomplete
from sigil.wallet import SealFailed, Wallet
from sigil.witness import Rejected
from tests.integration.harness import MIXED, IntegrationCase, wait_until

DEAD_MAN = 600
TTL = 4
SKEW = 1


class LateStandbyDaemons(IntegrationCase):
    def run_case(self, old_kinds: list, new_kind: str, standby_kind: str):
        c = self.c
        S, old = c.constellation("late", old_kinds)
        new = c.add_members(S, [new_kind], c.admin())
        ks = c.add_standbys(S, [standby_kind], c.admin())
        c.start_all(new + ks)
        for i in new:
            c.witnesses[i]["pending"] = False
        net = self.net({S: c.urls(old)})
        alice = Wallet("alice", net, S, pledge_ttl=TTL, max_skew=SKEW)
        bob = Wallet("bob", net, S)
        usd = alice.issue("USD", 100)
        sigil = next(h["sigil"] for h in alice.holdings.values())
        first, rest = old[0], old[1:]
        for i in rest:                                   # the payment reaches one member alone
            c.kill(i)
        with self.assertRaises(SealFailed):
            alice.pay(bob, usd, 10)
        expires = alice.pledged[sigil][2]
        tid = alice.pledged[sigil][1]
        for i in rest:
            c.start(i)
            c.wait_ready(i)
        c.kill(first)                                    # ... and that one misses the handover
        standby_url = c.urls(ks)[0]
        with mock.patch.object(RemoteStandby, "enter", side_effect=Rejected("standby member unreachable")):
            with self.assertRaises(RotationIncomplete) as e:
                net.rotate(S, c.urls(new), c.token, committee_urls=c.urls(ks), dead_man=DEAD_MAN)
        self.assertEqual(e.exception.pending, [standby_url])
        net.refresh_charters(S)
        wait_until(expires + SKEW + 1.5, "the authorisation to expire")
        # The standby member has not entered standby: it answers nothing, and the pledge stays.
        with self.assertRaisesRegex(Rejected, "not standing by"):
            RemoteStandby(standby_url).status(sigil)
        self.assertFalse(alice.unpledge_if_unbound(sigil))
        self.assertIn(sigil, alice.pledged)

        # The operator collects the handover again, from a quorum that has the excluded member in it.
        c.start(first)
        c.wait_ready(first)
        nxt = net.registry.latest(S)
        snaps = [RemoteWitness(u, admin_token=c.token).freeze(nxt, [])[1] for u in c.urls(old[:3])]
        for bad in (None, "not-the-token"):
            with self.assertRaisesRegex(Rejected, "admin token"):
                RemoteStandby(standby_url, admin_token=bad).enter(S, 1, snaps)
        RemoteStandby(standby_url, admin_token=c.token).enter(S, 1, snaps)
        self.assertIn([0, tid], RemoteStandby(standby_url).status(sigil)["bindings"])
        self.assertFalse(alice.unpledge_if_unbound(sigil))
        self.assertIn(sigil, alice.pledged)

    def test_rust_daemons(self):
        self.run_case(["rust"] * 4, "rust", "rust")

    def test_python_daemons(self):
        self.run_case(["python"] * 4, "python", "python")

    def test_mixed_daemons(self):
        self.run_case(MIXED, "python", "rust")
        self.doCleanups()
        self.setUp()
        self.run_case(MIXED, "rust", "python")
