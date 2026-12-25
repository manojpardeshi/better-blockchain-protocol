"""A seal one vote short is topped up on a home with a successor committee, against real daemons (SPEC §5.5).

A member of such a home creates a vote only with mirror acks, so ``Wallet.top_up_seals`` must collect them as
sealing does; it once sent the stored request without them and every member that missed a seal refused it. A
mixed home of Rust and Python witnesses and standby members: the member that was away is a Rust daemon in one
test and a Python daemon in the other. Both refuse the request without acks and vote on the topped-up one.
"""

import signal

from sigil import model
from sigil.proofs import verify_seal
from sigil.wallet import Wallet
from sigil.witness import Rejected
from tests.integration.harness import MIXED, IntegrationCase

COMMITTEE = ["python", "rust", "python", "rust"]


class TopUpDaemons(IntegrationCase):
    def run_case(self, away: int):
        c = self.c
        X, xi = c.constellation("orion", MIXED, committee=COMMITTEE, dead_man=600)
        ks = c.indices(X, role="standby")
        c.start_all(ks)
        net = self.net(c.directory(), committees={X: c.urls(ks)})
        alice = Wallet("alice", net, X)
        bob = Wallet("bob", net, X)
        usd = alice.issue("USD", 100)
        sigil = next(h["sigil"] for h in alice.holdings.values())
        c.kill(xi[away], signal.SIGKILL)                      # restarting during the payment
        tid = alice.transact(*alice.payment_outputs(usd, 10, bob.address()))
        key = model.seal_key(sigil, tid)
        self.assertEqual(len(alice.dossier.seals[key]["votes"]), 3)
        c.start(xi[away])
        c.wait_ready(xi[away])

        member = net.witnesses(X)[away]
        (req,) = alice._thin_seals.values()
        with self.assertRaisesRegex(Rejected, "needs mirror acks"):
            member.spend(req)
        self.assertEqual(member.status(sigil)["votes"], [])

        self.assertEqual(alice.top_up_seals(), 1)
        seal = alice.dossier.seals[key]
        self.assertEqual({v["witness"] for v in seal["votes"]}, {c.expected_pk(i) for i in xi})
        self.assertTrue(verify_seal(seal, net.registry))
        self.assertEqual(member.status(sigil)["tid"], tid)
        bob.receive(alice.dossier.ancestry([tid]), [model.ref(tid, 0)])
        self.assertEqual(bob.balance(usd), 10)

    def test_a_rust_member_that_was_away_is_topped_up(self):
        self.run_case(away=2)

    def test_a_python_member_that_was_away_is_topped_up(self):
        self.run_case(away=3)
