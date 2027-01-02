"""Late bind on the evidence of a seal (SPEC §5.1 step 4a) against real daemons: a mixed home of two Rust and
two Python witnesses, a payment sealed with exactly a quorum while one member restarts, the authorisation
expiring, a conviction of one of the voters, and a payee that then gets the payment.

The member that was away is a Rust daemon in one test and a Python daemon in the other, so both implementations
bind on the expired authorisation (when the request carries the seal) and refuse it (when it does not, or when the
seal is not a seal of exactly that transition), and both give the same answers.
"""

import signal

from sigil import model
from sigil.proofs import verify_seal
from sigil.wallet import Wallet
from sigil.witness import Rejected
from sigil.witnessd import load_key
from tests.integration.harness import MIXED, IntegrationCase, wait_until

TTL = 3          # the authorisation's life, seconds


class LateBindDaemons(IntegrationCase):
    def run_case(self, away: int, convict: int):
        c = self.c
        X, xi = c.constellation("orion", MIXED)
        directory = c.directory()
        net = self.net(directory)
        alice = Wallet("alice", net, X, pledge_ttl=TTL)
        bob = Wallet("bob", net, X)
        usd = alice.issue("USD", 100)
        sigil = next(h["sigil"] for h in alice.holdings.values())
        # One member restarts during the payment: the seal is the other three, exactly a quorum.
        c.kill(xi[away], signal.SIGKILL)
        refs, outs = alice.payment_outputs(usd, 10, bob.address())
        header, body, tid = alice.prepare(refs, outs)
        unlocks = alice.authorise(header, body)
        expires = unlocks[sigil]["expires"]
        (seal,) = alice.seal(header, body, unlocks)
        alice.finalise(header, body, unlocks)
        self.assertEqual(len(seal["votes"]), 3)
        self.assertNotIn(c.expected_pk(xi[away]), {v["witness"] for v in seal["votes"]})
        c.start(xi[away])
        c.wait_ready(xi[away])
        wait_until(expires + 3, "the authorisation to expire")

        # The member that was away cannot bind on the authorisation alone (SPEC §5.1 step 4) ...
        member = net.witnesses(X)[away]
        tx = alice.dossier.transitions[tid]
        parcel = alice.dossier.output(tx["body"]["inputs"][0])
        req = {"sigil": sigil, "header": header, "home": X, "lock": parcel["lock"], "salt": parcel["salt"],
               "unlock": unlocks[sigil]}
        with self.assertRaisesRegex(Rejected, "authorisation expired"):
            member.spend(req)
        # ... nor on a seal that is short, or of another transition, ...
        short = dict(seal, votes=seal["votes"][:2])
        with self.assertRaisesRegex(Rejected, "authorisation expired"):
            member.spend(dict(req, seal=short))
        with self.assertRaisesRegex(Rejected, "authorisation expired"):
            member.spend(dict(req, seal=dict(seal, tid="ab" * 32)))
        self.assertIsNone(member.status(sigil).get("tid"))

        # ... and Bob learns that one of the voters equivocated: the seal no longer has a quorum for him.
        voter = c.expected_pk(xi[convict])
        self.assertIn(voter, {v["witness"] for v in seal["votes"]})
        mine = next(v for v in model.votes_of_seal(seal) if v["witness"] == voter)
        kp = load_key(c.witnesses[xi[convict]]["key"])
        other = {k: mine[k] for k in ("constellation", "version", "witness", "sigil", "gen", "time")}
        other["tid"] = "cd" * 32
        other["sig"] = kp.sign("vote", model.vote_payload(other))
        self.assertTrue(bob.add_proof({"a": mine, "b": other}))
        self.assertIn(voter, bob.policy.convicted)

        # The payment is accepted: the seal is the evidence, the member binds and votes, the fresh seal has a quorum
        # of members Bob does not discount.
        bob.receive(alice.dossier.ancestry([tid]), [model.ref(tid, 0)])
        self.assertEqual(bob.balance(usd), 10)
        fresh = bob.dossier.seals[model.seal_key(sigil, tid)]
        self.assertTrue(verify_seal(fresh, net.registry, bob.policy.convicted))
        self.assertIn(c.expected_pk(xi[away]), {v["witness"] for v in fresh["votes"]})
        self.assertEqual(member.status(sigil)["tid"], tid)
        # The same request again returns the same vote; another transition at that generation is a conflict.
        self.assertEqual(member.spend(dict(req, seal=seal))["witness"], c.expected_pk(xi[away]))
        # The late bind is durable like any other (the same write, before the vote leaves): a SIGKILL right after
        # it loses neither the binding nor the vote, and the restarted member gives the same vote again.
        vote = member.spend(dict(req, seal=seal))
        c.restart(xi[away], signal.SIGKILL)
        again = self.net(directory).witnesses(X)[away]
        self.assertEqual(again.status(sigil)["tid"], tid)
        self.assertIn(vote["sig"], {v["sig"] for v in again.status(sigil)["votes"]})
        self.assertEqual(again.spend(dict(req, seal=seal)), vote)
        # Alice's own wallet and the home agree.
        self.check_invariants({"alice": alice, "bob": bob}, headers=[header])

    def test_a_rust_member_that_was_away_binds_on_the_seal(self):
        self.run_case(away=2, convict=0)

    def test_a_python_member_that_was_away_binds_on_the_seal(self):
        self.run_case(away=3, convict=1)
