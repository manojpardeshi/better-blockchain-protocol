"""A Byzantine member's late vote freezes a coin (chaos ``--bonds`` seed 1 ``final-payment-failed``).

The chaos ``delayed_expiry`` scenario holds a payment's requests in flight past their expiry and
delivers them right after the payer released the pledge (SPEC §4 rule 3). Honest members refuse (the
authorisation expired); a Byzantine member that votes for anything (``equivocate``) answers, and its
STATUS then shows a vote for the abandoned transition. The wallet's own check before it authorises
that coin again (``_bound_elsewhere``) refuses on that single report, for good: "refusing to equivocate:
sigil is already bound to another transition". Safe (a lone vote can never make a seal) but a
liveness cost of one faulty member. Seen in the kept runs: the faulty member's vote is the only trace
of the abandoned transition, and every such run had a ``delayed_expiry:ValueError``. It does not
involve ``Wallet.top_up_seals`` (no request is sent for a released pledge), and the control runs on the
code before it also show ``delayed_expiry:ValueError``. This pins the behaviour; it is not a fix.
"""

import unittest

from sigil import Network, Wallet, model
from tests.adversary import Equivocator


class LateVote(unittest.TestCase):
    def test_a_late_vote_of_one_byzantine_member_makes_the_wallet_refuse_the_coin(self):
        net = Network()
        X = net.create_constellation("x", 4, byzantine={0: Equivocator})
        byz = net.all_witnesses(X)[0]
        alice, bob = Wallet("alice", net, X), Wallet("bob", net, X)
        usd = alice.issue("USD", 100)
        sigil = next(h["sigil"] for h in alice.holdings.values())
        refs, outs = alice.payment_outputs(usd, 10, bob.address())
        header, body, _ = alice.prepare(refs, outs)
        unlocks = alice.authorise(header, body)                    # the requests are held in flight
        net.clock.advance(10_000)
        self.assertTrue(alice.unpledge_if_unbound(sigil))          # nobody holds anything: released
        req = {"sigil": sigil, "header": header, "home": X, "unlock": unlocks[sigil],
               **{k: alice.dossier.output(refs[0])[k] for k in ("lock", "salt")}}
        for m in net.all_witnesses(X):                             # the held requests are delivered
            try:
                m.spend(req)
            except Exception:  # noqa: BLE001
                pass                                               # honest members: authorisation expired
        self.assertEqual(byz.status(sigil)["votes"][0]["tid"], model.transition_id(header))
        self.assertEqual([m.status(sigil)["tid"] for m in net.all_witnesses(X)[1:]], [None] * 3)
        with self.assertRaisesRegex(ValueError, "already bound to another transition"):
            alice.authorise(*alice.prepare(*alice.payment_outputs(usd, 5, bob.address()))[:2])


if __name__ == "__main__":
    unittest.main()
