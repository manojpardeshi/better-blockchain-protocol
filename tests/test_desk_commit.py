"""A payment commits to the blinded values of its orders (docs/design/PAID_STAMPS.md 15.5).

Red team: an attacker who sees a buyer's purchase on a plain-http wire sends the same payment to the desk first,
with blinded values of its own, to be signed stamps that the buyer paid for. The payment's memo commits to every
order's blinded values, so the desk refuses it; the buyer's own purchase still goes through.
"""

import unittest
from unittest import mock

from sigil.desk import ORDERS_MEMO, REFUND_MARK, Refused
from sigil.encoding import digest
from sigil.stampdesk_client import DeskClient, buy_stamps
from tests.desk_support import DeskWorld, MultiDeskWorld, blinded_batch, unblind_all


def hexes(blinded):
    return [format(b, "x") for b in blinded]


class FrontRun(unittest.TestCase):
    def test_a_purchase_seen_on_the_wire_cannot_be_sold_again_with_other_values(self):
        w = MultiDeskWorld(self, 2)
        bob = w.buyer()
        seen, refused = {}, []
        real = DeskClient.call

        def call(client, method, body):
            if method == "purchase":
                i = [w.advert(k)["url"] for k in range(2)].index(client.url)
                _s, _r, mine = blinded_batch(w.witnesses[i].stamps.public, len(body["blinded"]))
                for tamper in ({}, {"commitments": body["commitments"]},
                               {"commitments": list(reversed(body["commitments"]))},
                               {"commitments": [digest("desk-blinded", hexes(mine))] * len(body["commitments"])}):
                    with self.assertRaises(Refused) as e:   # the attacker is first
                        w.desks[i].purchase(body["purchase_id"], body["payment"], hexes(mine), **tamper)
                    refused.append(str(e.exception))
                seen[i] = body
            return real(client, method, body)
        with mock.patch.object(DeskClient, "call", call):
            out = buy_stamps(bob, lambda: None, w.S, 2)
        self.assertEqual(out["errors"], [])
        self.assertEqual(len(refused), 8)
        self.assertTrue(all("commits to other blinded values" in r for r in refused), refused)
        self.assertEqual([len(bob.stamps[x.pk]) for x in w.witnesses], [2, 2])
        # the memo is what binds it, and it names every order of the transition, in output order
        for i, body in seen.items():
            tx = body["payment"]["dossier"]["transitions"][body["payment"]["refs"][0]["tx"]]
            self.assertEqual(tx["body"]["memo"], ORDERS_MEMO + digest("desk-orders", body["commitments"]))
            # one blinded digest per output, then (PAID_STAMPS 15.6) a separator and one refund key digest per output
            self.assertEqual(len(body["commitments"]), 5)
            self.assertEqual(body["commitments"][body["payment"]["refs"][0]["i"]],
                             digest("desk-blinded", body["blinded"]))
            self.assertEqual(body["commitments"][2], REFUND_MARK)

    def test_a_payment_without_the_memo_is_still_accepted_as_before(self):
        """A buyer from before this change cannot be protected, and is not refused."""
        w = DeskWorld(self)
        q, payment, serials, rs, blinded, reply = w.buy(2)
        self.assertEqual(len(unblind_all(w.public, serials, rs, reply["signatures"])), 2)


if __name__ == "__main__":
    unittest.main()
