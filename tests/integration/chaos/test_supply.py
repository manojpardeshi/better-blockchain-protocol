"""S3 (supply conserved) when a swap is complete at the witnesses but only one party finalised it.

Chaos ``--tls`` seed 2 reported ``S3-inflation`` (held 1017 of a supply of 1000). The kept wallets showed it
was an accounting artefact of the already-known ``known:swap-unfinishable`` finding: a four-input swap was
sealed in full (every input, at 3 or 4 of 4 members), two parties finalised it and spent its outputs, and the
third party's wallet kept its 957-unit input as a holding, pledged to the swap and still ``pending``, while
the witnesses' ledger had consumed it. The wallets' holdings summed to 957 stale + 60 others = 1017; the
ledger's unspent outputs summed to exactly 1000 (60 held, 940 owed to the wallet that never finalised).

``ChaosRun.supply_view`` accounts for that case and nothing else. These tests build it for real, with the same
shape (a swap sealed in full, one party finalises and pays on, the other never does), and show what the check
must still catch: a wallet that credits a coin it was never paid.
"""

import unittest
import warnings
from collections import Counter

from sigil import Network, Wallet, model
from tests.integration.chaos.run import ChaosRun


def completed(wallets):
    """What the harness reads from the observer: the sigils the witnesses consumed, and the transitions done."""
    sealed = {(s["sigil"], s["gen"], s["tid"]) for w in wallets.values() for s in w.dossier.seals.values()}
    headers = {}
    for w in wallets.values():
        for tid, tx in w.dossier.transitions.items():
            headers[tid] = tx["header"]
    done, consumed = set(), {}
    for t, h in headers.items():
        if h.get("inputs") and all((s, g, t) in sealed for s, g in h["inputs"]):
            done.add(t)
            consumed.update({s: t for s, _g in h["inputs"]})
    return consumed, done


class Scene:
    def __init__(self):
        warnings.simplefilter("ignore")
        self.net = Network()
        self.X = self.net.create_constellation("x", 4)
        self.Y = self.net.create_constellation("y", 4)
        self.alice, self.bob = Wallet("alice", self.net, self.X), Wallet("bob", self.net, self.Y)
        self.carol = Wallet("carol", self.net, self.X)
        self.usd, self.gold = self.alice.issue("USD", 1000), self.bob.issue("GOLD", 1000)
        self.assets = {self.usd: 1000, self.gold: 1000}
        self.wallets = {"alice": self.alice, "bob": self.bob, "carol": self.carol}

    def swap_complete_at_the_witnesses(self, a_amount=957, b_amount=3):
        from sigil.swap import propose_swap
        a, b = self.alice, self.bob
        header, body, _ = propose_swap(a, self.usd, a_amount, b, self.gold, b_amount)
        self.tid = model.transition_id(header)
        unlocks = {**a.authorise(header, body), **b.authorise(header, body)}
        for w in (a, b):
            w.cosign(header, unlocks)
        kills = (a.kill_switches | b.kill_switches) & {s for s, _ in header["inputs"]}
        a.seal(header, body, unlocks, only={s for s, _ in header["inputs"]} - kills)
        unlocks.update({**a.authorise(header, body, release_kill=True), **b.authorise(header, body, release_kill=True)})
        for w in (a, b):
            w.cosign(header, unlocks)
        a.seal(header, body, unlocks, only=kills)
        b.dossier.merge(a.dossier.ancestry({r["tx"] for r in body["inputs"]}))
        for seal in a.dossier.seals.values():
            if seal["tid"] == self.tid:
                b.dossier.add_seal(seal)
        return header, body, unlocks

    def view(self):
        consumed, done = completed(self.wallets)
        return (*ChaosRun.supply_view(self.wallets, self.assets, consumed, done), consumed, done)


def naive(wallets, assets):
    """The check as it was: every honest holding counted once."""
    from sigil import locks
    t = Counter()
    for w in wallets.values():
        for h in w.holdings.values():
            p = h["parcel"]
            if p["asset"] in assets and locks.keys_in(p["lock"]) & set(w.keys):
                t[p["asset"]] += p["amount"]
    return t


class SupplyView(unittest.TestCase):
    def test_a_swap_one_party_finalised_and_the_other_did_not_is_conserved(self):
        sc = Scene()
        header, body, unlocks = sc.swap_complete_at_the_witnesses()
        sc.alice.finalise(header, body, unlocks)            # alice received 3 GOLD; bob never finalises
        sc.alice.pay(sc.carol, sc.gold, 3)                  # and spends it on
        self.assertIn(sc.tid, sc.bob.pending)
        old = naive(sc.wallets, sc.assets)
        self.assertEqual(old[sc.gold], 1003, "the old accounting counts bob's consumed 3 and alice's received 3")
        held, stale, unheld, consumed, done = sc.view()
        self.assertIn(sc.tid, done)
        self.assertEqual(stale[sc.gold], 1000)              # bob's pledged, consumed coin (the change comes back as an output)
        for asset in sc.assets:
            self.assertEqual(held[asset] + unheld[asset], 1000, asset)

    def test_the_unheld_output_is_value_in_transit_not_lost(self):
        sc = Scene()
        header, body, unlocks = sc.swap_complete_at_the_witnesses()
        sc.alice.finalise(header, body, unlocks)
        held, stale, unheld, *_ = sc.view()
        self.assertEqual(unheld[sc.usd], 957)               # bob's 957 USD: owed, not credited by anyone
        self.assertEqual(held[sc.usd], 43)

    def test_nothing_changes_when_nobody_has_a_stale_input(self):
        sc = Scene()
        sc.alice.pay(sc.carol, sc.usd, 100)
        held, stale, unheld, *_ = sc.view()
        self.assertEqual((held[sc.usd], held[sc.gold], sum(stale.values()), sum(unheld.values())), (1000, 1000, 0, 0))

    def test_a_wallet_that_credits_a_coin_it_was_never_paid_is_still_inflation(self):
        sc = Scene()
        header, body, unlocks = sc.swap_complete_at_the_witnesses()
        sc.alice.finalise(header, body, unlocks)
        # A holding copied into a second wallet while the first still holds it: counted twice.
        h = dict(next(iter(sc.carol.holdings.values()))) if sc.carol.holdings else None
        if h is None:
            sc.alice.pay(sc.carol, sc.usd, 10)
            h = next(iter(sc.carol.holdings.values()))
        sc.carol.holdings["dup"] = {**h, "parcel": dict(h["parcel"], amount=h["parcel"]["amount"] + 1100)}
        held, stale, unheld, *_ = sc.view()
        asset = h["parcel"]["asset"]
        self.assertGreater(held[asset] + unheld[asset], sc.assets[asset])

    def test_a_stale_input_that_is_not_consumed_still_counts(self):
        """Only a holding the witnesses consumed AND the wallet keeps pledged to a pending transition is set aside."""
        sc = Scene()
        header, body, unlocks = sc.swap_complete_at_the_witnesses()
        sc.alice.finalise(header, body, unlocks)
        bob_input = next(h for h in sc.bob.holdings.values() if h["parcel"]["asset"] == sc.gold and h["sigil"] in sc.bob.pledged)
        consumed, done = completed(sc.wallets)
        consumed = {s: t for s, t in consumed.items() if s != bob_input["sigil"]}    # as if the ledger had not seen it
        held, stale, _unheld = ChaosRun.supply_view(sc.wallets, sc.assets, consumed, done)
        self.assertEqual(stale[sc.gold], 0)
        self.assertEqual(held[sc.gold], naive(sc.wallets, sc.assets)[sc.gold])


if __name__ == "__main__":
    unittest.main()
