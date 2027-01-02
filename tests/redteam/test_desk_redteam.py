"""Red-team pass over the stamp desk (docs/AI_THREAT_MODEL.md "Pass 2: desk, bonds, transport, wallet").

Each class is one finding (``DESK-n``) or one property that was attacked and holds.
The attacks run against the real ``Desk`` state machine and, for the races, against the real
HTTP server with real threads.
"""

import json
import threading
import unittest
from collections import Counter
from unittest import mock

from sigil import Wallet, model
from sigil.desk import Conflicted, Refused, UNPAID_RETENTION
from sigil.stamps import verify_stamp
from tests.desk_support import DeskWorld, blinded_batch, unblind_all


def hexes(blinded):
    return [format(b, "x") for b in blinded]


def fake_genesis_chain(i: int):
    """A syntactically valid version-0 charter chain of a constellation nobody trusts."""
    from sigil import charter
    body = {"version": 0, "prev": None, "witnesses": [f"{i:064x}"], "name": f"stranger-{i}"}
    return charter.constellation_id(body), [{"body": body, "sigs": {}}]


class Desk1QuoteCapRace(unittest.TestCase):
    """DESK-1: ``MAX_OPEN_PER_CLIENT`` was checked and then inserted without a common lock, so
    concurrent quotes from one client all passed the check."""

    def test_concurrent_quotes_stay_under_the_per_client_cap(self):
        w = DeskWorld(self, max_open_per_client=4)
        got, errs = [], []
        start = threading.Barrier(24)

        def one():
            start.wait()
            try:
                got.append(w.desk.quote(w.new_id(), 1, "one-client"))
            except Refused as e:
                errs.append(e)

        threads = [threading.Thread(target=one) for _ in range(24)]
        for t in threads:
            t.start()
        for t in threads:
            t.join()
        self.assertEqual(len(got), 4, f"{len(got)} quotes were issued to one client against a cap of 4")
        self.assertEqual(len(errs), 20)
        self.assertEqual(w.desk.store.open_quotes(int(w.clock()), "one-client"), 4)


class Desk2ConcurrentPurchase(unittest.TestCase):
    """Property: two threads racing on one paid quote with different blinded lists get one
    binding and one charge (CHECKED, HOLDS)."""

    def test_racing_blinded_lists_one_wins_and_payment_is_taken_once(self):
        w = DeskWorld(self)
        q = w.desk.quote(w.new_id(), 2)
        payment = w.pay(q)
        batches = [blinded_batch(w.public, 2) for _ in range(8)]
        results, start = [], threading.Barrier(8)

        def one(b):
            start.wait()
            try:
                results.append(("ok", b, w.desk.purchase(q["purchase_id"], payment, hexes(b[2]))))
            except (Conflicted, Refused) as e:
                results.append(("no", b, e))

        threads = [threading.Thread(target=one, args=(b,)) for b in batches]
        for t in threads:
            t.start()
        for t in threads:
            t.join()
        wins = [r for r in results if r[0] == "ok"]
        self.assertEqual(len(wins), 1, [r[0] for r in results])
        self.assertEqual(w.wallet.balance(w.asset), q["amount"], "the payment is taken exactly once")
        _, (serials, rs, _), reply = wins[0]
        unblind_all(w.public, serials, rs, reply["signatures"])
        self.assertEqual(Counter(r[0] for r in results), {"ok": 1, "no": 7})

    def test_same_payment_over_http_threads(self):
        w = DeskWorld(self, serve=True)
        from sigil.stampdesk_client import DeskClient
        client = DeskClient(w.public_url)
        q = client.call("quote", {"purchase_id": w.new_id(), "count": 1})
        payment = w.pay(q)
        out, start = [], threading.Barrier(6)

        def one(b):
            start.wait()
            try:
                out.append(client.call("purchase", {"purchase_id": q["purchase_id"], "payment": payment,
                                                    "blinded": hexes(b[2])}))
            except Exception as e:  # noqa: BLE001
                out.append(e)

        threads = [threading.Thread(target=one, args=(blinded_batch(w.public, 1),)) for _ in range(6)]
        for t in threads:
            t.start()
        for t in threads:
            t.join()
        self.assertEqual(sum(1 for o in out if isinstance(o, dict)), 1)
        self.assertEqual(w.wallet.balance(w.asset), q["amount"])


class Desk3RegistryGrowth(unittest.TestCase):
    """DESK-3: every purchase request, valid or not, taught the desk's long-lived charter registry
    up to 64 constellations of the sender's invention, forever."""

    def test_stranger_charters_are_not_remembered(self):
        w = DeskWorld(self)
        q = w.desk.quote(w.new_id(), 1)
        payment = w.pay(q)
        registry = w.wallet.network.registry
        before = len(registry.ids())
        _, _, b = blinded_batch(w.public, 1)
        for round_ in range(3):
            chains = dict(fake_genesis_chain(round_ * 64 + i) for i in range(60))
            bad = dict(payment, dossier=dict(payment["dossier"], charters=dict(payment["dossier"]["charters"], **chains)))
            w.desk.purchase(q["purchase_id"], bad, hexes(b)) if round_ == 2 else self._expect_refusal(w, q, bad, b)
        self.assertEqual(len(registry.ids()), before, "constellations the desk does not trust were added to its registry")

    def _expect_refusal(self, w, q, payment, b):
        # an invalid payment (the transition list is cut) is refused, and still must not teach anything
        broken = dict(payment, dossier=dict(payment["dossier"], transitions={}))
        with self.assertRaises(Refused):
            w.desk.purchase(q["purchase_id"], broken, hexes(b))


class Desk4QuoteKeyGrowth(unittest.TestCase):
    """DESK-4: the key and issued sigil of an unpaid quote stayed in the desk wallet forever, so an
    unauthenticated quote flood grew ``keys.json`` and ``state.json`` without bound (about 200 bytes and
    10 ms of every later save per quote)."""

    def test_unpaid_expired_quote_leaves_no_key_behind(self):
        w = DeskWorld(self)
        d = w.desk
        keys0, issued0 = len(w.wallet.keys), len(w.wallet.issued)
        for i in range(5):
            d.quote(w.new_id(), 1, f"c{i}")
        self.assertEqual(len(w.wallet.keys), keys0 + 5)
        w.clock.advance(d.quote_ttl + UNPAID_RETENTION + 1)
        d._pruned = float("-inf")
        d.quote(w.new_id(), 1, "later")
        self.assertEqual(len(w.wallet.keys), keys0 + 1, "the keys of pruned unpaid quotes are dropped")
        self.assertEqual(len(w.wallet.seeds), len(w.wallet.keys))
        self.assertEqual(len(w.wallet.issued), issued0 + 1)

    def test_paid_quote_keeps_its_key_and_restart_is_consistent(self):
        w = DeskWorld(self)
        q, payment, serials, rs, blinded, reply = w.buy(1)
        other = w.desk.quote(w.new_id(), 1, "x")
        w.clock.advance(w.desk.quote_ttl + UNPAID_RETENTION + 1)
        w.desk._pruned = float("-inf")
        w.desk.quote(w.new_id(), 1, "y")
        self.assertEqual(w.wallet.balance(w.asset), q["amount"])
        self.assertNotIn(model.sigil_of(other["address"]), w.wallet.issued)
        w2 = w.restart_desk()
        self.assertEqual(w2.wallet.balance(w.asset), q["amount"])
        self.assertEqual(w2.purchase(q["purchase_id"], payment, hexes(blinded)), reply)
        for s in unblind_all(w.public, serials, rs, reply["signatures"]):
            self.assertTrue(verify_stamp(w.public, s))


class Desk5LimitsReconciled(unittest.TestCase):
    """DESK-5: the desk had its own, looser bounds (64 seals per transition; nothing on inputs, outputs,
    votes per seal or charter versions) and ignored the wallet policy's ``Limits``."""

    def test_desk_uses_the_validator_limits_before_any_verification(self):
        from sigil.validate import Limits
        w = DeskWorld(self)
        w.wallet.policy.limits = Limits(max_charter_versions=2, max_outputs=3, max_inputs=3, max_votes_per_seal=2)
        q = w.desk.quote(w.new_id(), 1)
        payment = w.pay(q)
        _, _, b = blinded_batch(w.public, 1)
        calls = []
        real = w.wallet.verifier.verify_parcel
        w.wallet.verifier.verify_parcel = lambda *a, **k: (calls.append(1), real(*a, **k))[1]

        def refused(dossier):
            with self.assertRaises(Refused) as e:
                w.desk.purchase(q["purchase_id"], dict(payment, dossier=dossier), hexes(b))
            self.assertIn("payment too large", str(e.exception))

        d = payment["dossier"]
        # a charter chain longer than max_charter_versions
        cid = next(iter(d["charters"]))
        refused(dict(d, charters=dict(d["charters"], **{cid: d["charters"][cid] * 3})))
        # a transition with more outputs / inputs than the limits allow
        tid = payment["refs"][0]["tx"]
        t = json.loads(json.dumps(d["transitions"][tid]))
        t["body"]["outputs"] = t["body"]["outputs"] * 4
        refused(dict(d, transitions=dict(d["transitions"], **{tid: t})))
        t = json.loads(json.dumps(d["transitions"][tid]))
        t["body"]["inputs"] = t["body"]["inputs"] * 4
        refused(dict(d, transitions=dict(d["transitions"], **{tid: t})))
        # a seal with more votes than max_votes_per_seal
        key, seal = next(iter(d["seals"].items()))
        fat = json.loads(json.dumps(seal))
        fat["votes"] = fat["votes"] * 3 if isinstance(fat["votes"], list) else {**fat["votes"], "x": 1, "y": 2, "z": 3}
        refused(dict(d, seals=dict(d["seals"], **{key: fat})))
        self.assertEqual(calls, [], "all refused before the verifier ran")

    def test_desk_refuses_more_charter_chains_than_the_limit_before_any_verification(self):
        """Mutation check: the chain-count bound was untested (only versions per chain were)."""
        from sigil.validate import Limits
        w = DeskWorld(self)
        w.wallet.policy.limits = Limits(max_charter_chains=1)
        q = w.desk.quote(w.new_id(), 1)
        payment = w.pay(q)
        _, _, b = blinded_batch(w.public, 1)
        calls = []
        real = w.wallet.verifier.verify_parcel
        w.wallet.verifier.verify_parcel = lambda *a, **k: (calls.append(1), real(*a, **k))[1]
        d = payment["dossier"]
        self.assertGreaterEqual(len(d["charters"]), 1)
        cid, chain = fake_genesis_chain(9)
        crowded = dict(d, charters=dict(d["charters"], **{cid: chain}))
        self.assertGreater(len(crowded["charters"]), 1)
        with self.assertRaises(Refused) as e:
            w.desk.purchase(q["purchase_id"], dict(payment, dossier=crowded), hexes(b))
        self.assertIn("payment too large", str(e.exception))
        self.assertEqual(calls, [])


class Desk6StarterIdentity(unittest.TestCase):
    """Property: what identifies a starter client (CHECKED, HOLDS): the transport address (an IPv6 /64,
    an IPv4-mapped address as its IPv4), never a header or the body."""

    def test_ipv6_privacy_addresses_in_one_64_share_one_allowance(self):
        from sigil.ratelimit import client_key
        a = client_key("2001:db8:1:2::1")
        self.assertEqual(a, client_key("2001:db8:1:2:aaaa:bbbb:cccc:dddd"))
        self.assertNotEqual(a, client_key("2001:db8:1:3::1"))
        self.assertEqual(client_key("::ffff:10.1.2.3"), client_key("10.1.2.3"))

    def test_forwarded_headers_do_not_pick_the_client(self):
        import http.client
        w = DeskWorld(self, serve=True, starter_count=1)
        public = w.public
        seen = []
        for i in range(3):
            _, _, b = blinded_batch(public, 1)
            c = http.client.HTTPConnection("127.0.0.1", w.desk_port)
            c.request("POST", "/v0/desk/starter", json.dumps({"blinded": hexes(b)}),
                      {"Content-Type": "application/json", "X-Forwarded-For": f"203.0.113.{i}",
                       "Forwarded": f"for=198.51.100.{i}", "X-Real-IP": f"192.0.2.{i}"})
            r = c.getresponse()
            seen.append(r.status)
            r.read()
        self.assertEqual(seen, [200, 403, 403])

    def test_allowance_cannot_be_split_across_requests_or_duplicated_in_one(self):
        w = DeskWorld(self, starter_count=3)
        _, _, b = blinded_batch(w.public, 3)
        w.desk.starter(hexes(b[:1]), "c")
        w.desk.starter(hexes(b[1:2]), "c")
        from sigil.desk import BadRequest
        with self.assertRaises(BadRequest):
            w.desk.starter(hexes([b[2], b[2]]), "c")           # duplicates are refused, not double-signed
        w.desk.starter(hexes(b[2:]), "c")
        with self.assertRaises(Refused):
            w.desk.starter(hexes(blinded_batch(w.public, 1)[2]), "c")


class Desk8StarterSwap(unittest.TestCase):
    """Property (CHECKED, does NOT hold, and no desk-side check can make it): a starter request is nothing but
    blinded values from a network address. Whoever is on a plain-http path can send that exact kind of request
    from that address, with values (and any key or signature) of their own, so the desk cannot tell the two
    apart. The mitigation is the buyer's: none over plain http off loopback (tests/test_stampdesk_client.py)."""

    def test_a_swapped_request_is_served_and_spends_the_victims_allowance(self):
        from sigil.stamps import unblind, verify_stamp
        w = DeskWorld(self, starter_count=3)
        s_victim, r_victim, b_victim = blinded_batch(w.public, 3)
        s_thief, r_thief, b_thief = blinded_batch(w.public, 3)
        out = w.desk.starter(hexes(b_thief), "victim-address")["signatures"]        # rewritten on the way
        self.assertTrue(all(verify_stamp(w.public, {"serial": s, "sig": format(unblind(w.public, int(x, 16), r), "x")})
                            for s, r, x in zip(s_thief, r_thief, out)))
        self.assertFalse(any(verify_stamp(w.public, {"serial": s, "sig": format(unblind(w.public, int(x, 16), r), "x")})
                             for s, r, x in zip(s_victim, r_victim, out)))         # the victim can tell
        with self.assertRaises(Refused):
            w.desk.starter(hexes(b_victim), "victim-address")                     # and the allowance is gone


class Desk7PaymentBinding(unittest.TestCase):
    """Properties (CHECKED, HOLDS): a payment is bound to the quote's address, the exact amount,
    asset and lock; the same payment cannot be moved to another quote or desk."""

    def test_payment_to_a_lock_the_desk_cannot_spend_is_refused(self):
        from sigil import locks
        w = DeskWorld(self)
        q = w.desk.quote(w.new_id(), 1)
        evil = dict(q["address"], lock=locks.sig(w.alice.fresh_key().pk))   # right home, a lock only the payer holds
        payment = w.pay(dict(q, address=evil))
        _, _, b = blinded_batch(w.public, 1)
        with self.assertRaises(Refused):
            w.desk.purchase(q["purchase_id"], payment, hexes(b))
        self.assertEqual(w.wallet.holdings, {})

    def test_payment_for_one_quote_cannot_be_presented_for_a_second_batch_after_delivery(self):
        w = DeskWorld(self)
        q, payment, *_ = w.buy(1)
        q2 = w.desk.quote(w.new_id(), 1)
        with mock.patch.object(w.desk, "_take_payment", wraps=w.desk._take_payment):
            with self.assertRaises(Refused):
                w.desk.purchase(q2["purchase_id"], payment, hexes(blinded_batch(w.public, 1)[2]))


class Desk8BuyerPaysThenRefused(unittest.TestCase):
    """DESK-8: the buyer checked only the home of the coin it spends against the desk's trusted set. A coin
    whose *history* passed through a constellation the desk does not trust was paid, refused by the desk, and
    left stuck at an address only the desk can spend."""

    def setUp(self):
        from sigil import Wallet
        from tests.test_stampdesk_client import _Net
        self.w = DeskWorld(self, serve=True)
        w = self.w
        self.X = w.sim.create_constellation("other", 4)
        w.wallet.policy.trusted = {w.H}                       # the desk accepts coins of H only
        carol = Wallet("carol", w.sim, w.H, clock=w.clock)
        self.bob = Wallet("bob", _Net(w), w.H, clock=w.clock)
        w.alice.pay(carol, w.asset, 1000, self.X)             # the coin passes through X ...
        carol.pay(self.bob, w.asset, 1000, w.H)               # ... and ends up at H, which the desk trusts

    def test_history_through_an_untrusted_constellation_is_not_paid(self):
        from sigil.stampdesk_client import buy_stamps
        out = buy_stamps(self.bob, lambda: None, self.w.S, 2)
        self.assertEqual(self.bob.balance(self.w.asset), 1000, "nothing was paid")
        self.assertEqual(self.w.wallet.holdings, {})
        self.assertIn("does not trust", out["errors"][0]["error"])
        self.assertFalse(out["errors"][0]["paid"])

    def test_an_honest_history_is_still_paid(self):
        from sigil.stampdesk_client import buy_stamps
        self.w.wallet.policy.trusted = {self.w.H, self.X}
        out = buy_stamps(self.bob, lambda: None, self.w.S, 2)
        self.assertEqual(out["errors"], [])
        self.assertEqual(self.bob.balance(self.w.asset), 990)


class Desk9QuoteMargin(unittest.TestCase):
    """DESK-9: a quote with seconds left was paid; the payment then reached the desk after expiry and was
    refused (unpaid quotes expire), stranding the coin. The buyer now needs a margin."""

    def test_a_nearly_expired_quote_is_not_paid(self):
        from sigil import Wallet
        from sigil.stampdesk_client import DeskClient, buy_stamps
        from tests.test_stampdesk_client import _Net
        w = DeskWorld(self, serve=True)
        bob = Wallet("bob", _Net(w), w.H, clock=w.clock)
        w.alice.pay(bob, w.asset, 1000)
        real = DeskClient.call

        def late(client, method, body):
            r = real(client, method, body)
            if method == "quote":
                w.clock.advance(w.desk.quote_ttl - 5)   # five seconds left
            return r
        with mock.patch.object(DeskClient, "call", late):
            out = buy_stamps(bob, lambda: None, w.S, 1)
        self.assertEqual(bob.balance(w.asset), 1000)
        self.assertIn("expir", out["errors"][0]["error"])


class Desk6BodyBudget(unittest.TestCase):
    """DESK-6: purchase bodies (up to 16 MiB) are read and parsed before the desk knows the purchase
    exists. 16 connections per client times 16 MiB each, per address, is gigabytes of memory for an
    anonymous caller. The server now holds at most a fixed number of purchase-body bytes at once."""

    def test_bodies_over_the_budget_are_refused_before_they_are_read(self):
        import socket
        import time
        from sigil.desk import DeskServer
        w = DeskWorld(self)
        srv = DeskServer(w.desk, "127.0.0.1", 0, max_body_bytes_in_flight=3 << 20).start()
        self.addCleanup(srv.stop)
        port = srv.httpd.server_address[1]
        hold = []
        for _ in range(3):       # three connections announce 1 MiB each and then stall
            s = socket.create_connection(("127.0.0.1", port))
            s.sendall(b"POST /v0/desk/purchase HTTP/1.1\r\nHost: x\r\nContent-Length: 1048576\r\n\r\n{")
            hold.append(s)
        for _ in range(50):
            if srv.budget.used >= 3 << 20:
                break
            time.sleep(0.05)
        self.assertEqual(srv.budget.used, 3 << 20)
        s = socket.create_connection(("127.0.0.1", port))
        s.sendall(b"POST /v0/desk/purchase HTTP/1.1\r\nHost: x\r\nContent-Length: 1048576\r\n\r\n")
        s.settimeout(5)
        reply = b""
        while chunk := s.recv(4096):
            reply += chunk
        self.assertIn(b" 503 ", reply.split(b"\r\n")[0])
        self.assertIn(b'"retryable": true', reply)
        s.close()
        for c in hold:
            c.close()
        for _ in range(100):     # the budget comes back when the stalled readers go away
            if srv.budget.used == 0:
                break
            time.sleep(0.1)
        self.assertEqual(srv.budget.used, 0)


class Desk11RefundRedirect(unittest.TestCase):
    """Property: a third party cannot redirect a refund by choosing another home for the refund address
    (the buyer's ``refund-stamps --change-home``, PAID_STAMPS 15.2). The refund request must carry the purchase's
    blinded list (known to the buyer only), the first address bound is the only one the refund goes to, and an
    address at a constellation the desk does not trust is refused before anything is bound (CHECKED, HOLDS)."""

    def paid(self, w):
        from sigil.desk import Unavailable
        from sigil.witness import Rejected
        pid = w.new_id()
        q = w.desk.quote(pid, 2)
        payment = w.pay(q)
        _s, _r, blinded = blinded_batch(w.public, 2)
        with mock.patch.object(w.desk.witness, "sell_stamp", side_effect=Rejected("down")):
            with self.assertRaises(Unavailable):
                w.desk.purchase(pid, payment, hexes(blinded))
        return pid, payment, hexes(blinded)

    def test_a_thief_without_the_blinded_list_cannot_bind_an_address(self):
        w = DeskWorld(self)
        pid, payment, blinded = self.paid(w)
        thief = Wallet("thief", w.sim, w.H, clock=w.clock)
        for home in (w.H, None):
            with self.subTest(home=home), self.assertRaises(Conflicted):
                w.desk.refund(pid, hexes(blinded_batch(w.public, 2)[2]), thief.address(home), payment)
        self.assertEqual(w.desk.store.get(pid)["state"], "paid")

    def test_once_bound_no_other_address_or_home_gets_the_refund(self):
        w = DeskWorld(self)
        pid, payment, blinded = self.paid(w)
        from sigil.desk import BadRequest
        mine = w.alice.address(w.H)
        w.desk.refund(pid, blinded, mine, payment)
        thief = Wallet("thief", w.sim, w.H, clock=w.clock)
        with self.assertRaises(Conflicted):
            w.desk.refund(pid, blinded, thief.address(w.H), payment)
        other = w.sim.create_constellation("untrusted-home", 4)
        with self.assertRaises((BadRequest, Conflicted)):    # never reaches the binding
            w.desk.refund(pid, blinded, thief.address(other), payment)
        self.assertEqual(w.desk.store.get_refund(pid)["address"], json.dumps(mine, sort_keys=True))
        self.assertEqual(thief.balance(w.asset), 0)

    def test_an_address_at_an_untrusted_home_binds_nothing(self):
        from sigil.desk import BadRequest
        w = DeskWorld(self)
        pid, payment, blinded = self.paid(w)
        other = w.sim.create_constellation("untrusted-home", 4)
        with self.assertRaises(BadRequest):
            w.desk.refund(pid, blinded, w.alice.address(other), payment)
        self.assertEqual(w.desk.store.get(pid)["state"], "paid")
        self.assertIsNone(w.desk.store.get_refund(pid))


if __name__ == "__main__":
    unittest.main()
