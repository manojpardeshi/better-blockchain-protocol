"""Scenario 7: admission control on open (non-loopback) listeners, and paying with stamps.

Witnesses listen on 0.0.0.0, so the per-client rate limit is on by default
(docs/WIRE.md "Admission control"). Clients are told apart by address: an
abusive client is played from 127.0.0.2, the honest wallets from 127.0.0.1.
"""

import http.client
import json
import threading
import time
import unittest
import urllib.parse

from sigil import model, wallet_store
from sigil.ratelimit import DEFAULT_BURST, DEFAULT_RATE
from sigil.validate import InvalidDossier
from sigil.wallet import SealFailed, Wallet
from sigil.witness import Rejected
from tests.stamp_tools import operator_buy_stamps
from tests.integration.harness import MIXED, IntegrationCase, bare_client, manual_spend, poll, wait_until

ATTACKER = "127.0.0.2"


def post_from(source: str, url: str, path: str, body: dict) -> tuple[int, dict, dict]:
    """POST from a chosen source address (a different client to the witness's rate limiter)."""
    u = urllib.parse.urlsplit(url)
    conn = http.client.HTTPConnection(u.hostname, u.port, timeout=10, source_address=(source, 0))
    try:
        conn.request("POST", path, body=json.dumps(body).encode(), headers={"Content-Type": "application/json"})
        r = conn.getresponse()
        return r.status, json.loads(r.read()), {k.lower(): v for k, v in r.getheaders()}
    finally:
        conn.close()


class AdmissionTests(IntegrationCase):
    def open_constellation(self, name: str, kinds: list, extra: dict | None = None) -> tuple[str, list]:
        cid, idx = self.c.constellation(name, kinds, extra=extra, start=False)
        for i in idx:
            self.c.witnesses[i]["listen"] = "0.0.0.0"
        self.c.start_all(idx)
        return cid, idx

    def test_open_listener_limits_each_client_separately(self):
        O, idx = self.open_constellation("open", MIXED)               # no --rate-limit: on by default
        urls = self.c.urls(idx)
        self.write_directory({O: urls})
        for who in ("alice", "bob"):
            self.cli(who, "init", "--home", O, "--name", who)
        usd = self.cli("alice", "issue", "USD", "100")["asset"]

        # An abusive client exhausts its bucket at every witness, Rust and Python alike.
        empty_since = {}     # url -> when the request answered 429 was sent: its bucket held under a token then
        for url in urls:
            n = 0
            while True:
                sent = time.monotonic()
                code, body, headers = post_from(ATTACKER, url, "/v0/status", {"sigil": "00" * 32})
                if code == 429:
                    empty_since[url] = sent
                    break
                self.assertEqual(code, 200, body)
                n += 1
                self.assertLess(n, DEFAULT_BURST + 200, "never rate limited")
            self.assertGreaterEqual(n, DEFAULT_BURST - 2)
            self.assertEqual(body, {"error": "rejected", "message": "rate limited", "vote": None})
            self.assertGreaterEqual(int(headers["retry-after"]), 1)
            # Operator calls are not rate limited: the admin token decides.
            code, body, _ = post_from(ATTACKER, url, "/v0/freeze", {})
            self.assertEqual((code, body["message"]), (403, "bad admin token"))

        # It keeps hammering while the honest wallets pay: they are not affected.
        stop = threading.Event()
        counts = {url: {} for url in urls}       # url -> {status: how often}

        def hammer():
            while not stop.is_set():
                for url in urls:
                    code = post_from(ATTACKER, url, "/v0/status", {"sigil": "00" * 32})[0]
                    counts[url][code] = counts[url].get(code, 0) + 1

        t = threading.Thread(target=hammer, daemon=True)
        t.start()
        try:
            for amount in (10, 20, 30):
                pay, _ = self.cli_pay("alice", "bob", usd, amount)
                self.cli("bob", "receive", pay, "--deep")
                for url in urls:     # the quiet client has its own bucket: never refused while the other hammers
                    code, body, _ = post_from("127.0.0.1", url, "/v0/status", {"sigil": "00" * 32})
                    self.assertEqual(code, 200, body)
        finally:
            stop.set()
            t.join(30)
        self.assertFalse(t.is_alive())
        # Throttled to its rate: however fast or slow the hammering ran, a bucket that was empty gives at most
        # what has refilled since. (How many 429s there were depends on the machine; this bound does not.)
        for url in urls:
            self.assertEqual(set(counts[url]) - {200, 429}, set(), counts[url])
            self.assert_at_most_the_rate(url, counts[url].get(200, 0), empty_since[url])
        # And it is throttled now: asked back to back it is refused again, having had no more than its rate.
        for url in urls:
            had = counts[url].get(200, 0)
            for _ in range(DEFAULT_BURST + 200):
                if post_from(ATTACKER, url, "/v0/status", {"sigil": "00" * 32})[0] == 429:
                    break
                had += 1
            else:
                self.fail(f"{url} never refused the hammering client again")
            self.assert_at_most_the_rate(url, had, empty_since[url])
        self.assertEqual((self.cli_balance("alice", usd), self.cli_balance("bob", usd)), (40, 60))
        self.check_invariants({w: self.load_wallet(w) for w in ("alice", "bob")})

    def assert_at_most_the_rate(self, url: str, served: int, empty_since: float) -> None:
        """A token bucket that held under one token at ``empty_since`` has served at most one more than the
        tokens refilled since (read after the last reply, so the bound is never too small)."""
        elapsed = time.monotonic() - empty_since
        self.assertLessEqual(served, int(1 + DEFAULT_RATE * elapsed), f"{url}: {served} served in {elapsed:.2f} s")

    def test_wallet_over_its_own_limit_fails_cleanly_and_recovers(self):
        T, idx = self.open_constellation("tight", MIXED, extra={"rust": ["--rate-limit", "5", "--rate-burst", "15"],
                                                                 "python": ["--rate-limit", "5", "--rate-burst", "15"]})
        net = self.net({T: self.c.urls(idx)})
        alice = Wallet("alice", net, T, pledge_ttl=2, max_skew=1)
        bob = Wallet("bob", net, T)
        usd = alice.issue("USD", 1000)
        paid = 0
        undelivered = []     # sealed payments the payee refused (shed) when shown them: (tid, ref)
        for _ in range(40):                           # far faster than 5 requests per second
            # Alice and Bob share one source address, hence one bucket at each witness, so the bucket
            # can run dry inside Alice's seal (SealFailed, a pledge) or inside Bob's own unspent check.
            # A shed answer is "not now" (docs/WIRE.md "Client behaviour"): Bob then refuses closed and
            # takes nothing, and the sealed payment is shown to him again later. Which call meets the
            # empty bucket depends on timing, so both are the wallet running over its limit.
            addr = bob.address()
            refs, outputs = alice.payment_outputs(usd, 1, addr)
            try:
                tid = alice.transact(refs, outputs)
            except SealFailed:
                break
            alice.represent_releases([tid])
            try:
                bob.receive(alice.dossier.ancestry([tid], have=bob.held_history()), [model.ref(tid, 0)])
                paid += 1
            except InvalidDossier as e:
                self.assertIn("too few of the parcel's witnesses answered", str(e))
                undelivered.append(tid)
        else:
            self.fail("the wallet was never rate limited")
        self.assertEqual(bob.balance(usd), paid)     # a refused receipt took nothing
        self.assertGreaterEqual(paid, 1)
        self.assertEqual(len(alice.pending), 1)      # the failed payment is a pledge, kept
        (tid,) = alice.pending
        expires = max(e for _g, t, e in alice.pledged.values() if t == tid)
        # Once the authorisation has expired (and the buckets refilled), the next payment first
        # settles the pledge: it completes the partly bound payment or drops an unbound one.
        wait_until(expires + alice.max_skew + 1, "the pledge to expire")
        # A full bucket takes burst / rate seconds to refill (docs/WIRE.md "Admission control"): wait
        # that long, so the payments below start with their whole allowance, whatever the load.
        wait_until(time.time() + 15 / 5 + 1, "the buckets to refill")
        for url in self.c.urls(idx):
            poll(lambda url=url: _answers(url), timeout=30, interval=0.2, what=f"{url} to admit us again")
        alice.pay(bob, usd, 1)
        paid += 1
        self.assertEqual(alice.pending, {})
        live = {h["sigil"] for h in alice.holdings.values()}
        self.assertFalse(live & set(alice.pledged), "no parcel left pledged")
        for done in undelivered:                      # shown again now the buckets have refilled
            bob.receive(alice.dossier.ancestry([done], have=bob.held_history()), [model.ref(done, 0)])
            paid += 1
        for done in alice.completed:                  # a completed retry is handed to the payee
            bob.receive(alice.dossier.ancestry([done]), [model.ref(done, 0)])
            paid += 1
        self.assertEqual((alice.balance(usd), bob.balance(usd)), (1000 - paid, paid))
        self.check_invariants({"alice": alice, "bob": bob})

    def test_stamps(self):
        c = self.c
        S, idx = c.constellation("stamped", MIXED, extra={"rust": ["--stamps"], "python": ["--stamps"]})
        net = self.net({S: c.urls(idx)})
        adir = self.wpath("alice")
        alice = Wallet("alice", net, S, pledge_ttl=2, max_skew=1)
        bob = Wallet("bob", net, S)
        usd = alice.issue("USD", 100)
        # Without stamps no witness votes, and nothing is bound.
        with self.assertRaises(SealFailed):
            alice.pay(bob, usd, 10)
        (s, (_g, _tid, expires)), = alice.pledged.items()
        self.assertTrue(all(w.status(s)["tid"] is None for w in net.witnesses(S)))
        # alice buys two blind stamps from every witness; they survive a wallet restart.
        operator_buy_stamps(alice, S, 2, c.token)
        wallet_store.save(alice, adir)
        alice = wallet_store.load(adir, self.net({S: c.urls(idx)}))
        self.assertEqual(sorted(len(v) for v in alice.stamps.values()), [2, 2, 2, 2])
        wait_until(expires + alice.max_skew + 1, "the stampless pledge to expire")
        alice.pay(bob, usd, 10)                       # frees the dead pledge, then pays
        self.assertEqual(sorted(len(v) for v in alice.stamps.values()), [1, 1, 1, 1])
        spare = {pk: list(v) for pk, v in alice.stamps.items()}
        # A Rust and a Python witness restart: stamps sold before stay valid (the key persists).
        for i in (idx[0], idx[1]):
            c.restart(i)
        alice.network = self.net({S: c.urls(idx)})
        alice.pay(bob, usd, 5)
        self.assertEqual(sum(len(v) for v in alice.stamps.values()), 0)
        # A redeemed stamp is refused, even after the restart.
        refs, _ = alice.select(usd, 1)
        a = bob.address()
        *_, reqs = manual_spend(alice, refs, [model.parcel(S, usd, 85, a["lock"], a["salt"])])
        for w in alice.network.witnesses(S):
            with self.assertRaises(Rejected) as e:
                w.spend(dict(reqs[0], stamp=spare[w.pk][0]))
            self.assertIn("stamp", str(e.exception))
            self.assertIsNone(w.status(reqs[0]["sigil"])["tid"])
        operator_buy_stamps(bob, S, 1, c.token)
        bob.pay(alice, usd, 3)
        self.assertEqual((alice.balance(usd), bob.balance(usd)), (88, 12))
        self.check_invariants({"alice": alice, "bob": bob})


def _answers(url: str) -> bool:
    try:
        bare_client(url).status("00" * 32)
        return True
    except Rejected:
        return False


if __name__ == "__main__":
    unittest.main()
