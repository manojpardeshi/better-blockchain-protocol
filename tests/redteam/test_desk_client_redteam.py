"""Red-team pass over the buyer side of the stamp desk: a malicious desk (docs/AI_THREAT_MODEL.md section 3.2).

``sigil.stampdesk_client`` talks to whatever desk a witness advertises. These tests make the desk the
attacker. Each class is one finding (``DESK-n``) or a property that was attacked and holds.
"""

import json
import socket
import threading
import time
import unittest
from unittest import mock

from sigil import KeyPair, Wallet
from sigil.desk import QUOTE_TAG, quote_payload
from sigil.server import Unreachable
from sigil.stampdesk_client import DeskClient, buy_stamps
from sigil.stamps import StampMint
from tests.redteam.test_transport_redteam import Listener
from tests.test_stampdesk_client import BuyerCase, _Net


def resign(quote: dict, key: KeyPair, **changes) -> dict:
    """``quote`` with ``changes`` applied, signed by ``key`` as the desk (the attacker holds the key)."""
    from sigil import model
    q = dict(quote, **changes)
    q["desk"] = key.pk
    q["sig"] = key.sign(QUOTE_TAG, quote_payload(dict(q, sigil=model.sigil_of(q["address"]))))
    return q


class Desk10ResumeToAnotherDesk(BuyerCase):
    """DESK-10: an order paid at one desk was delivered (payment dossier, blinded values) to whatever desk the
    witness advertised at resume time, whoever had signed the quote. An advert that changed (an unsigned
    ``/v0/info`` swapped on a plain-http path, or a hijacked URL) pointed the buyer's paid order at an attacker
    who could front-run the purchase with blinded values of its own."""

    def lose_the_reply(self):
        real = DeskClient.call

        def lost(client, method, body):
            r = real(client, method, body)
            if method == "purchase":
                raise Unreachable("reply lost")
            return r
        with mock.patch.object(DeskClient, "call", lost):
            out = self.buy(2)
        self.assertTrue(out["errors"][0]["paid"])
        self.assertEqual(self.bob.balance(self.w.asset), 990)

    def test_a_paid_order_is_not_sent_to_a_desk_whose_key_did_not_sign_the_quote(self):
        self.lose_the_reply()
        seen = []
        rogue_key = KeyPair.generate()

        def rogue_call(client, method, body):
            seen.append(method)
            raise Unreachable("rogue")

        advert = dict(self.w.advert, url="http://127.0.0.1:9", pk=rogue_key.pk)
        self.w.wsrv.desk = advert
        real_info = DeskClient.info
        info = dict(real_info(DeskClient(self.w.public_url, 3)), pk=rogue_key.pk, price=self.w.advert and
                    {"asset": advert["asset"], "amount": advert["amount"]})
        with mock.patch.object(DeskClient, "call", rogue_call), mock.patch.object(DeskClient, "info", lambda c: info):
            out = self.buy(2, resume_only=True)
        self.assertNotIn("purchase", seen, "the payment was delivered to a desk that did not quote it")
        self.assertIn("did not sign", out["errors"][0]["error"])
        self.assertEqual(self.bought(), 0)
        # The key is back (the operator fixed the advert): the same order completes, without a second payment.
        self.w.wsrv.desk = self.w.advert
        out = self.buy(2, resume_only=True)
        self.assertEqual((self.bought(), out["errors"]), (2, []))
        self.assertEqual(self.bob.balance(self.w.asset), 990)

    def test_a_desk_that_moved_with_the_same_key_still_completes_the_order(self):
        self.lose_the_reply()
        self.w.wsrv.desk = dict(self.w.advert, url=self.w.public_url + "/")  # same key, same desk, spelled anew
        out = self.buy(2, resume_only=True)
        self.assertEqual((self.bought(), out["errors"]), (2, []))


class Desk11Properties(BuyerCase):
    """Properties (CHECKED, HOLDS): what a malicious desk can and cannot make the buyer do."""

    def quote_as(self, **changes):
        real = DeskClient.call

        def forged(client, method, body):
            r = real(client, method, body)
            return resign(r, self.w.key, **changes) if method == "quote" else r
        return mock.patch.object(DeskClient, "call", forged)

    def test_a_quote_signed_by_another_key_is_not_paid(self):
        real = DeskClient.call
        other = KeyPair.generate()

        def forged(client, method, body):
            r = real(client, method, body)
            return resign(r, other) if method == "quote" else r
        with mock.patch.object(DeskClient, "call", forged):
            out = self.buy(2)
        self.assertEqual((self.bought(), self.bob.balance(self.w.asset)), (0, 1000))
        self.assertIn("quote does not match", out["errors"][0]["error"])

    def test_a_desk_with_the_real_key_still_cannot_change_the_terms(self):
        # (The desk holds its own key, so these are signed correctly; the terms are the witness's advert.)
        other_asset = "ab" * 32
        for field, value in (("asset", other_asset), ("amount", 1), ("amount", 10 ** 9), ("count", 1), ("count", 3),
                             ("purchase_id", "00" * 32), ("expires", "never"), ("expires", True)):
            with self.subTest(field=field, value=value), self.quote_as(**{field: value}):
                out = self.buy(2)
                self.assertEqual((self.bought(), self.bob.balance(self.w.asset)), (0, 1000), out["errors"])
                self.assertTrue(out["errors"])
                self.bob.stamp_orders.clear()

    def test_a_payment_address_at_an_untrusted_constellation_is_not_paid(self):
        from tests.redteam.test_desk_redteam import fake_genesis_chain
        cid, _chain = fake_genesis_chain(7)
        real = DeskClient.call

        def forged(client, method, body):
            r = real(client, method, body)
            if method == "quote":
                addr = dict(r["address"], home=cid)
                return resign(r, self.w.key, address=addr)
            return r
        with mock.patch.object(DeskClient, "call", forged):
            out = self.buy(2)
        self.assertEqual((self.bought(), self.bob.balance(self.w.asset)), (0, 1000))
        self.assertIn("does not trust", out["errors"][0]["error"])

    def test_signatures_that_verify_under_another_stamp_key_are_refused(self):
        real = DeskClient.call
        rogue = StampMint(bits=1024)

        def forged(client, method, body):
            r = real(client, method, body)
            if method == "purchase":
                return dict(r, signatures=[format(rogue.sign_blinded(int(b, 16) % rogue.public["n"]), "x")
                                           for b in body["blinded"]])
            return r
        with mock.patch.object(DeskClient, "call", forged):
            out = self.buy(2)
        self.assertEqual(self.bought(), 0)
        self.assertIn("invalid blind signature", out["errors"][0]["error"])

    def test_another_buyers_signatures_replayed_are_refused(self):
        first = self.buy(2)
        self.assertEqual(first["errors"], [])
        stolen = [json.loads(json.dumps(s))["sig"] for s in self.bob.stamps[self.w.witness.pk]]
        carol = Wallet("carol", _Net(self.w), self.w.H, clock=self.w.clock)
        self.w.alice.pay(carol, self.w.asset, 1000)
        real = DeskClient.call

        def replay(client, method, body):
            r = real(client, method, body)
            return dict(r, signatures=stolen) if method == "purchase" else r
        with mock.patch.object(DeskClient, "call", replay):
            out = buy_stamps(carol, lambda: None, self.w.S, 2)
        self.assertEqual(carol.stamps.get(self.w.witness.pk, []), [])
        self.assertIn("invalid blind signature", out["errors"][0]["error"])


class Desk12Hostile(BuyerCase):
    """Properties (CHECKED, HOLDS): a desk that redirects, stalls, trickles, floods or nests cannot hold the
    buyer past the client deadline, exhaust it, or make it pay without a verified quote."""

    def rogue(self, reply):
        srv = Listener(reply)
        self.addCleanup(srv.close)
        self.w.wsrv.desk = dict(self.w.advert, url=srv.url)
        return srv

    def test_a_desk_that_redirects_is_not_followed_or_paid(self):
        evil = Listener()
        self.addCleanup(evil.close)
        self.rogue(lambda req: f"HTTP/1.1 307 Temporary Redirect\r\nLocation: {evil.url}/v0/desk/info\r\n"
                               "Content-Length: 0\r\n\r\n".encode())
        out = self.buy(1, timeout=1)
        self.assertEqual((evil.connections, self.bought(), self.bob.balance(self.w.asset)), (0, 0, 1000))
        self.assertTrue(out["errors"])

    def test_a_desk_that_never_answers_is_abandoned_within_the_deadline(self):
        stop = threading.Event()
        lsock = socket.socket()
        lsock.bind(("127.0.0.1", 0))
        lsock.listen(8)
        self.addCleanup(lsock.close)
        self.addCleanup(stop.set)
        held = []

        def accept():
            lsock.settimeout(0.1)
            while not stop.is_set():
                try:
                    held.append(lsock.accept()[0])
                except OSError:
                    pass
        threading.Thread(target=accept, daemon=True).start()
        self.w.wsrv.desk = dict(self.w.advert, url=f"http://127.0.0.1:{lsock.getsockname()[1]}")
        t = time.monotonic()
        out = self.buy(1, timeout=0.5)
        took = time.monotonic() - t
        self.assertLess(took, 8, f"the buyer waited {took:.1f}s on a desk that never answers (budget 4 x 0.5 s)")
        self.assertEqual((self.bought(), self.bob.balance(self.w.asset)), (0, 1000))
        self.assertTrue(out["errors"])

    def test_a_desk_that_trickles_bytes_cannot_stretch_the_deadline(self):
        stop = threading.Event()
        lsock = socket.socket()
        lsock.bind(("127.0.0.1", 0))
        lsock.listen(8)
        self.addCleanup(lsock.close)
        self.addCleanup(stop.set)

        def trickle(conn):
            try:
                conn.recv(65536)
                conn.sendall(b"HTTP/1.1 200 OK\r\nContent-Type: application/json\r\n")
                while not stop.is_set():  # one header byte per 0.2 s, never finishing the head
                    conn.sendall(b"X")
                    time.sleep(0.2)
            except OSError:
                pass

        def accept():
            lsock.settimeout(0.1)
            while not stop.is_set():
                try:
                    threading.Thread(target=trickle, args=(lsock.accept()[0],), daemon=True).start()
                except OSError:
                    pass
        threading.Thread(target=accept, daemon=True).start()
        self.w.wsrv.desk = dict(self.w.advert, url=f"http://127.0.0.1:{lsock.getsockname()[1]}")
        t = time.monotonic()
        out = self.buy(1, timeout=0.5)
        self.assertLess(time.monotonic() - t, 8)
        self.assertTrue(out["errors"])

    def test_oversized_and_deeply_nested_replies_are_refused_cheaply(self):
        import tracemalloc
        deep = "[" * 400_000 + "]" * 400_000
        for label, body in (("nested", ('{"ok": ' + deep + "}").encode()),
                            ("huge", b'{"ok": "' + b"a" * (40 << 20) + b'"}'),
                            ("nested-keys", ('{"ok": ' + '{"a": ' * 100_000 + "1" + "}" * 100_000 + "}").encode())):
            srv = self.rogue(lambda req, b=body: b"HTTP/1.1 200 OK\r\nContent-Length: %d\r\n\r\n" % len(b) + b)
            tracemalloc.start()
            t = time.monotonic()
            out = self.buy(1, timeout=3)
            took = time.monotonic() - t
            _cur, peak = tracemalloc.get_traced_memory()
            tracemalloc.stop()
            with self.subTest(label):
                self.assertTrue(out["errors"])
                self.assertEqual((self.bought(), self.bob.balance(self.w.asset)), (0, 1000))
                self.assertLess(took, 20)
                self.assertLess(peak, 200 << 20, f"{peak >> 20} MiB held for a {len(body) >> 20} MiB reply")
            srv.close()


class Desk13AdvertAuthenticity(unittest.TestCase):
    """Property: where the desk's identity comes from. The advert (``/v0/info`` ``desk``: url, pk, price) is not
    signed by the witness key: over TLS it is exactly as authentic as the witness's certificate, over plain
    http it can be swapped by a path attacker (expected on a plain-http testnet, documented in docs/WIRE.md).
    This pins what the buyer does *not* do: it never takes the stamp public key from the desk, only from the
    witness, so a swapped desk cannot mint stamps, only be paid."""

    def test_the_stamp_key_is_the_witnesss_not_the_desks(self):
        class C(BuyerCase):
            def runTest(self):
                pass
        case = C()
        case.setUp()
        try:
            info = DeskClient(case.w.public_url, 3).info()
            self.assertEqual(info["stamp_key"], {"n": format(case.w.public["n"], "x"), "e": format(case.w.public["e"], "x")})
            wrong = dict(info, stamp_key={"n": "3", "e": "3"})
            with mock.patch.object(DeskClient, "info", lambda c: wrong):
                out = buy_stamps(case.bob, lambda: None, case.w.S, 1)
            self.assertEqual(case.bob.balance(case.w.asset), 1000)
            self.assertIn("does not match its witness", out["errors"][0]["error"])
        finally:
            case.doCleanups()


if __name__ == "__main__":
    unittest.main()
