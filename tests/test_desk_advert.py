"""The stamp desk's advertisement is signed by its witness (sigil/advert.py, docs/WIRE.md "Stamp desk").

Red team: a path attacker between the buyer and a witness rewrites ``GET /v0/info`` (a man in the middle
proxy here) to point the buyer at a desk of its own, strips or replays the signature, or moves one
witness's advertisement to another witness. The buyer must refuse every one and send nothing, and above
all no payment, to the attacker's desk.
"""

import json
import threading
import unittest
import urllib.request
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from unittest import mock

from sigil import advert
from sigil.crypto import KeyPair
from sigil.server import RemoteWitness
from sigil.stampdesk_client import Buyer, DeskClient, buy_stamps
from tests.desk_support import MultiDeskWorld


class Mitm:
    """Forwards ``GET /v0/info`` of ``upstream`` to the client, after ``edit(info)`` (may return ``None``
    to answer with the previous reply: a replay)."""

    def __init__(self, upstream: str, edit):
        self.upstream, self.edit, self.last = upstream, edit, None
        outer = self

        class H(BaseHTTPRequestHandler):
            def log_message(self, *a):
                pass

            def do_GET(self):
                with urllib.request.urlopen(outer.upstream + self.path, timeout=5) as r:
                    reply = json.loads(r.read())
                info = reply["ok"]
                edited = outer.edit(info)
                if edited is None:
                    edited = outer.last if outer.last is not None else info
                else:
                    outer.last = edited
                body = json.dumps({"ok": edited}).encode()
                self.send_response(200)
                self.send_header("Content-Type", "application/json")
                self.send_header("Content-Length", str(len(body)))
                self.end_headers()
                self.wfile.write(body)

        self.httpd = ThreadingHTTPServer(("127.0.0.1", 0), H)
        self.url = f"http://127.0.0.1:{self.httpd.server_address[1]}"
        threading.Thread(target=self.httpd.serve_forever, daemon=True).start()

    def stop(self):
        self.httpd.shutdown()
        self.httpd.server_close()


class _Net:
    """The world's network, except that the stamped constellation's members are the given clients."""

    def __init__(self, world, clients):
        self._w, self._c = world, clients

    def __getattr__(self, name):
        return getattr(self._w.sim, name)

    def all_witnesses(self, cid):
        return list(self._c) if cid == self._w.S else self._w.sim.all_witnesses(cid)


class AdvertCase(unittest.TestCase):
    N = 2

    def setUp(self):
        self.w = MultiDeskWorld(self, self.N)
        self.bob = self.w.buyer()
        self.calls = []
        real = DeskClient.call

        def call(client, method, body):
            self.calls.append((client.url, method))
            return real(client, method, body)
        p = mock.patch.object(DeskClient, "call", call)
        p.start()
        self.addCleanup(p.stop)

    def mitm(self, i, edit):
        m = Mitm(self.w.wsrv[i].url, edit)
        self.addCleanup(m.stop)
        return m

    def buy(self, clients, count=2, **kw):
        bob = self.bob
        bob.network = _Net(self.w, clients)
        return buy_stamps(bob, lambda: None, self.w.S, count, **kw)

    def attacker_desk(self):
        return {"url": "http://127.0.0.1:9", "pk": KeyPair.generate().pk, "asset": self.w.asset, "amount": 1,
                "max_batch": 64}

    def assert_untouched(self, out, i):
        """Witness ``i`` was refused for its advertisement; nothing went to any desk about it."""
        witness = self.w.witnesses[i].pk
        errs = [e for e in out["errors"] if e["witness"] == witness]
        self.assertEqual(len(errs), 1, out["errors"])
        self.assertFalse(errs[0]["paid"])
        self.assertFalse(any(u.startswith("http://127.0.0.1:9") for u, _m in self.calls))
        return errs[0]["error"]


class Honest(AdvertCase):
    def test_a_signed_advert_is_accepted_and_the_stamps_are_bought(self):
        out = self.buy(self.w.remote_witnesses())
        self.assertEqual(out["errors"], [])
        self.assertEqual([len(self.bob.stamps[x.pk]) for x in self.w.witnesses], [2, 2])

    def test_finishing_a_paid_order_does_not_depend_on_the_witness_endpoint(self):
        clients = self.w.remote_witnesses()
        with mock.patch.object(Buyer, "_deliver_all"):            # paid, then the run stops before delivery
            self.buy(clients)
        with mock.patch.object(RemoteWitness, "_info", side_effect=AssertionError("must not ask /v0/info again")):
            out = self.buy(clients, resume_only=True)
        self.assertEqual(out["errors"], [])
        self.assertEqual([len(self.bob.stamps[x.pk]) for x in self.w.witnesses], [2, 2])

    def test_an_advertisement_about_to_lapse_is_read_again_and_a_failure_to_do_so_falls_back_to_what_is_held(self):
        from sigil.server import Unreachable
        clients = self.w.remote_witnesses()
        self.w.clock.advance(advert.ADVERT_TTL - 30)          # 30 s left: refresh, which fails
        with mock.patch.object(RemoteWitness, "_info", side_effect=Unreachable("down")):
            out = self.buy(clients)
        self.assertEqual(len(out["errors"]), 2)                # a marked witness that cannot be asked: not paid
        self.assertTrue(all("cannot confirm" in e["error"] for e in out["errors"]))
        with mock.patch.object(RemoteWitness, "_info", side_effect=Unreachable("down")):
            out = self.buy(clients, allow_stale_desk=True)
        self.assertEqual(out["errors"], [])                    # still valid: used as held
        self.w.clock.advance(60)                               # now lapsed: refused, never used
        with mock.patch.object(RemoteWitness, "_info", side_effect=Unreachable("down")):
            out = self.buy(clients, allow_stale_desk=True)
        self.assertEqual(len(out["errors"]), 2)
        self.assertTrue(all("expired" in e["error"] for e in out["errors"]))

    def test_info_carries_the_signature_and_it_binds_witness_stamp_key_and_desk(self):
        info = RemoteWitness(self.w.wsrv[0].url)._get("info")
        auth = info["desk_auth"]
        self.assertEqual(set(auth), {"issued", "expires", "sig"})
        self.assertIsNone(advert.check_advert(info["pk"], info["constellation"], info["version"], info["stamps"],
                                              info["desk"], auth, int(self.w.clock())))
        # ... and nothing else verifies: another witness, another desk, another stamp key, another version
        for bad in ({"pk": self.w.witnesses[1].pk}, {"desk": dict(info["desk"], amount=1)},
                    {"stamps": dict(info["stamps"], e="3")}, {"version": 99}, {"constellation": "x"}):
            args = {**{k: info[k] for k in ("pk", "constellation", "version", "stamps", "desk")}, **bad}
            self.assertIsNotNone(advert.check_advert(args["pk"], args["constellation"], args["version"],
                                                     args["stamps"], args["desk"], auth, int(self.w.clock())), bad)

    def test_no_desk_means_no_signature(self):
        self.w.wsrv[0].desk = None
        self.assertIsNone(RemoteWitness(self.w.wsrv[0].url)._get("info")["desk_auth"])


class Forged(AdvertCase):
    def test_a_swapped_desk_under_the_genuine_signature_is_refused(self):
        m = self.mitm(0, lambda info: dict(info, desk=self.attacker_desk()))
        out = self.buy([RemoteWitness(m.url)] + self.w.remote_witnesses()[1:])
        self.assertIn("signature", self.assert_untouched(out, 0))
        # the honest witness is bought from as usual
        self.assertEqual(len(self.bob.stamps[self.w.witnesses[1].pk]), 2)
        self.assertNotIn(self.w.witnesses[0].pk, self.bob.stamps)

    def test_a_swapped_stamp_key_is_refused(self):
        def edit(info):
            return dict(info, stamps=dict(info["stamps"], e="3"))
        m = self.mitm(0, edit)
        out = self.buy([RemoteWitness(m.url)] + self.w.remote_witnesses()[1:])
        self.assertIn("signature", self.assert_untouched(out, 0))

    def test_a_lengthened_validity_is_refused(self):
        def edit(info):
            a = dict(info["desk_auth"], expires=info["desk_auth"]["expires"] + 10_000)
            return dict(info, desk_auth=a)
        m = self.mitm(0, edit)
        out = self.buy([RemoteWitness(m.url)] + self.w.remote_witnesses()[1:])
        self.assertIn("signature", self.assert_untouched(out, 0))

    def test_an_advert_signed_by_another_key_is_refused(self):
        evil = KeyPair.generate()

        def edit(info):
            desk = self.attacker_desk()
            now = int(self.w.clock())
            return dict(info, desk=desk, desk_auth=advert.sign_advert(evil, info["constellation"], info["version"],
                                                                      info["stamps"], desk, now))
        m = self.mitm(0, edit)
        out = self.buy([RemoteWitness(m.url)] + self.w.remote_witnesses()[1:])
        self.assertIn("signature", self.assert_untouched(out, 0))

    def test_one_witness_s_advert_shown_as_another_s_is_refused(self):
        other = RemoteWitness(self.w.wsrv[1].url)._get("info")
        m = self.mitm(0, lambda info: dict(info, desk=other["desk"], desk_auth=other["desk_auth"]))
        out = self.buy([RemoteWitness(m.url)] + self.w.remote_witnesses()[1:])
        self.assertIn("signature", self.assert_untouched(out, 0))

    def test_a_malformed_signature_is_refused(self):
        for bad in ({"issued": 1}, "x", {"issued": "1", "expires": 2, "sig": "00"}, []):
            with self.subTest(bad=bad):
                m = self.mitm(0, lambda info, bad=bad: dict(info, desk_auth=bad))
                c = RemoteWitness(m.url)
                b = Buyer(self.bob, lambda: None)
                self.assertIsNotNone(b.advert_problem(c))

    def test_a_witness_that_is_not_in_the_charter_is_not_believed(self):
        # an attacker's own witness signs its own advertisement perfectly; the charter does not name it
        real = self.bob.network.registry.latest

        def latest(cid):
            ch = real(cid)
            return None if ch is None else dict(ch, witnesses=[])
        with mock.patch.object(type(self.bob.network.registry), "latest", lambda s, cid: latest(cid)):
            b = Buyer(self.bob, lambda: None)
            self.assertIn("not a member", b.advert_problem(self.w.remote_witnesses()[0]))

    def test_the_flag_that_accepts_unsigned_adverts_warns_loudly_and_is_off_by_default(self):
        import argparse
        import contextlib
        import io
        from sigil import cli
        args = cli.parser().parse_args(["--wallet", "w", "buy-stamps", "cid", "1"])
        self.assertFalse(args.allow_unsigned_desk)
        for flag, warned in ((False, False), (True, True)):
            err = io.StringIO()
            with contextlib.redirect_stderr(err):
                self.assertEqual(cli._unsigned_desk(argparse.Namespace(allow_unsigned_desk=flag)), flag)
            self.assertEqual("WARNING" in err.getvalue() and "network path" in err.getvalue(), warned)


class Replay(AdvertCase):
    def test_a_captured_advert_is_refused_once_it_has_expired(self):
        m = self.mitm(0, lambda info: None if m_state["replay"] else info)
        m_state = {"replay": False}
        c = RemoteWitness(m.url)           # captured now
        m_state["replay"] = True
        b = Buyer(self.bob, lambda: None)
        self.assertIsNone(b.advert_problem(c))                      # fresh: fine
        self.w.clock.advance(advert.ADVERT_TTL + 1)
        c.refresh_desk()                    # the attacker replays the capture
        self.assertIn("expired", b.advert_problem(c))
        out = self.buy([c] + self.w.remote_witnesses()[1:])
        self.assertIn("expired", self.assert_untouched(out, 0))

    def test_how_long_a_capture_from_before_the_upgrade_can_be_replayed(self):
        """An advertisement signed without the nonce mark (300 s) is taken on its signature alone until it expires:
        300 s by the buyer's clock, and, the buyer's clock being at most ``SKEW`` behind (else it refuses fresh ones
        as dated in the future), at most ``ADVERT_TTL + SKEW`` of real time."""
        info = RemoteWitness(self.w.wsrv[0].url)._get("info")
        issued = int(self.w.clock())
        auth = advert.sign_advert(self.w.witnesses[0].kp, info["constellation"], info["version"], info["stamps"],
                                  info["desk"], issued, ttl=advert.ADVERT_TTL)
        self.assertFalse(advert.declares_fresh(auth))

        def judged(buyer_now):
            return advert.check_advert(info["pk"], info["constellation"], info["version"], info["stamps"],
                                       info["desk"], auth, buyer_now)
        self.assertIsNone(judged(issued + advert.ADVERT_TTL - 1))
        self.assertIn("expired", judged(issued + advert.ADVERT_TTL))
        self.assertIsNone(judged(issued - advert.SKEW))
        self.assertIn("future", judged(issued - advert.SKEW - 1))

    def test_an_advert_dated_in_the_future_is_refused(self):
        info = RemoteWitness(self.w.wsrv[0].url)._get("info")
        now = int(self.w.clock())
        self.assertIn("future", advert.check_advert(info["pk"], info["constellation"], info["version"], info["stamps"],
                                                    info["desk"], info["desk_auth"], now - advert.SKEW - 10))

    def test_an_unbounded_validity_is_refused_even_if_signed(self):
        k = self.w.witnesses[0].kp
        info = RemoteWitness(self.w.wsrv[0].url)._get("info")
        now = int(self.w.clock())
        auth = advert.sign_advert(k, info["constellation"], info["version"], info["stamps"], info["desk"], now,
                                  ttl=advert.MAX_TTL + 1)
        self.assertIn("bounds", advert.check_advert(info["pk"], info["constellation"], info["version"],
                                                    info["stamps"], info["desk"], auth, now))


class Downgrade(AdvertCase):
    def strip(self, info):
        return dict(info, desk_auth=None)

    def test_a_stripped_signature_is_refused_off_loopback_and_over_plain_http(self):
        m = self.mitm(0, self.strip)
        c = RemoteWitness(m.url)
        with mock.patch.object(RemoteWitness, "unsigned_ok", new_callable=mock.PropertyMock, return_value=False):
            out = self.buy([c] + self.w.remote_witnesses()[1:])
        self.assertIn("unsigned", self.assert_untouched(out, 0))

    def test_an_old_witness_without_signatures_is_bought_from_over_loopback_https_or_by_choice(self):
        c = RemoteWitness(self.mitm(0, self.strip).url)
        b = Buyer(self.bob, lambda: None)
        self.assertIsNone(b.advert_problem(c))                        # loopback: nobody is on the path
        with mock.patch.object(RemoteWitness, "unsigned_ok", new_callable=mock.PropertyMock, return_value=False):
            self.assertIsNotNone(b.advert_problem(c))
            self.assertIsNone(Buyer(self.bob, lambda: None, allow_unsigned_desk=True).advert_problem(c))

    def test_unsigned_is_as_authentic_as_the_connection(self):
        for url, ok in (("https://good.example:1", True), ("http://127.0.0.1:1", True), ("http://localhost:1", True),
                        ("http://[::1]:1", True), ("http://good.example:1", False), ("http://10.0.0.5:1", False)):
            with self.subTest(url=url):
                w = RemoteWitness.__new__(RemoteWitness)
                w.url = url
                self.assertEqual(w.unsigned_ok, ok)

    def test_a_bad_signature_is_not_excused_by_loopback_or_the_flag(self):
        m = self.mitm(0, lambda info: dict(info, desk=self.attacker_desk()))
        c = RemoteWitness(m.url)
        self.assertIsNotNone(Buyer(self.bob, lambda: None, allow_unsigned_desk=True).advert_problem(c))

class Challenge(AdvertCase):
    """``/v0/info?nonce=``: the witness signs the buyer's nonce with its advertisement (``desk_fresh``), so a
    captured reply is no answer. A buyer remembers which witnesses answer."""

    NONCE = "ab" * 32

    def test_the_nonce_is_signed_with_the_advertisement_and_only_when_asked(self):
        c = RemoteWitness(self.w.wsrv[0].url)
        plain = c._get("info")
        self.assertNotIn("desk_fresh", plain)
        info = c._get(f"info?nonce={self.NONCE}")
        fresh = info["desk_fresh"]
        self.assertEqual((set(fresh), fresh["nonce"]), ({"nonce", "sig"}, self.NONCE))
        self.assertEqual(set(info["desk_auth"]), {"issued", "expires", "sig"})     # as old buyers require
        args = [info[k] for k in ("pk", "constellation", "version", "stamps", "desk")]
        self.assertIsNone(advert.check_fresh(*args, info["desk_auth"], fresh, self.NONCE))
        self.assertIsNotNone(advert.check_fresh(*args, info["desk_auth"], fresh, "cd" * 32))
        self.assertIsNotNone(advert.check_fresh(*args, info["desk_auth"], dict(fresh, nonce="cd" * 32), "cd" * 32))
        for bad in ("xy" * 32, "ab" * 31, "AB" * 32, ""):
            self.assertNotIn("desk_fresh", c._get(f"info?nonce={bad}"), bad)

    def replaying(self, strip: bool = False):
        """A proxy that records one reply and then, when ``state["on"]``, replays it whatever is asked, as it was
        or (``strip``) without the answer it carried."""
        state = {"on": False, "kept": None}

        def edit(info):
            if not state["on"]:
                state["kept"] = info
                return info
            reply = dict(state["kept"])
            if strip:
                reply.pop("desk_fresh", None)
            return reply
        return self.mitm(0, edit), state

    def test_a_new_purchase_learns_that_the_witness_answers(self):
        out = self.buy(self.w.remote_witnesses())
        self.assertEqual(out["errors"], [])
        self.assertEqual(self.bob.desk_fresh_seen, {x.pk for x in self.w.witnesses})

    def captured(self, strip):
        m, state = self.replaying(strip)
        self.assertEqual(self.buy([RemoteWitness(m.url)] + self.w.remote_witnesses()[1:])["errors"], [])
        state["on"] = True
        c = RemoteWitness(m.url)                      # replayed, still within its 300 s
        self.calls.clear()
        return c

    def test_a_replay_inside_the_window_is_refused_and_the_old_answer_never_excused(self):
        c = self.captured(strip=False)
        out = self.buy([c] + self.w.remote_witnesses()[1:], allow_stale_desk=True)
        self.assertIn("replayed", self.assert_untouched(out, 0))
        self.assertNotIn("quote", [meth for u, meth in self.calls if u == c.desk["url"]])

    def test_a_replay_without_its_answer_is_refused_by_a_buyer_that_has_seen_the_witness_answer(self):
        c = self.captured(strip=True)
        out = self.buy([c] + self.w.remote_witnesses()[1:])
        self.assertIn("current", self.assert_untouched(out, 0))
        self.assertNotIn("quote", [meth for u, meth in self.calls if u == c.desk["url"]])
        # ... unless the operator says so (a witness rolled back to an older build)
        out = self.buy([c] + self.w.remote_witnesses()[1:], allow_stale_desk=True)
        self.assertEqual(out["errors"], [])

    def old_witness(self, i=0):
        """A witness from before the signed "I answer nonces" mark: 300 s of validity, no ``desk_fresh``."""
        kp = self.w.witnesses[i].kp

        def edit(info):
            info = dict(info)
            info.pop("desk_fresh", None)
            info["desk_auth"] = advert.sign_advert(kp, info["constellation"], info["version"], info["stamps"],
                                                   info["desk"], int(self.w.clock()), ttl=advert.ADVERT_TTL)
            return info
        return RemoteWitness(self.mitm(i, edit).url)

    def stripped(self, info):
        info = dict(info)
        info.pop("desk_fresh", None)
        return info

    def test_require_fresh_refuses_a_replay_and_an_old_witness_the_first_time(self):
        c = self.old_witness()
        out = self.buy([c] + self.w.remote_witnesses()[1:], require_fresh_desk=True)
        self.assertIn("current", self.assert_untouched(out, 0))
        # by default an old witness (no answer, and none announced) is bought from as before, and is not remembered
        out = self.buy([c] + self.w.remote_witnesses()[1:])
        self.assertEqual(out["errors"], [])
        self.assertNotIn(self.w.witnesses[0].pk, self.bob.desk_fresh_seen)

    def test_the_first_purchase_refuses_a_stripped_answer_from_a_witness_that_says_it_answers(self):
        """Downgrade: a wallet that has never met the witness is shown a captured advertisement without the
        answer. The signature itself says the witness answers nonces, so silence is not "an old witness"."""
        c = RemoteWitness(self.mitm(0, self.stripped).url)
        self.assertEqual(self.bob.desk_fresh_seen, set())
        out = self.buy([c] + self.w.remote_witnesses()[1:])
        self.assertIn("current", self.assert_untouched(out, 0))
        self.assertNotIn("quote", [meth for u, meth in self.calls if u == c.desk["url"]])
        self.assertEqual(len(self.bob.stamps[self.w.witnesses[1].pk]), 2)       # the other witness is served
        out = self.buy([c] + self.w.remote_witnesses()[1:], allow_stale_desk=True)
        self.assertEqual(out["errors"], [])

    def test_the_mark_cannot_be_removed_or_hidden_by_answering_the_first_request_differently(self):
        def unmark(info):
            info = self.stripped(info)
            a = info["desk_auth"]
            info["desk_auth"] = dict(a, expires=a["issued"] + advert.ADVERT_TTL)   # pretend to be an old witness
            return info
        c = RemoteWitness(self.mitm(0, unmark).url)
        out = self.buy([c] + self.w.remote_witnesses()[1:])
        self.assertIn("signature", self.assert_untouched(out, 0))

        def old_then_stripped(info, seen=[]):      # noqa: B006 - the first reply is genuine and marked
            seen.append(1)
            return info if len(seen) == 1 else self.old_witness_reply(info)
        self.old_witness_reply = lambda info: dict(
            self.stripped(info), desk_auth=advert.sign_advert(self.w.witnesses[0].kp, info["constellation"],
                                                              info["version"], info["stamps"], info["desk"],
                                                              int(self.w.clock()), ttl=advert.ADVERT_TTL))
        # a reply from before the witness was upgraded, shown only when challenged: the mark already seen holds
        c = RemoteWitness(self.mitm(0, old_then_stripped).url)
        out = self.buy([c] + self.w.remote_witnesses()[1:])
        self.assertIn("current", self.assert_untouched(out, 0))

    def test_both_witness_builds_mark_their_adverts(self):
        info = RemoteWitness(self.w.wsrv[0].url)._get("info")
        self.assertEqual(info["desk_auth"]["expires"] - info["desk_auth"]["issued"], advert.FRESH_ADVERT_TTL)
        self.assertNotEqual(advert.FRESH_ADVERT_TTL, advert.ADVERT_TTL)
        self.assertEqual(set(info["desk_auth"]), {"issued", "expires", "sig"})   # older buyers check the keys

    def test_resuming_an_unpaid_quote_challenges_the_witness_before_paying(self):
        clients = self.w.remote_witnesses()
        with mock.patch.object(Buyer, "_pay_ready"):                    # quoted, then the run stops
            self.buy(clients)
        m, state = self.replaying(True)
        c = RemoteWitness(m.url)
        state["kept"] = c._get("info")
        state["on"] = True
        out = self.buy([c] + self.w.remote_witnesses()[1:], resume_only=True)
        self.assertIn("current", self.assert_untouched(out, 0))
        self.assertEqual(len(self.bob.stamps[self.w.witnesses[1].pk]), 2)

    def test_a_wrong_answer_is_never_excused(self):
        def forge(info):
            if "desk_fresh" not in info:
                return info
            return dict(info, desk_fresh=dict(info["desk_fresh"], sig="00" * 64))
        c = RemoteWitness(self.mitm(0, forge).url)
        out = self.buy([c] + self.w.remote_witnesses()[1:], allow_stale_desk=True)
        self.assertIn("signature", self.assert_untouched(out, 0))

    def test_what_the_wallet_learned_survives_a_save(self):
        import tempfile
        from sigil import wallet_store
        self.bob.desk_fresh_seen.add("aa" * 32)
        with tempfile.TemporaryDirectory() as d:
            wallet_store.save(self.bob, d + "/w")
            self.assertEqual(wallet_store.load(d + "/w", self.w.sim).desk_fresh_seen, {"aa" * 32})


if __name__ == "__main__":
    unittest.main()
