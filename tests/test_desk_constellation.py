"""A desk is believed only for the constellation the stamps are bought for, and by its charter (PAID_STAMPS 15.1).

Red team: the buyer asks for stamps of ``S``; where its directory (or a path attacker over plain http) puts a
member of ``S``, another witness answers, one of a constellation ``T`` of the attacker's own. Its advertisement is
signed, its charter is one the wallet knows (any dossier teaches a wallet charters), and its desk is real. Nothing
may be asked of that desk and nothing paid. Also the opt-in strict mode (``--require-signed-desk``) and the warning
for a desk whose advertisement nobody signed.
"""

import contextlib
import io
import unittest
from unittest import mock

from sigil import cli
from sigil.crypto import KeyPair
from sigil.server import RemoteWitness, WitnessServer
from tests.desk_support import ADMIN, TOKEN, free_port
from tests.test_desk_advert import AdvertCase


class OtherConstellation(AdvertCase):
    N = 1

    def attacker(self) -> str:
        """A stamped constellation ``T`` of one witness with a working desk; returns the witness's URL."""
        w = self.w
        T = w.sim.create_constellation("attacker", 1, stamps=True, stamp_bits=1024)
        i = w.n
        w.n += 1
        w.witnesses = list(w.witnesses) + w.sim.all_witnesses(T)
        w.keys.append(KeyPair.generate())
        w.ports.append(free_port())
        w.prices.append(5)
        w.servers.append(None)
        server = WitnessServer(w.witnesses[i], stamp_token=TOKEN, admin_token=ADMIN, desk=w.advert(i)).start()
        self.addCleanup(server.stop)
        w.wsrv.append(server)
        import os
        from sigil import Wallet, wallet_store
        wdir = os.path.join(w.dir, f"desk-wallet-{i}")
        wallet = Wallet("thief", w.sim, w.H, clock=w.clock)
        wallet.on_pledge = lambda x, d=wdir: wallet_store.save(x, d)
        wallet_store.save(wallet, wdir)
        w.wallets.append(wallet)
        w.desks.append(w._make_desk(i))
        w._first_serve(i)
        return server.url

    def assert_nothing_paid(self, out):
        self.assertEqual(out["payments"], [])
        self.assertEqual(self.bob.stamps, {})
        self.assertEqual(self.bob.balance(self.w.asset), self.before)
        self.assertEqual(self.calls, [], "nothing was asked of any desk")
        self.assertEqual(len(out["errors"]), 1, out["errors"])
        self.assertFalse(out["errors"][0]["paid"])
        return out["errors"][0]["error"]

    def test_a_signed_desk_of_another_constellation_is_not_paid(self):
        url = self.attacker()
        self.before = self.bob.balance(self.w.asset)
        out = self.buy([RemoteWitness(url)])
        self.assertIn("not a member", self.assert_nothing_paid(out))

    def test_nor_asked_for_the_starter_allowance(self):
        url = self.attacker()
        self.before = self.bob.balance(self.w.asset)
        out = self.buy([RemoteWitness(url)], starter=True)
        self.assertIn("not a member", self.assert_nothing_paid(out))

    def test_nor_is_an_unsigned_one_that_claims_the_constellation_with_a_key_its_charter_does_not_name(self):
        url = self.attacker()
        S, stranger = self.w.S, KeyPair.generate().pk
        m = self.mitm_url(url, lambda info: dict(info, pk=stranger, constellation=S, desk_auth=None))
        self.before = self.bob.balance(self.w.asset)
        out = self.buy([RemoteWitness(m.url)])
        self.assertIn("not a member", self.assert_nothing_paid(out))

    def mitm_url(self, url, edit):
        from tests.test_desk_advert import Mitm
        m = Mitm(url, edit)
        self.addCleanup(m.stop)
        return m


class RequireSignedDesk(AdvertCase):
    N = 1

    def unsigned(self):
        m = self.mitm(0, lambda info: {k: v for k, v in info.items() if k not in ("desk_auth", "desk_fresh")})
        return [RemoteWitness(m.url)]

    def test_by_default_an_unsigned_desk_on_loopback_is_bought_from_with_a_warning(self):
        out = self.buy(self.unsigned())
        self.assertEqual(out["errors"], [])
        self.assertEqual(len(self.bob.stamps[self.w.witnesses[0].pk]), 2)
        self.assertEqual(len(out["desk_warnings"]), 1)
        self.assertIn("not signed", out["desk_warnings"][0])

    def test_strict_refuses_it_whatever_else_is_allowed(self):
        for kw in ({}, {"allow_unsigned_desk": True}, {"starter": True}):
            with self.subTest(kw=kw):
                out = self.buy(self.unsigned(), require_signed_desk=True, **kw)
                self.assertIn("--require-signed-desk", out["errors"][0]["error"])
                self.assertEqual((out["payments"], self.calls, self.bob.stamps), ([], [], {}))

    def test_strict_buys_from_a_signed_desk_and_there_is_no_warning(self):
        out = self.buy(self.w.remote_witnesses(), require_signed_desk=True)
        self.assertEqual(out["errors"], [])
        self.assertNotIn("desk_warnings", out)

    def test_a_starter_over_cleartext_by_choice_is_warned_about(self):
        with mock.patch("sigil.stampdesk_client.cleartext_off_machine", return_value=True):
            out = self.buy(self.w.remote_witnesses(), starter=True, allow_insecure_starter=True)
        self.assertEqual(out["errors"], [])
        self.assertIn("plain http", out["desk_warnings"][0])

    def test_the_command_line_passes_the_flag_and_prints_the_warnings(self):
        for command, function in (("buy-stamps cid 1", "buy_stamps"), ("refund-stamps cid", "refund_stamps")):
            with self.subTest(command=command):
                seen = {}

                def fake(*a, **kw):
                    seen.update(kw)
                    return {"desk_warnings": ["the desk is not signed"], "errors": []}
                args = cli.parser().parse_args(["--wallet", "w", *command.split(), "--require-signed-desk"])
                err = io.StringIO()
                with mock.patch(f"sigil.stampdesk_client.{function}", fake), mock.patch.object(cli, "_load"), \
                        contextlib.redirect_stderr(err):
                    args.fn(args)
                self.assertTrue(seen["require_signed_desk"])
                self.assertIn("warning: the desk is not signed", err.getvalue())


if __name__ == "__main__":
    unittest.main()
