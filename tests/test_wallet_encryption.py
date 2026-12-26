"""Encrypted key file: round trip, wrong passphrase, tampering, migration, lazy decryption."""

import json
import os
import stat
from unittest import mock

from sigil import cli, wallet_store
from tests.wallet_cli_case import PASS, WalletCase


DEFAULT_LOG_N = wallet_store.KDF_LOG_N   # captured before setUp lowers it for speed


def read(path):
    with open(path) as f:
        return f.read()


class EncryptionTests(WalletCase):
    def test_default_kdf_is_strong(self):
        self.assertGreaterEqual(DEFAULT_LOG_N, 15)
        self.assertEqual((wallet_store.KDF_R, wallet_store.KDF_P), (8, 1))

    def test_seal_open_round_trip_and_aad_binding(self):
        ks = wallet_store.KeyStore.new("pw")
        seeds = {"aa": "11" * 32}
        env = json.loads(wallet_store.seal_seeds(seeds, ks))
        self.assertEqual((env["v"], env["kdf"], env["cipher"]), (1, "scrypt", "chacha20poly1305"))
        self.assertEqual(wallet_store.open_seeds(env, "pw")[0], seeds)
        for field, value in (("salt", "00" * 16), ("pks", ["bb"]), ("n", env["n"] * 2)):
            bad = dict(env, **{field: value})
            with self.assertRaises(wallet_store.PassphraseError):
                wallet_store.open_seeds(bad, "pw")
        with self.assertRaises(wallet_store.PassphraseError):
            wallet_store.open_seeds(env, None)

    def test_init_encrypts_and_never_stores_seeds_in_clear(self):
        out = self.run_cli("a", "init", "--home", self.X)
        self.assertTrue(out["encrypted"])
        self.run_cli("a", "address")
        raw = read(self.keys_file("a"))
        env = json.loads(raw)
        self.assertEqual(len(env["pks"]), 1)
        self.assertEqual(stat.S_IMODE(os.stat(self.keys_file("a")).st_mode), 0o600)
        w = wallet_store.load(self.path("a"), self.sim, PASS)
        for seed in w.seeds.values():
            for name in os.listdir(self.path("a")):
                self.assertNotIn(seed, read(os.path.join(self.path("a"), name)))

    def test_passphrase_sources_and_order(self):
        self.run_cli("a", "init", "--home", self.X, passphrase=False)  # no source: plaintext fallback
        self.run_cli("a", "encrypt-keys")
        # env var works with no file ...
        os.environ["SIGIL_WALLET_PASSPHRASE"] = PASS
        self.run_cli("a", "address", passphrase=False)
        # ... and the file takes precedence over a wrong env var
        os.environ["SIGIL_WALLET_PASSPHRASE"] = "wrong"
        self.run_cli("a", "address")
        self.assertEqual(self.run_cli("a", "address", ok=False, passphrase=False)["error"], "PassphraseError")

    def test_tty_prompt_with_confirmation(self):
        with mock.patch.object(cli, "_can_prompt", return_value=True), \
                mock.patch.object(cli.getpass, "getpass", side_effect=[PASS, PASS]) as gp:
            out = self.run_cli("a", "init", "--home", self.X, passphrase=False)
        self.assertTrue(out["encrypted"])
        self.assertEqual(gp.call_count, 2)
        with mock.patch.object(cli, "_can_prompt", return_value=True), \
                mock.patch.object(cli.getpass, "getpass", side_effect=[PASS, "typo"]):
            err = self.run_cli("b", "init", "--home", self.X, passphrase=False, ok=False)
        self.assertIn("do not match", err["message"])
        self.assertFalse(wallet_store.exists(self.path("b")))

    def test_no_prompt_fallback_warns_and_no_encrypt_is_explicit(self):
        out = self.run_cli("a", "init", "--home", self.X, passphrase=False)
        self.assertFalse(out["encrypted"])
        self.assertIn("UNENCRYPTED", out["warning"])
        out = self.run_cli("b", "init", "--home", self.X, "--no-encrypt")
        self.assertFalse(out["encrypted"])
        self.assertNotIn("warning", out)
        self.assertFalse(wallet_store.keys_encrypted(self.path("b")))
        os.environ["SIGIL_REQUIRE_ENCRYPTION"] = "1"
        self.assertEqual(self.run_cli("c", "init", "--home", self.X, passphrase=False, ok=False)["error"],
                         "PassphraseError")
        self.assertFalse(wallet_store.exists(self.path("c")))

    def test_wrong_passphrase_is_clean_error_and_wallet_untouched(self):
        self.run_cli("a", "init", "--home", self.X)
        before = {n: read(os.path.join(self.path("a"), n)) for n in os.listdir(self.path("a"))}
        bad = self.path("bad.txt")
        with open(bad, "w") as f:
            f.write("nope")
        out, err = self.run_cli_raw("a", "--passphrase-file", bad, "address")
        self.assertEqual(json.loads(err)["error"], "PassphraseError")
        self.assertNotIn("Traceback", err)
        after = {n: read(os.path.join(self.path("a"), n)) for n in os.listdir(self.path("a"))
                 if n != wallet_store.LOCK}
        self.assertEqual({k: v for k, v in before.items() if k != wallet_store.LOCK}, after)

    def run_cli_raw(self, who, *argv):
        import io
        from contextlib import redirect_stderr
        out, err = io.StringIO(), io.StringIO()
        with redirect_stderr(err):
            code = cli.main(["--wallet", self.path(who), "--directory", self.directory, *argv], out=out)
        self.assertEqual(code, 1)
        return out.getvalue(), err.getvalue()

    def test_tampered_ciphertext_rejected(self):
        self.run_cli("a", "init", "--home", self.X)
        self.run_cli("a", "address")
        env = json.loads(read(self.keys_file("a")))
        ct = bytearray(bytes.fromhex(env["ct"]))
        ct[0] ^= 1
        env["ct"] = ct.hex()
        with open(self.keys_file("a"), "w") as f:
            json.dump(env, f)
        self.assertEqual(self.run_cli("a", "address", ok=False)["error"], "PassphraseError")

    def test_plaintext_wallet_loads_and_migrates(self):
        self.run_cli("a", "init", "--home", self.X, "--no-encrypt")
        self.run_cli("a", "address")
        self.run_cli("a", "address", passphrase=False)          # plaintext needs no passphrase
        plain = json.loads(read(self.keys_file("a")))
        self.assertEqual(len(plain), 2)
        out = self.run_cli("a", "encrypt-keys")
        self.assertEqual(out["keys"], len(plain))
        self.assertTrue(wallet_store.keys_encrypted(self.path("a")))
        self.assertEqual(wallet_store.load(self.path("a"), self.sim, PASS).seeds, plain)
        self.assertEqual(self.run_cli("a", "encrypt-keys", ok=False)["error"], "CliError")

    def test_change_passphrase(self):
        self.run_cli("a", "init", "--home", self.X)
        self.run_cli("a", "address")
        seeds = wallet_store.load(self.path("a"), self.sim, PASS).seeds
        new = self.path("new.txt")
        with open(new, "w") as f:
            f.write("second passphrase")
        self.run_cli("a", "change-passphrase", "--new-passphrase-file", new)
        self.assertEqual(self.run_cli("a", "address", ok=False)["error"], "PassphraseError")
        self.assertEqual(wallet_store.load(self.path("a"), self.sim, "second passphrase").seeds, seeds)
        # wrong old passphrase leaves the file untouched
        before = read(self.keys_file("a"))
        self.run_cli("a", "change-passphrase", "--new-passphrase-file", new, ok=False)
        self.assertEqual(read(self.keys_file("a")), before)

    def test_read_only_commands_need_no_passphrase(self):
        self.run_cli("a", "init", "--home", self.X)
        usd = self.run_cli("a", "issue", "USD", "100")["asset"]
        self.assertEqual(self.run_cli("a", "balance", usd, offline=True, passphrase=False), {usd: 100})
        self.assertEqual(self.run_cli("a", "assets", offline=True, passphrase=False)[0]["name"], "USD")
        self.assertEqual(self.run_cli("a", "pending", offline=True, passphrase=False), {"pending": []})
        self.assertIn("transitions", self.run_cli("a", "export-dossier", passphrase=False))
        self.assertEqual(self.run_cli("a", "address", ok=False, passphrase=False)["error"], "PassphraseError")

    def test_encrypted_pay_and_receive(self):
        self.run_cli("alice", "init", "--home", self.X)
        self.run_cli("bob", "init", "--home", self.X)
        usd = self.run_cli("alice", "issue", "USD", "1000")["asset"]
        pay = self.pay("alice", "bob", usd, 300)
        self.assertEqual(self.run_cli("bob", "receive", pay)["received"][0]["amount"], 300)
        self.assertEqual(self.run_cli("alice", "balance", usd, offline=True, passphrase=False)[usd], 700)
        self.assertEqual(self.run_cli("bob", "balance", usd, offline=True, passphrase=False)[usd], 300)
        # bob can spend what he received
        back = self.pay("bob", "alice", usd, 50, "back.json")
        self.run_cli("alice", "receive", back)
        self.assertEqual(self.run_cli("alice", "balance", usd, offline=True, passphrase=False)[usd], 750)
        for who in ("alice", "bob"):
            self.assertTrue(wallet_store.keys_encrypted(self.path(who)))
