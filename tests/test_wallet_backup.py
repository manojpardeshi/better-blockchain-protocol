"""backup / restore: manifest verification, refusal cases, and a working restored wallet."""

import io
import json
import os
import shutil
import tarfile

from sigil import cli, wallet_store
from tests.wallet_cli_case import WalletCase


def rewrite(src, dst, edit):
    """Copy a tar archive, letting ``edit(name, data) -> [(name, data)]`` change members."""
    members = []
    with tarfile.open(src) as t:
        for m in t.getmembers():
            members += edit(m.name, t.extractfile(m).read())
    with tarfile.open(dst, "w") as t:
        for name, data in members:
            ti = tarfile.TarInfo(name)
            ti.size = len(data)
            t.addfile(ti, io.BytesIO(data))


class BackupTests(WalletCase):
    def setUp(self):
        super().setUp()
        self.run_cli("alice", "init", "--home", self.X)
        self.run_cli("bob", "init", "--home", self.X)
        self.usd = self.run_cli("alice", "issue", "USD", "1000")["asset"]
        self.out = self.path("alice.tar")

    def restore_ok(self, name="restored", archive=None):
        return self.run_cli(name, "restore", archive or self.out, offline=True, passphrase=False)

    def test_round_trip_preserves_balance_and_ability_to_pay(self):
        info = self.run_cli("alice", "backup", "--out", self.out)
        self.assertEqual(info["files"], ["dossier.json", "keys.json", "state.json"])
        self.assertTrue(info["encrypted_keys"])
        with tarfile.open(self.out) as t:   # keys are archived as stored: encrypted
            keys = json.loads(t.extractfile("keys.json").read())
        self.assertIn("ct", keys)
        out = self.restore_ok()
        self.assertIn("conflicting transition", out["warning"])
        self.assertIn("keys created after the backup", out["warning"])
        self.assertEqual(self.run_cli("restored", "balance", self.usd, offline=True, passphrase=False)[self.usd], 1000)
        pay = self.pay("restored", "bob", self.usd, 250)
        self.assertEqual(self.run_cli("bob", "receive", pay)["received"][0]["amount"], 250)
        self.assertEqual(self.run_cli("restored", "balance", self.usd, offline=True, passphrase=False)[self.usd], 750)

    def test_plaintext_wallet_needs_explicit_flag(self):
        self.run_cli("plain", "init", "--home", self.X, "--no-encrypt")
        err = self.run_cli("plain", "backup", "--out", self.path("p.tar"), ok=False)
        self.assertIn("not encrypted", err["message"])
        self.assertFalse(os.path.exists(self.path("p.tar")))
        out = self.run_cli("plain", "backup", "--out", self.path("p.tar"), "--allow-plaintext-keys")
        self.assertIn("PLAINTEXT", out["warning"])

    def test_backup_refuses_to_overwrite_or_write_inside_wallet(self):
        self.run_cli("alice", "backup", "--out", self.out)
        self.assertEqual(self.run_cli("alice", "backup", "--out", self.out, ok=False)["error"], "FileExistsError")
        err = self.run_cli("alice", "backup", "--out", os.path.join(self.path("alice"), "x.tar"), ok=False)
        self.assertIn("outside", err["message"])

    def test_restore_refuses_existing_wallet(self):
        self.run_cli("alice", "backup", "--out", self.out)
        before = os.listdir(self.path("bob"))
        err = self.run_cli("bob", "restore", self.out, offline=True, passphrase=False, ok=False)
        self.assertIn("refusing", err["message"])
        self.assertEqual(os.listdir(self.path("bob")), before)
        empty = self.path("empty")
        os.mkdir(empty)
        self.restore_ok("empty")        # an empty directory is fine
        self.assertTrue(wallet_store.exists(empty))
        self.assertEqual(self.run_cli("empty", "restore", self.out, offline=True, passphrase=False,
                                      ok=False)["error"], "CliError")

    def test_path_traversal_and_odd_entries_rejected(self):
        self.run_cli("alice", "backup", "--out", self.out)
        for evil in ("../escape.json", "/abs.json", "sub/dir.json", "..", "a\\b"):
            bad = self.path("bad.tar")
            rewrite(self.out, bad, lambda n, d, evil=evil: [(n, d)] + ([(evil, b"x")] if n == "keys.json" else []))
            err = self.run_cli("r", "restore", bad, offline=True, passphrase=False, ok=False)
            self.assertIn("unsafe", err["message"], evil)
            self.assertFalse(os.path.exists(self.path("r")))
            self.assertFalse(os.path.exists(self.path("escape.json")))

    def test_tampered_archive_rejected(self):
        self.run_cli("alice", "backup", "--out", self.out)
        bad = self.path("bad.tar")
        rewrite(self.out, bad, lambda n, d: [(n, d.replace(b"holdings", b"holdingz") if n == "state.json" else d)])
        err = self.run_cli("r", "restore", bad, offline=True, passphrase=False, ok=False)
        self.assertIn("digest mismatch", err["message"])
        rewrite(self.out, bad, lambda n, d: [] if n == "dossier.json" else [(n, d)])
        self.assertIn("manifest", self.run_cli("r", "restore", bad, offline=True, passphrase=False,
                                               ok=False)["message"])
        rewrite(self.out, bad, lambda n, d: [(n, d)] + ([("extra.json", b"{}")] if n == "keys.json" else []))
        self.assertEqual(self.run_cli("r", "restore", bad, offline=True, passphrase=False, ok=False)["error"],
                         "CliError")
        with open(bad, "wb") as f:
            f.write(b"not a tar")
        self.assertEqual(self.run_cli("r", "restore", bad, offline=True, passphrase=False, ok=False)["error"],
                         "CliError")
        self.assertFalse(os.path.exists(self.path("r")))

    def test_restored_wallet_still_needs_passphrase(self):
        self.run_cli("alice", "backup", "--out", self.out)
        self.restore_ok()
        self.assertEqual(self.run_cli("restored", "address", ok=False, passphrase=False)["error"], "PassphraseError")
        self.run_cli("restored", "address")
