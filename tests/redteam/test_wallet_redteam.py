"""Red-team pass over the wallet directory and CLI (docs/AI_THREAT_MODEL.md "Pass 2", WAL-n)."""

import io
import json
import os
import tarfile
import unittest

from sigil import cli, wallet_store
from tests.wallet_cli_case import PASS, WalletCase


def tar_of(path, members):
    """A tar of ``[(TarInfo, bytes or None)]`` written with no safety net."""
    with tarfile.open(path, "w") as t:
        for ti, data in members:
            t.addfile(ti, io.BytesIO(data) if data is not None else None)


class Wal1HugeArchiveMember(WalletCase):
    """WAL-1: ``restore`` read every archive member into memory with no size bound, and a GNU sparse member
    of a few hundred bytes expands to whatever size its header claims."""

    def setUp(self):
        super().setUp()
        self.run_cli("alice", "init", "--home", self.X)
        self.out = self.path("alice.tar")
        self.run_cli("alice", "backup", "--out", self.out)

    @staticmethod
    def sparse_header(name: str, real_size: int) -> bytes:
        h = bytearray(512)
        h[0:len(name)] = name.encode()
        h[100:108] = b"0000600\0"
        h[108:116] = h[116:124] = b"0000000\0"
        h[124:136] = b"00000000000\0"          # stored size: nothing
        h[136:148] = b"00000000000\0"
        h[156:157] = b"S"                      # GNU sparse
        h[257:265] = b"ustar  \0"              # GNU magic
        h[483:495] = format(real_size, "011o").encode() + b"\0"   # realsize
        h[148:156] = b"        "
        h[148:156] = format(sum(h), "06o").encode() + b"\0 "
        return bytes(h)

    def test_a_sparse_member_is_refused_before_it_is_expanded(self):
        evil = self.path("sparse.tar")
        with open(evil, "wb") as f:
            f.write(self.sparse_header("keys.json", 1 << 40) + b"\0" * 1024)
        err = self.run_cli("restored", "restore", evil, offline=True, passphrase=False, ok=False)
        self.assertIn("archive", err["message"])
        self.assertFalse(os.path.exists(self.path("restored")))

    def test_an_oversized_regular_member_is_refused(self):
        evil = self.path("big.tar")
        ti = tarfile.TarInfo("dossier.json")
        ti.size = (1 << 30) + 1
        with open(evil, "wb") as f:           # the header alone: the claimed size is what is judged
            f.write(ti.tobuf(tarfile.GNU_FORMAT))
        err = self.run_cli("restored", "restore", evil, offline=True, passphrase=False, ok=False)
        self.assertIn("archive", err["message"])


class Wal2ArchiveEntries(WalletCase):
    """Properties (CHECKED, HOLDS): symlinks, hard links, devices, absolute and parent paths, duplicate names
    and control files are all refused, and nothing is created."""

    def setUp(self):
        super().setUp()
        self.run_cli("alice", "init", "--home", self.X)
        self.out = self.path("alice.tar")
        self.run_cli("alice", "backup", "--out", self.out)
        with tarfile.open(self.out) as t:
            self.good = [(m, t.extractfile(m).read()) for m in t.getmembers()]

    def refuse(self, extra):
        evil = self.path("evil.tar")
        tar_of(evil, self.good + extra)
        err = self.run_cli("restored", "restore", evil, offline=True, passphrase=False, ok=False)
        self.assertFalse(os.path.lexists(self.path("restored")))
        return err["message"]

    def entry(self, name, type_, linkname="", data=b""):
        ti = tarfile.TarInfo(name)
        ti.type, ti.linkname, ti.size = type_, linkname, len(data)
        if type_ in (tarfile.CHRTYPE, tarfile.BLKTYPE):
            ti.devmajor, ti.devminor = 1, 3
        return ti, data if type_ == tarfile.REGTYPE else None

    def test_odd_entries_are_refused(self):
        for label, e in {
            "symlink": self.entry("link", tarfile.SYMTYPE, "/etc/passwd"),
            "hardlink": self.entry("hard", tarfile.LNKTYPE, "keys.json"),
            "chardev": self.entry("dev", tarfile.CHRTYPE),
            "blockdev": self.entry("blk", tarfile.BLKTYPE),
            "fifo": self.entry("fifo", tarfile.FIFOTYPE),
            "directory": self.entry("sub", tarfile.DIRTYPE),
            "absolute": self.entry("/tmp/x", tarfile.REGTYPE, data=b"x"),
            "parent": self.entry("../x", tarfile.REGTYPE, data=b"x"),
            "nested": self.entry("a/b", tarfile.REGTYPE, data=b"x"),
            "lock": self.entry(".lock", tarfile.REGTYPE, data=b"x"),
            "tmp": self.entry(".tmp-1", tarfile.REGTYPE, data=b"x"),
            "dotdot": self.entry("..", tarfile.REGTYPE, data=b"x"),
        }.items():
            with self.subTest(label):
                self.assertIn("archive", self.refuse([e]))

    def test_a_duplicate_member_is_refused(self):
        ti, data = self.good[1]
        self.assertIn("archive", self.refuse([(ti, data)]))


class Wal3LockAliases(WalletCase):
    """Property (CHECKED, HOLDS): the wallet lock is the directory's, not the path's: a symlink to the
    directory, a relative path and a ``..`` spelling all meet the same lock."""

    def test_every_spelling_of_the_directory_meets_the_same_lock(self):
        self.run_cli("alice", "init", "--home", self.X)
        real = self.path("alice")
        os.symlink(real, self.path("alias"))
        os.makedirs(self.path("sub"))
        spellings = [self.path("alias"), os.path.join(self.path("sub"), "..", "alice"), real + "/"]
        with wallet_store.wallet_lock(real):
            for s in spellings:
                with self.subTest(s):
                    err = self.run_cli("x", "address", ok=False, wallet=s)
                    self.assertEqual(err["error"], "WalletBusy")


class Wal4ReadOnlyCommands(WalletCase):
    """Property (CHECKED, HOLDS): the commands outside ``STATE_CHANGING`` write nothing to the wallet directory
    (not even a refreshed timestamp), encrypted or not."""

    def snapshot(self, who):
        d = self.path(who)
        return {n: (os.stat(os.path.join(d, n)).st_mtime_ns, open(os.path.join(d, n), "rb").read())
                for n in sorted(os.listdir(d))}

    def test_read_only_commands_leave_the_directory_untouched(self):
        for who, extra in (("enc", []), ("plain", ["--no-encrypt"])):
            self.run_cli(who, "init", "--home", self.X, *extra)
            self.run_cli(who, "issue", "USD", "100")
            before = self.snapshot(who)
            for argv in (["balance"], ["assets"], ["pending"], ["export-dossier"], ["releases"], ["check-home", self.X]):
                with self.subTest(who=who, cmd=argv[0]):
                    self.run_cli(who, *argv, passphrase=False)
                    self.assertEqual(self.snapshot(who), before)
            missing = os.path.join(self.path(who), "..", "missing.json")
            for argv in (["export-desk-evidence", "--out", missing],          # nothing to export: refused
                         ["verify-desk-evidence", "--registry", missing, missing]):
                with self.subTest(who=who, cmd=argv[0]):
                    self.run_cli(who, *argv, ok=False, passphrase=False)
                    self.assertEqual(self.snapshot(who), before)
        read_only = {"balance", "assets", "pending", "export-dossier", "export-desk-evidence", "verify-desk-evidence",
                     "check-home", "releases"}
        self.assertEqual({a for a in cli.parser()._subparsers._group_actions[0].choices} - cli.STATE_CHANGING - {"init", "restore"},
                         read_only, "a new command must be listed as state-changing or covered here")


class Wal5KeysSwap(WalletCase):
    """WAL-5: nothing tied keys.json to the rest of the wallet. Replace an encrypted keys.json with a plaintext
    one (or restore a stale one) and the wallet loaded as if nothing were wrong: its holdings were unspendable,
    and every address it then handed out was backed by a key kept in plaintext."""

    def setUp(self):
        super().setUp()
        self.run_cli("alice", "init", "--home", self.X)
        self.usd = self.run_cli("alice", "issue", "USD", "100")["asset"]
        self.keys = os.path.join(self.path("alice"), wallet_store.KEYS)

    def test_an_encrypted_wallet_does_not_load_with_a_plaintext_keys_file(self):
        with open(self.keys, "w") as f:
            json.dump({}, f)                            # the attacker's own (empty) key set, in the clear
        for argv in (["address"], ["balance"]):
            err = self.run_cli("alice", *argv, ok=False)
            self.assertIn("keys", err["message"])
        self.assertEqual(json.load(open(self.keys)), {}, "nothing was written back")

    def test_a_plaintext_copy_of_the_right_keys_is_refused_too(self):
        """Mutation check: the first test above is also caught by the missing-key check, so it did not pin the
        rule that a wallet recorded as encrypted never loads a plaintext keys file, whatever it holds."""
        self.run_cli("alice", "address")
        w = wallet_store.load(self.path("alice"), cli._network(self.directory), PASS)
        with open(self.keys, "w") as f:
            json.dump(dict(w.seeds), f)                  # every key the wallet has, in the clear
        self.assertTrue(w.seeds)
        err = self.run_cli("alice", "balance", self.usd, ok=False)
        self.assertIn("keys", err["message"])
        self.assertNotIn("ct", json.load(open(self.keys)), "nothing was written back")

    def test_a_stale_keys_file_missing_a_key_a_holding_needs_is_refused(self):
        self.run_cli("alice", "address")                 # a key is created and given out
        stale = json.load(open(self.keys))
        self.assertIn("ct", stale)
        # an encrypted file from a wallet that held none of this wallet's keys
        self.run_cli("other", "init", "--home", self.X)
        os.replace(os.path.join(self.path("other"), wallet_store.KEYS), self.keys)
        err = self.run_cli("alice", "balance", self.usd, ok=False)
        self.assertIn("keys", err["message"])

    def test_a_missing_unneeded_key_is_tolerated(self):
        """A key the wallet no longer needs (a retired quote address of the desk) may be gone."""
        w = wallet_store.load(self.path("alice"), cli._network(self.directory), PASS)
        kp = w.fresh_key()
        wallet_store.save(w, self.path("alice"))
        w.keys.pop(kp.pk)
        w.seeds.pop(kp.pk)
        wallet_store.save(w, self.path("alice"))
        os.utime(self.path("alice"))
        again = wallet_store.load(self.path("alice"), cli._network(self.directory), PASS)
        self.assertNotIn(kp.pk, again.keys)

    def test_encrypt_keys_still_upgrades_a_plaintext_wallet(self):
        self.run_cli("plain", "init", "--home", self.X, "--no-encrypt")
        self.run_cli("plain", "encrypt-keys")
        self.run_cli("plain", "address")


class Wal6PassphraseHygiene(WalletCase):
    """Properties (CHECKED, HOLDS) and WAL-6: the passphrase never appears in output or errors."""

    def test_wrong_passphrase_error_does_not_echo_it(self):
        self.run_cli("alice", "init", "--home", self.X)
        bad = self.path("bad.txt")
        with open(bad, "w") as f:
            f.write("s3cret-guess-xyz\n")
        out, err = io.StringIO(), io.StringIO()
        from contextlib import redirect_stderr
        with redirect_stderr(err):
            code = cli.main(["--wallet", self.path("alice"), "--directory", self.directory,
                             "--passphrase-file", bad, "address"], out=out)
        self.assertEqual(code, 1)
        self.assertNotIn("s3cret-guess-xyz", err.getvalue() + out.getvalue())

    def test_a_non_utf8_passphrase_file_does_not_leak_a_byte_into_the_error(self):
        self.run_cli("alice", "init", "--home", self.X)
        bad = self.path("bad.bin")
        with open(bad, "wb") as f:
            f.write(b"secret\xfe\xfdtail\n")
        out, err = io.StringIO(), io.StringIO()
        from contextlib import redirect_stderr
        with redirect_stderr(err):
            code = cli.main(["--wallet", self.path("alice"), "--directory", self.directory,
                             "--passphrase-file", bad, "address"], out=out)
        self.assertEqual(code, 1)
        text = err.getvalue()
        for leaked in ("0xfe", "0xfd", "position", "secret"):
            self.assertNotIn(leaked, text)

    def test_trailing_newline_is_handled_alike_on_create_and_open(self):
        from tests.wallet_cli_case import PASS as P
        for ending in ("", "\n", "\r\n"):
            who = "w" + str(len(ending))
            pw = self.path(who + ".pw")
            with open(pw, "w", newline="") as f:
                f.write(P + ending)
            out = io.StringIO()
            args = ["--wallet", self.path(who), "--directory", self.directory, "--passphrase-file", pw]
            self.assertEqual(cli.main([*args, "init", "--home", self.X], out=out), 0)
            for other in ("", "\n", "\r\n"):
                if other == ending:
                    continue
                with open(pw, "w", newline="") as f:
                    f.write(P + other)
                self.assertEqual(cli.main([*args, "address"], out=io.StringIO()), 0, repr((ending, other)))


if __name__ == "__main__":
    unittest.main()


class Dos1BondFileLimits(unittest.TestCase):
    """DOS-1: a bond file's dossier is a stranger's and meets the policy Limits like any other."""

    def test_oversized_bond_file_is_refused_before_parsing(self):
        import tempfile

        from sigil.validate import Limits
        lim = Limits()
        with tempfile.TemporaryDirectory() as d:
            p = os.path.join(d, "bond.json")
            with open(p, "w") as f:
                f.write('{"ref": {}, "dossier": {"pad": "' + "x" * (lim.max_bytes + 10) + '"}}')
            with self.assertRaises(cli.CliError):
                cli._load_entry(p, lim)

    def test_the_file_size_is_judged_before_the_file_is_read(self):
        """Mutation check: a file over the limit whose dossier part is small is caught by the file-size check alone."""
        import tempfile

        from sigil.validate import Limits
        lim = Limits()
        with tempfile.TemporaryDirectory() as d:
            p = os.path.join(d, "bond.json")
            with open(p, "w") as f:
                f.write('{"ref": {}, "dossier": {"transitions": {}, "seals": {}, "charters": {}}, "pad": "'
                        + "x" * (lim.max_bytes + 10) + '"}')
            with self.assertRaises(cli.CliError) as e:
                cli._load_entry(p, lim)
            self.assertIn("max_bytes", str(e.exception))

    def test_the_dossier_is_parsed_under_the_limits_whatever_the_file_size(self):
        """Mutation check: a compact file just under the limit whose dossier, as parsed and re-serialised,
        is over it is caught by ``Dossier.from_json``'s own size check."""
        import tempfile

        from sigil.validate import Limits
        lim = Limits()
        with tempfile.TemporaryDirectory() as d:
            p = os.path.join(d, "bond.json")
            n = int(lim.max_bytes * 0.92 / 2)             # "1," per element: 2 bytes compact, 3 once re-serialised
            with open(p, "w") as f:
                f.write('{"ref":{},"dossier":{"transitions":{},"seals":{},"charters":{},"pad":[' + ",".join(["1"] * n) + "]}}")
            self.assertLess(os.path.getsize(p), lim.max_bytes)
            with self.assertRaises(cli.CliError) as e:
                cli._load_entry(p, lim)
            self.assertIn("max_bytes", str(e.exception))
