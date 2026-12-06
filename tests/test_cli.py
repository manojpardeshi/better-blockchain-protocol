"""The command-line wallet, driven against witnesses served over real HTTP."""

import io
import json
import os
import stat
import tempfile
import unittest
from contextlib import redirect_stderr
from pathlib import Path
from unittest import mock

from sigil import Network, cli, model, wallet_store
from sigil.server import RemoteNetwork, WitnessServer
from sigil.wallet import SealFailed


class CliTests(unittest.TestCase):
    def setUp(self):
        self.sim = Network()
        self.X = self.sim.create_constellation("orion")
        self.servers = [WitnessServer(w).start() for w in self.sim.all_witnesses(self.X)]
        self.addCleanup(lambda: [s.stop() for s in self.servers])
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.d = tmp.name
        self.directory = os.path.join(self.d, "directory.json")
        with open(self.directory, "w") as f:
            json.dump({"constellations": {self.X: [s.url for s in self.servers]}}, f)

    def path(self, name):
        return os.path.join(self.d, name)

    def run_cli(self, who, *argv, ok=True):
        out, err = io.StringIO(), io.StringIO()
        with redirect_stderr(err):
            code = cli.main(["--wallet", self.path(who), "--directory", self.directory, *argv], out=out)
        self.assertEqual(code == 0, ok, err.getvalue())
        return json.loads(out.getvalue()) if ok else json.loads(err.getvalue())

    def address_file(self, who):
        addr = self.run_cli(who, "address")
        p = self.path(f"{who}-addr-{addr['salt'][:8]}.json")
        with open(p, "w") as f:
            json.dump(addr, f)
        return p

    def balance(self, who, asset):
        return self.run_cli(who, "balance", asset)[asset]

    def test_init_preserves_partial_or_existing_wallet_directory(self):
        partial = self.path("partial")
        os.mkdir(partial)
        keys = os.path.join(partial, wallet_store.KEYS)
        dossier = os.path.join(partial, wallet_store.DOSSIER)
        with open(keys, "w") as f:
            f.write("recoverable old keys")
        with open(dossier, "w") as f:
            f.write("recoverable old dossier")

        error = self.run_cli("partial", "init", "--home", self.X, ok=False)
        self.assertEqual(error["error"], "CliError")
        self.assertIn("not empty", error["message"])
        with open(keys) as f:
            self.assertEqual(f.read(), "recoverable old keys")
        with open(dossier) as f:
            self.assertEqual(f.read(), "recoverable old dossier")
        self.assertFalse(os.path.exists(os.path.join(partial, wallet_store.STATE)))

        empty = self.path("empty")
        os.mkdir(empty)
        self.run_cli("empty", "init", "--home", self.X)
        self.assertFalse(os.path.exists(os.path.join(empty, ".init.lock")))
        self.assertEqual(self.run_cli("empty", "init", "--home", self.X, ok=False)["error"], "CliError")

    def test_init_rejects_wallet_directory_symlink(self):
        target = self.path("target")
        os.mkdir(target)
        os.symlink(target, self.path("linked"))
        self.assertEqual(self.run_cli("linked", "init", "--home", self.X, ok=False)["error"], "CliError")
        self.assertEqual(os.listdir(target), [])

    def test_alice_bob_carol(self):
        for who in ("alice", "bob", "carol"):
            self.run_cli(who, "init", "--home", self.X, "--name", who)
        asset = self.run_cli("alice", "issue", "USD", "1000")["asset"]
        self.assertEqual(self.run_cli("alice", "assets"), [{"asset": asset, "name": "USD", "balance": 1000}])

        pay1 = self.path("pay1.json")
        r = self.run_cli("alice", "pay", self.address_file("bob"), asset, "300", "--out", pay1)
        self.assertEqual(r["balance"], 700)
        got = self.run_cli("bob", "receive", pay1, "--deep")
        self.assertEqual(got["received"], [{"asset": asset, "amount": 300, "home": self.X}])

        # Receiving the same payment again is an idempotent no-op.
        self.assertTrue(self.run_cli("bob", "receive", pay1)["already"])
        self.assertEqual(self.balance("bob", asset), 300)

        pay2 = self.path("pay2.json")
        self.run_cli("bob", "pay", self.address_file("carol"), asset, "120", "--out", pay2)
        self.run_cli("carol", "receive", pay2)
        self.assertEqual([self.balance(w, asset) for w in ("alice", "bob", "carol")], [700, 180, 120])

        # Bob has since spent the parcel of pay1: replaying it is rejected (sigil consumed).
        self.assertEqual(self.run_cli("bob", "receive", pay1, ok=False)["error"], "InvalidDossier")

        # State survives a reload with a fresh network client.
        w = wallet_store.load(self.path("carol"), RemoteNetwork({self.X: [s.url for s in self.servers]}))
        self.assertEqual(w.balance(asset), 120)
        self.assertEqual(self.run_cli("carol", "export-dossier")["transitions"].keys(),
                         json.loads(w.dossier.to_json())["transitions"].keys())
        mode = stat.S_IMODE(os.stat(os.path.join(self.path("carol"), wallet_store.KEYS)).st_mode)
        self.assertEqual(mode, 0o600)

        # Carol can spend what she received after reloading.
        pay3 = self.path("pay3.json")
        self.run_cli("carol", "pay", self.address_file("alice"), asset, "20", "--out", pay3)
        self.run_cli("alice", "receive", pay3)
        self.assertEqual(self.balance("alice", asset), 720)

    def test_tampered_payment_rejected(self):
        for who in ("alice", "bob"):
            self.run_cli(who, "init", "--home", self.X)
        asset = self.run_cli("alice", "issue", "USD", "100")["asset"]
        pay = self.path("pay.json")
        self.run_cli("alice", "pay", self.address_file("bob"), asset, "10", "--out", pay)
        with open(pay) as f:
            obj = json.load(f)
        tid = obj["refs"][0]["tx"]
        obj["dossier"]["transitions"][tid]["body"]["outputs"][0]["amount"] = 99
        bad = self.path("bad.json")
        with open(bad, "w") as f:
            json.dump(obj, f)
        self.run_cli("bob", "receive", bad, ok=False)
        self.assertEqual(self.balance("bob", asset), 0)
        with open(bad, "w") as f:
            f.write("{not json")
        self.assertEqual(self.run_cli("bob", "receive", bad, ok=False)["error"], "CliError")
        self.run_cli("bob", "receive", pay)
        self.assertEqual(self.balance("bob", asset), 10)

    def test_capped_mint_persists_and_minted_coins_can_be_paid(self):
        self.run_cli("alice", "init", "--home", self.X)
        self.run_cli("bob", "init", "--home", self.X)
        issued = self.run_cli("alice", "issue", "GOLD", "10", "--mint-cap", "5")
        asset = issued["asset"]
        right = model.MINT_PREFIX + asset
        self.assertEqual((issued["supply"], issued["mint_cap"]), (10, 5))
        self.assertEqual((self.balance("alice", asset), self.balance("alice", right)), (10, 5))

        first = self.run_cli("alice", "mint", asset, "3")
        self.assertEqual((first["amount"], first["balance"], first["remaining_mint_cap"]), (3, 13, 2))
        self.assertIn(first["tid"], self.run_cli("alice", "export-dossier")["transitions"])
        # Each CLI call reloads the wallet from disk and uses the HTTP witnesses.
        self.assertEqual((self.balance("alice", asset), self.balance("alice", right)), (13, 2))
        self.assertEqual(self.run_cli("alice", "mint", asset, "3", ok=False)["message"],
                         "exceeds remaining mint cap")
        self.assertEqual(self.run_cli("alice", "mint", asset, "2")["remaining_mint_cap"], 0)
        self.assertEqual(self.run_cli("alice", "mint", asset, "1", ok=False)["message"],
                         "no mint right for this asset")

        payment = self.path("minted-payment.json")
        self.run_cli("alice", "pay", self.address_file("bob"), asset, "12", "--out", payment)
        self.assertEqual(self.run_cli("bob", "receive", payment, "--deep")["received"],
                         [{"asset": asset, "amount": 12, "home": self.X}])
        self.assertEqual((self.balance("alice", asset), self.balance("bob", asset)), (3, 12))

    def test_mint_cli_rejects_invalid_amounts_and_uncapped_asset(self):
        self.run_cli("alice", "init", "--home", self.X)
        for supply, cap in (("0", "1"), ("-1", "1"), ("1", "-1")):
            self.assertEqual(self.run_cli("alice", "issue", "BAD", supply, "--mint-cap", cap,
                                          ok=False)["error"], "CliError")
        self.assertEqual(self.run_cli("alice", "export-dossier")["transitions"], {})
        asset = self.run_cli("alice", "issue", "USD", "5")["asset"]
        for amount in ("0", "-1"):
            self.assertEqual(self.run_cli("alice", "mint", asset, amount, ok=False)["error"],
                             "CliError")
        self.assertEqual(self.run_cli("alice", "mint", asset, "1", ok=False)["message"],
                         "no mint right for this asset")
        self.assertEqual(self.balance("alice", asset), 5)

    def test_mint_right_can_be_transferred_and_split_rights_combined(self):
        for who in ("alice", "bob"):
            self.run_cli(who, "init", "--home", self.X)
        asset = self.run_cli("alice", "issue", "GOLD", "10", "--mint-cap", "8")["asset"]
        right = model.MINT_PREFIX + asset
        out = self.path("right-to-bob.json")
        self.run_cli("alice", "pay", self.address_file("bob"), right, "3", "--out", out)
        self.run_cli("bob", "receive", out)
        self.assertEqual((self.balance("alice", right), self.balance("bob", right)), (5, 3))
        self.run_cli("bob", "mint", asset, "1")
        self.assertEqual(self.balance("bob", asset), 1)
        out = self.path("right-to-alice.json")
        self.run_cli("bob", "pay", self.address_file("alice"), right, "2", "--out", out)
        self.run_cli("alice", "receive", out)
        self.assertEqual(self.balance("alice", right), 7)  # two parcels: 5 + 2
        result = self.run_cli("alice", "mint", asset, "6")
        self.assertEqual((result["balance"], result["remaining_mint_cap"]), (16, 1))
        self.assertEqual(self.balance("alice", right), 1)

    def test_pending_lists_saved_transaction_during_quorum_outage(self):
        self.run_cli("alice", "init", "--home", self.X)
        self.run_cli("bob", "init", "--home", self.X)
        asset = self.run_cli("alice", "issue", "TEST", "10")["asset"]
        address = self.address_file("bob")
        self.assertEqual(self.run_cli("alice", "pending"), {"pending": []})
        for server in self.servers[:2]:
            server.stop()
        error = self.run_cli("alice", "pay", address, asset, "2", "--out", self.path("payment"), ok=False)
        self.assertEqual(error["error"], "SealFailed")
        wallet = Path(self.path("alice"))
        snapshot = {p: p.read_bytes() for p in wallet.iterdir()}
        tid, = json.loads(snapshot[wallet / wallet_store.STATE])["pending"]
        out = io.StringIO()
        with mock.patch.object(cli, "_network", side_effect=AssertionError("must work offline")):
            self.assertEqual(cli.main(["--wallet", str(wallet), "pending"], out=out), 0)
        self.assertEqual(json.loads(out.getvalue()), {"pending": [tid]})
        self.assertEqual({p: p.read_bytes() for p in wallet.iterdir()}, snapshot)

    def test_failed_mint_retries_the_same_durable_transition(self):
        self.run_cli("alice", "init", "--home", self.X)
        asset = self.run_cli("alice", "issue", "GOLD", "10", "--mint-cap", "5")["asset"]
        with mock.patch("sigil.wallet.request_seal", side_effect=SealFailed("blocked", [], [])):
            self.assertEqual(self.run_cli("alice", "mint", asset, "3", ok=False)["error"], "SealFailed")
        state = wallet_store.load(self.path("alice"), RemoteNetwork({self.X: [s.url for s in self.servers]}))
        (tid, _), = state.pending.items()
        self.assertEqual({v[1] for v in state.pledged.values()}, {tid})
        self.assertEqual(self.run_cli("alice", "mint", asset, "1", ok=False)["message"],
                         "mint right is currently pledged")
        result = self.run_cli("alice", "mint", asset, "3")
        self.assertEqual(result["tid"], tid)
        self.assertEqual((result["balance"], result["remaining_mint_cap"]), (13, 2))
        state = wallet_store.load(self.path("alice"), RemoteNetwork({self.X: [s.url for s in self.servers]}))
        self.assertEqual(state.pending, {})
        self.assertEqual(state.pledged, {})
        self.assertIn(tid, state.dossier.transitions)

    def test_mint_crash_after_seal_recovers_on_reload(self):
        self.run_cli("alice", "init", "--home", self.X)
        asset = self.run_cli("alice", "issue", "GOLD", "10", "--mint-cap", "5")["asset"]
        wallet_path = self.path("alice")
        w = wallet_store.load(wallet_path, RemoteNetwork({self.X: [s.url for s in self.servers]}))
        w.on_pledge = lambda wallet: wallet_store.save(wallet, wallet_path)
        with mock.patch.object(w, "finalise", side_effect=RuntimeError("crash")):
            with self.assertRaisesRegex(RuntimeError, "crash"):
                w.mint(asset, 3)  # process exits without a final save
        del w
        state = wallet_store.load(wallet_path, RemoteNetwork({self.X: [s.url for s in self.servers]}))
        (tid, _), = state.pending.items()
        self.assertEqual(self.run_cli("alice", "mint", asset, "3")["tid"], tid)
        self.assertEqual(self.balance("alice", asset), 13)

    def test_errors(self):
        self.run_cli("alice", "balance", ok=False)                       # no wallet yet
        self.run_cli("alice", "init", "--home", self.X)
        self.run_cli("alice", "init", "--home", self.X, ok=False)        # already exists
        self.run_cli("zed", "init", "--home", "00" * 32, ok=False)       # unknown home
        asset = self.run_cli("alice", "issue", "USD", "5")["asset"]
        self.run_cli("alice", "pay", self.address_file("alice"), asset, "6",
                     "--out", self.path("p.json"), ok=False)              # insufficient funds


if __name__ == "__main__":
    unittest.main()
