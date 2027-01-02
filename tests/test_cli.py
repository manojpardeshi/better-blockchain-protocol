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

    def run_cli(self, who, *argv, ok=True, offline=False):
        out, err = io.StringIO(), io.StringIO()
        with redirect_stderr(err):
            directory = [] if offline else ["--directory", self.directory]
            code = cli.main(["--wallet", self.path(who), *directory, *argv], out=out)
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

    def test_evidence_policy_is_kept_per_constellation(self):
        self.run_cli("eve", "init", "--home", self.X)
        self.assertEqual(self.run_cli("eve", "evidence")["evidence_required"], [])
        self.assertEqual(self.run_cli("eve", "evidence", "--require", self.X)["evidence_required"], [self.X])
        self.assertEqual(self.run_cli("eve", "evidence")["evidence_required"], [self.X])   # saved
        w = wallet_store.load(self.path("eve"), Network())
        self.assertEqual(w.evidence_required, {self.X})
        self.assertEqual(self.run_cli("eve", "evidence", "--allow-missing", self.X)["evidence_required"], [])

    def test_balances_and_asset_names_read_saved_wallet_offline(self):
        self.run_cli("alice", "init", "--home", self.X)
        asset = self.run_cli("alice", "issue", "Pilot", "9")["asset"]
        wallet = Path(self.path("alice"))
        state_path = wallet / wallet_store.STATE
        for legacy in (False, True):
            if legacy:
                state = json.loads(state_path.read_bytes())
                del state["trusted"]  # old wallets inferred trust from their directory
                state_path.write_text(json.dumps(state))
            snapshot = {p: p.read_bytes() for p in wallet.iterdir()}
            with self.subTest(legacy=legacy), mock.patch.object(
                cli, "_network", side_effect=AssertionError("read-only commands must stay offline")
            ), mock.patch.object(wallet_store, "save", side_effect=AssertionError("unexpected wallet write")):
                self.assertEqual(self.run_cli("alice", "balance", asset, offline=True), {asset: 9})
                self.assertEqual(self.run_cli("alice", "balance"), {asset: 9})
                self.assertEqual(self.run_cli("alice", "assets", offline=True),
                                 [{"asset": asset, "name": "Pilot", "balance": 9}])
                self.assertEqual({p: p.read_bytes() for p in wallet.iterdir()}, snapshot)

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

    def test_recover_one_original_payment_and_retry_its_handoff(self):
        for who in ("alice", "bob"):
            self.run_cli(who, "init", "--home", self.X)
        address = self.address_file("bob")
        assets = [self.run_cli("alice", "issue", name, "10")["asset"] for name in ("A", "B", "C")]
        output = Path(self.path("recovered.json"))
        state_path = Path(self.path("alice")) / wallet_store.STATE

        # Two separate pending payments and one completed payment awaiting delivery.
        with mock.patch.object(cli.Wallet, "seal", side_effect=SealFailed("outage", [], [])):
            self.run_cli("alice", "pay", address, assets[0], "3", "--out", str(output), ok=False)
            tid, = self.run_cli("alice", "pending")["pending"]
            self.run_cli("alice", "pay", address, assets[1], "1", "--out", str(output), ok=False)
        missing_path = self.path("missing/dir/payment.json")
        self.run_cli("alice", "pay", address, assets[2], "2", "--out", missing_path, ok=False)
        before = json.loads(state_path.read_text())
        error = self.run_cli("alice", "recover-payment", tid, "--out", str(output), ok=False, offline=True)
        self.assertIn("--directory", error["message"])
        self.assertEqual(json.loads(state_path.read_text()), before)
        other_pending, = before["pending"].keys() - {tid}
        signed = before["pending"][tid]["mine"]
        other_completed, = before["completed"]

        with mock.patch.object(cli.Wallet, "authorise", side_effect=AssertionError("new authorisation")):
            # The payment seals but its output cannot be written. Restart with the same ID.
            error = self.run_cli("alice", "recover-payment", tid, "--out", missing_path, ok=False)
            self.assertEqual(error["error"], "FileNotFoundError")
            self.assertEqual(set(self.run_cli("alice", "pending", "--handoffs")["handoffs"]), {tid, other_completed})
            output.write_text("existing payment")
            with mock.patch.object(cli.Wallet, "seal", side_effect=AssertionError("already sealed")):
                self.run_cli("alice", "recover-payment", tid, "--out", str(output), ok=False)
                self.assertEqual(output.read_text(), "existing payment")
                output.unlink()
                result = self.run_cli("alice", "recover-payment", tid, "--out", str(output))
        self.assertEqual(result["tid"], tid)
        self.assertEqual(self.run_cli("alice", "pending", "--handoffs"), {"handoffs": [other_completed]})
        after = json.loads(state_path.read_text())
        self.assertEqual(after["pending"], {other_pending: before["pending"][other_pending]})
        for sigil, pledge in before["pledged"].items():
            if pledge[1] == other_pending:
                self.assertEqual(after["pledged"][sigil], pledge)
        delivery = json.loads(output.read_text())
        self.assertEqual(delivery["refs"], [model.ref(tid, 0)])
        tx = cli.Dossier.from_json(json.dumps(delivery["dossier"])).transitions[tid]
        self.assertEqual(tx["unlocks"], signed)
        self.run_cli("bob", "receive", str(output))
        self.assertEqual((self.balance("alice", assets[0]), self.balance("bob", assets[0])), (7, 3))

    def test_completed_handoff_is_local_and_preserves_trust(self):
        self.run_cli("alice", "init", "--home", self.X)
        self.run_cli("bob", "init", "--home", self.X)
        asset = self.run_cli("alice", "issue", "TEST", "10")["asset"]
        self.run_cli("alice", "pay", self.address_file("bob"), asset, "3",
                     "--out", self.path("missing/payment.json"), ok=False)
        tid, = self.run_cli("alice", "pending", "--handoffs", offline=True)["handoffs"]
        path = Path(self.path("alice")) / wallet_store.STATE
        state = json.loads(path.read_text())
        # Emulate previously saved trust choices, including a home outside the current directory.
        state["trusted"].append("a" * 64)
        state["convicted"].append("b" * 64)
        path.write_text(json.dumps(state))
        snapshot = {p: p.read_bytes() for p in path.parent.iterdir()}
        out = self.path("recovered.json")
        with mock.patch.object(cli, "_network", side_effect=AssertionError("completed handoff contacted directory")):
            error = self.run_cli("alice", "recover-payment", tid, "--out", self.path("missing/recovered.json"),
                                 ok=False)
            self.assertEqual(error["error"], "FileNotFoundError")
            self.assertEqual({p: p.read_bytes() for p in path.parent.iterdir()}, snapshot)
            self.assertEqual(self.run_cli("alice", "recover-payment", tid, "--out", out, offline=True),
                             {"tid": tid, "out": out})
        after = json.loads(path.read_text())
        self.assertEqual(set(after["trusted"]), set(state["trusted"]))
        self.assertEqual(after["convicted"], state["convicted"])
        self.assertEqual(after["completed"], [])
        self.assertEqual(after["outgoing_payments"], [])
        self.assertEqual(json.loads(Path(out).read_text())["refs"], [model.ref(tid, 0)])
        self.assertEqual(self.run_cli("bob", "receive", out)["received"][0]["amount"], 3)

    def test_completed_handoff_without_saved_trust_uses_directory_defaults(self):
        self.run_cli("alice", "init", "--home", self.X)
        asset = self.run_cli("alice", "issue", "TEST", "10")["asset"]
        self.run_cli("alice", "pay", self.address_file("alice"), asset, "3",
                     "--out", self.path("missing/payment.json"), ok=False)
        tid, = self.run_cli("alice", "pending", "--handoffs")["handoffs"]
        path = Path(self.path("alice")) / wallet_store.STATE
        state = json.loads(path.read_text())
        out = self.path("recovered.json")
        path.write_text(json.dumps({**state, "trusted": None}))
        with mock.patch.object(cli, "_network", side_effect=AssertionError("must refuse locally")):
            error = self.run_cli("alice", "recover-payment", tid, "--out", out, offline=True, ok=False)
        self.assertIn("no trust policy", error["message"])
        self.assertFalse(os.path.exists(out))
        del state["trusted"]
        path.write_text(json.dumps(state))
        snapshot = path.read_bytes()
        error = self.run_cli("alice", "recover-payment", tid, "--out", out, offline=True, ok=False)
        self.assertIn("--directory", error["message"])
        self.assertEqual(path.read_bytes(), snapshot)
        self.assertFalse(os.path.exists(out))
        # A configured home is part of legacy trust even with no reachable endpoints there.
        extra = "a" * 64
        directory = json.loads(Path(self.directory).read_text())
        directory["constellations"][extra] = []
        Path(self.directory).write_text(json.dumps(directory))
        self.run_cli("alice", "recover-payment", tid, "--out", out)
        self.assertEqual(set(json.loads(path.read_text())["trusted"]), {self.X, extra})

    def test_recovery_rejects_unmarked_aborted_and_stale_payments_before_sealing(self):
        self.run_cli("alice", "init", "--home", self.X)
        asset = self.run_cli("alice", "issue", "TEST", "10")["asset"]
        address = self.address_file("alice")
        out = self.path("out.json")
        with mock.patch.object(cli.Wallet, "seal", side_effect=SealFailed("outage", [], [])):
            self.run_cli("alice", "pay", address, asset, "2", "--out", out, ok=False)
        path = Path(self.path("alice")) / wallet_store.STATE
        snapshot = path.read_text()
        tid, = self.run_cli("alice", "pending")["pending"]
        with mock.patch.object(cli.Wallet, "seal", side_effect=AssertionError("must refuse locally")):
            for case in ("legacy wallet", "aborted input", "new pledge", "wrong generation", "missing unlock"):
                with self.subTest(case=case):
                    state = json.loads(snapshot)
                    sigil, = state["pledged"]
                    if case == "legacy wallet":
                        del state["outgoing_payments"]
                    elif case == "aborted input":
                        state["aborted"][sigil] = {"tid": tid, "gen": state["pledged"][sigil][0]}
                    elif case == "new pledge":
                        state["pledged"][sigil][1] = "a" * 64
                    elif case == "wrong generation":
                        next(iter(state["holdings"].values()))["gen"] += 1
                    else:
                        state["pending"][tid]["mine"].clear()
                    original = json.dumps(state)
                    path.write_text(original)
                    error = self.run_cli("alice", "recover-payment", tid, "--out", out, ok=False)
                    self.assertEqual(error["error"], "CliError")
                    self.assertFalse(os.path.exists(out))
                    self.assertEqual(path.read_text(), original)
        path.write_text(snapshot)
        self.run_cli("alice", "recover-payment", tid, "--out", out)
        self.assertEqual(json.loads(Path(out).read_text())["refs"], [model.ref(tid, 0)])  # self payment

    def test_malformed_handoffs_are_rejected_offline_and_on_recovery(self):
        self.run_cli("alice", "init", "--home", self.X)
        path = Path(self.path("alice")) / wallet_store.STATE
        state = json.loads(path.read_text())
        tid = "1" * 64
        with mock.patch.object(cli.Wallet, "seal", side_effect=AssertionError("must refuse locally")):
            for completed, outgoing in [
                ([{}], []), (tid, []), (["invalid"], []), ([tid], {}),
                ([tid], ["invalid"]), ([tid], [False]), ([tid], ["A" * 64]),
            ]:
                with self.subTest(completed=completed, outgoing=outgoing):
                    path.write_text(json.dumps({**state, "completed": completed, "outgoing_payments": outgoing}))
                    with mock.patch.object(cli, "_network", side_effect=AssertionError("must work offline")):
                        self.assertEqual(self.run_cli("alice", "pending", "--handoffs", ok=False)["error"],
                                         "ValueError")
                    self.assertEqual(self.run_cli("alice", "recover-payment", tid, "--out", self.path("out"),
                                                  ok=False)["error"], "ValueError")

    def test_a_stamp_pool_that_ran_low_is_reported_to_the_caller(self):
        self.run_cli("alice", "init", "--home", self.X)
        self.assertNotIn("stamp_warnings", self.run_cli("alice", "address"))

        real = cli._balances

        def alarm(w):
            w._ledger.alerts["ab" * 32] = {"state": "exhausted", "left": 0, "witness": "ab" * 32,
                                          "message": "stamp pool for witness abababababab is exhausted (0 left)"}
            return real(w)
        with mock.patch.object(cli, "_balances", alarm):
            out, err = io.StringIO(), io.StringIO()
            with redirect_stderr(err):
                code = cli.main(["--wallet", self.path("alice"), "--directory", self.directory, "balance"], out=out)
        self.assertEqual(code, 0)
        self.assertEqual(json.loads(out.getvalue())["stamp_warnings"][0]["state"], "exhausted")
        self.assertIn("exhausted", err.getvalue())

    def test_failed_mint_retries_the_same_durable_transition(self):
        self.run_cli("alice", "init", "--home", self.X)
        asset = self.run_cli("alice", "issue", "GOLD", "10", "--mint-cap", "5")["asset"]
        with mock.patch("sigil.wallet.request_seal", side_effect=SealFailed("blocked", [], [])):
            self.assertEqual(self.run_cli("alice", "mint", asset, "3", ok=False)["error"], "SealFailed")
        state = wallet_store.load(self.path("alice"), RemoteNetwork({self.X: [s.url for s in self.servers]}))
        (tid, _), = state.pending.items()
        self.assertEqual({v[1] for v in state.pledged.values()}, {tid})
        self.assertEqual(self.run_cli("alice", "recover-payment", tid, "--out", self.path("mint.json"),
                                      ok=False)["error"], "CliError")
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
