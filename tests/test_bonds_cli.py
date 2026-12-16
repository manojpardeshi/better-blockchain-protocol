"""The bond commands of the CLI over real HTTP witnesses: bonds, gossip, claim-bond (BC1-BC6)."""

import json
import os
import unittest
from unittest import mock

from sigil import SealFailed, Wallet, model
from sigil.server import RemoteNetwork
from tests.bond_world import BondWorld, fake_votes


class BondCliCase(unittest.TestCase):
    def setUp(self):
        self.w = BondWorld()
        self.addCleanup(self.w.close)
        self.w.serve()
        for who in ("bob", "dave"):
            self.w.cli_init(who)
        self.remote = RemoteNetwork(self.w.directory_dict["constellations"])
        self.urls = self.w.start_auditors(network=self.remote)

    def equivocate(self):
        """Mallory double-spends; Bob (CLI) received the first payment and looks for conflicting votes."""
        w = self.w
        addr = w.address_of("bob")
        w.double_spend(bob_addr=addr)
        pay = w.write("payment.json", w.payment)
        w.cli("bob", "receive", pay)
        return w.cli("bob", "gossip", "--scan", "10")

    def export_bond(self, who="dave") -> str:
        """The bond as a file ``claim-bond`` reads, exported by ``bonds`` (once: later it is spent)."""
        if getattr(self, "_bond", None) is None:
            out = os.path.join(self.w.dir, "exported")
            rep = self.w.cli(who, "bonds", self.w.X, "--export-dir", out)
            self.assertTrue(os.path.isdir(out), rep)
            self._bond = os.path.join(out, sorted(os.listdir(out))[0])
        return self._bond

    def claim(self, *extra, urls=None, ok=True, who="dave", name="receipt.json"):
        args = ["claim-bond", "--bond", self.export_bond(who), "--out", os.path.join(self.w.dir, name)]
        for u in (urls if urls is not None else self.urls[:2]):
            args += ["--auditor", u]
        return self.w.cli(who, *args, *extra, ok=ok)

    def state(self, who):
        with open(os.path.join(self.w.wallet_dir(who), "state.json")) as f:
            return json.load(f)


class BondCliTests(BondCliCase):
    def test_cli_bonds_reports_per_witness_and_cover(self):
        w = self.w
        rep = w.cli("dave", "bonds", w.X)
        self.assertEqual((rep["n"], rep["f"], rep["q"], rep["needed"]), (4, 1, 3, 2))
        by = {x["witness"]: x for x in rep["witnesses"]}
        self.assertTrue(by[w.byz.pk]["bonds"][0]["ok"], by[w.byz.pk])
        self.assertEqual(by[w.byz.pk]["bonds"][0]["value"], 1000)
        self.assertEqual(by[w.byz.pk]["seq"], 1)
        others = [x for pk, x in by.items() if pk != w.byz.pk]
        self.assertTrue(all(x["error"] == "publishes no bonds" for x in others), others)
        self.assertEqual(len(rep["unbonded"]), 3)
        # Bond cover of the cheapest 2q - n = 2 witnesses is nothing: only one of four is bonded.
        self.assertEqual(rep["cover"], {w.stake: 0})
        # The highest seq seen is remembered.
        self.assertEqual(self.state("dave")["bond_seqs"], {w.byz.pk: 1})
        # A directory that does not list the constellation is a clean error.
        err = w.cli("dave", "bonds", "ab" * 32, ok=False)
        self.assertIn("unknown constellation", err["message"])

    def test_cli_claim_bond_happy_path(self):
        w = self.w
        out = self.equivocate()
        self.assertEqual(out["new_proofs"], [w.byz.pk])
        self.assertEqual(out["accused"], [w.byz.pk])
        receipt = self.claim("--gossip")
        self.assertEqual(receipt["accused"], w.byz.pk)
        self.assertEqual(len(receipt["auditors"]), 2)
        self.assertEqual(receipt["claimer"]["amount"], 100)
        self.assertEqual(receipt["beneficiary"]["amount"], 900)
        # Dave holds 10% of the bond; the beneficiary's output is a payment file for the pool.
        self.assertEqual(w.cli("dave", "balance", w.stake), {w.stake: 100})
        with open(receipt["beneficiary"]["payment"]) as f:
            pay = json.load(f)
        d = w.holder("x").dossier.__class__.from_json(json.dumps(pay["dossier"]))
        self.assertEqual(d.output(pay["refs"][0])["amount"], 900)
        self.assertEqual(d.output(pay["refs"][0])["asset"], w.stake)
        # The bond now reads as spent, worth nothing.
        rep = w.cli("dave", "bonds", w.X)
        bond = next(x for x in rep["witnesses"] if x["witness"] == w.byz.pk)["bonds"][0]
        self.assertIs(bond["unspent"], False)
        self.assertEqual(bond["value"], 0)
        # A second claim fails, and the operator's unbond path fails too: the sigil is consumed.
        err = self.claim("--gossip", ok=False, name="again.json")
        self.assertIn("bond already spent", err["message"])
        with self.assertRaises(SealFailed):
            w.unbond()
        # The byzantine witness is convicted in the claimer's wallet and in Bob's.
        self.assertEqual(self.state("dave")["convicted"], [w.byz.pk])
        self.assertEqual(self.state("bob")["convicted"], [w.byz.pk])

    def test_cli_claim_bond_without_k_auditors_fails_cleanly(self):
        w = self.w
        self.equivocate()
        dead = "http://127.0.0.1:1"
        err = self.claim("--gossip", urls=[self.urls[0], dead], ok=False)
        self.assertIn("only 1 of the 2 auditor signatures", err["message"])
        # Nothing was spent: the bond is still unspent, and the wallet has no pending claim.
        rep = w.cli("dave", "bonds", w.X)
        bond = next(x for x in rep["witnesses"] if x["witness"] == w.byz.pk)["bonds"][0]
        self.assertTrue(bond["ok"])
        self.assertEqual(self.state("dave")["pending"], {})
        err = self.claim("--gossip", urls=[dead], ok=False)
        self.assertIn("no reachable auditor", err["message"])

    def test_cli_claim_bond_refuses_a_proof_for_another_witness(self):
        w = self.w
        other = w.net.witnesses(w.X)[0]
        votes = fake_votes(other, w.X)
        proof = w.write("proof.json", {"a": votes[0], "b": votes[1]})
        err = self.claim("--proof", proof, ok=False)  # --proof is placed after the other options
        self.assertIn("different witness", err["message"])
        self.assertEqual(self.state("dave")["pending"], {})
        # Without any proof (nothing gossiped yet), the command says what is missing.
        err = self.claim("--gossip", ok=False)
        self.assertIn("no equivocation proof", err["message"])

    def test_auditors_refuse_an_operator_made_proof_on_an_invented_constellation(self):
        w = self.w
        votes = fake_votes(w.byz, "ff" * 32)
        proof = w.write("fake.json", {"a": votes[0], "b": votes[1]})
        err = self.claim("--proof", proof, ok=False)
        self.assertIn("only 0 of the 2 auditor signatures", err["message"])
        self.assertIn("known charter", err["message"])

    def test_claim_pledge_is_saved_before_sealing_and_recoverable(self):
        w = self.w
        self.equivocate()
        bond = self.export_bond()
        out = os.path.join(w.dir, "receipt.json")
        args = ["claim-bond", "--bond", bond, "--gossip", "--out", out, "--auditor", self.urls[0], "--auditor", self.urls[1]]
        with mock.patch.object(Wallet, "seal", side_effect=RuntimeError("killed before sealing")):
            with self.assertRaises(RuntimeError):
                w.cli("dave", *args)
        state = self.state("dave")
        (tid,) = state["pending"]
        self.assertIn(tid, state["outgoing_payments"])
        # Nothing was sealed yet: the bond is still there.
        rep = w.cli("dave", "bonds", w.X)
        self.assertTrue(next(x for x in rep["witnesses"] if x["witness"] == w.byz.pk)["bonds"][0]["ok"])
        self.assertEqual(w.cli("dave", "pending", ok=True)["pending"], [tid])
        # A retry from the saved pledge completes the very same claim.
        res = w.cli("dave", "recover-payment", tid, "--out", os.path.join(w.dir, "recovered.json"))
        self.assertEqual(res["tid"], tid)
        rep = w.cli("dave", "bonds", w.X)
        bond = next(x for x in rep["witnesses"] if x["witness"] == w.byz.pk)["bonds"][0]
        self.assertIs(bond["unspent"], False)
        self.assertEqual(self.state("dave")["pending"], {})

    def test_claim_with_a_proof_file_written_by_gossip(self):
        w = self.w
        self.equivocate()
        path = os.path.join(w.dir, "proofs.json")
        out = w.cli("bob", "gossip", "--out", path)
        self.assertEqual(out["out"], path)
        receipt = self.claim("--proof", path)
        self.assertEqual(receipt["beneficiary"]["amount"], 900)

    def test_cli_exposure_reports_and_emits_a_scenario(self):
        from research.economics import evaluate
        w = self.w
        w.cli("bob", "receive", w.write("p.json", self.pay_bob(w, 10)))
        scen = os.path.join(w.dir, "scenario.json")
        out = w.cli("bob", "exposure", "--cid", w.X, "--emit-scenario", scen, "--max-concurrent-loss", "5")
        home = out["homes"][w.X]
        self.assertEqual(home["status"], "unbacked")  # one bonded witness of four: no cover
        self.assertEqual(home["held"], {w.usd: 10})
        with open(scen) as f:
            self.assertEqual(evaluate(json.load(f))["n"], 4)

    @staticmethod
    def pay_bob(w, amount):
        """A payment file's content: Mallory pays ``amount`` to Bob's CLI wallet."""
        addr = w.address_of("bob")
        m = Wallet("m", w.net, w.X)
        usd = m.issue("USD2", 100)
        refs, outputs = m.payment_outputs(usd, amount, addr)
        tid = m.transact(refs, outputs)
        w.usd = usd
        return {"dossier": json.loads(m.dossier.ancestry([tid]).to_json()), "refs": [model.ref(tid, 0)]}

    def test_bond_address_pay_then_unbond_only_after_the_unbond_time(self):
        """The operator's side through the CLI: post a bond (bond-address, pay), try to unbond early, unbond."""
        w = self.w
        w.cli_init("opc")
        asset = w.cli("opc", "issue", "STK", "500", "--home", w.Y)["asset"]
        auditors = [a for k in w.auditor_keys for a in ("--auditor", k.pk)]
        err = w.cli("opc", "bond-address", "--witness", w.byz.pk, *auditors, "-k", "0", "--unbond-days", "1", ok=False)
        self.assertIn("not a valid bond", err["message"])
        err = w.cli("opc", "bond-address", "--witness", w.byz.pk, *auditors, "-k", "2", ok=False)
        self.assertIn("exactly one of --unbond-time and --unbond-days", err["message"])
        addr = w.cli("opc", "bond-address", "--witness", w.byz.pk, *auditors, "-k", "2", "--unbond-days", "0.0007")
        self.assertEqual(addr["home"], w.Y)
        pay = os.path.join(w.dir, "bondpay.json")
        w.cli("opc", "pay", w.write("bondaddr.json", {k: addr[k] for k in ("home", "lock", "salt")}), asset, "300",
              "--out", pay)
        with open(pay) as f:
            ref = json.load(f)["refs"][0]
        bond = f"{ref['tx']}:{ref['i']}"
        # Before the unbond time the bond home's witnesses refuse, and nothing is spent.
        err = w.cli("opc", "unbond", "--bond", bond, ok=False)
        self.assertEqual(err["error"], "SealFailed", err)
        self.assertEqual(w.cli("opc", "unbond", "--bond", "00" * 32 + ":0", ok=False)["error"], "CliError")
        w.net.clock.advance(300)                           # the witnesses' clocks pass T (about 60 s ahead)
        out = w.cli("opc", "unbond", "--bond", bond)
        self.assertEqual((out["amount"], out["asset"], out["unbond_time"]), (300, asset, addr["unbond_time"]))
        self.assertEqual(w.cli("opc", "balance", asset), {asset: 500})

    def test_issue_refuses_home_over_cap(self):
        w = self.w
        out = w.cli("bob", "exposure", "--wallet-cap", f"{w.X}:*=500")
        self.assertEqual(out["wallet_caps"], {w.X: {"*": 500}})
        err = w.cli("bob", "issue", "BIG", "600", "--home", w.X, ok=False)
        self.assertIn("would exceed the exposure cap", err["message"])
        err = w.cli("bob", "issue", "BIG", "400", "--mint-cap", "200", "--home", w.X, ok=False)
        self.assertIn("would exceed the exposure cap", err["message"])  # supply + mint cap is what could land there
        issued = w.cli("bob", "issue", "OK", "500", "--home", w.X)
        self.assertEqual(issued["supply"], 500)
        # The cap is persisted; another home is not affected.
        self.assertEqual(self.state("bob")["max_exposure"], {w.X: {"*": 500}})
        self.assertEqual(w.cli("bob", "issue", "OTHER", "900", "--home", w.Y)["supply"], 900)
        # A mint at a capped home is checked against what is held there already.
        w.cli("bob", "exposure", "--clear-cap", w.X)
        self.assertEqual(w.cli("bob", "exposure")["wallet_caps"], {})


class BondCliTlsAuditorTests(BondCliCase):
    """Found by the chaos harness's ``--tls --bonds`` run: ``claim-bond`` did not pass the directory's CA to the
    auditors, so with HTTPS auditors under a private CA it reported "no reachable auditor of this bond"."""

    def test_claim_bond_reaches_https_auditors_with_the_directory_ca(self):
        import tempfile

        from sigil.auditor import Auditor, AuditorServer
        from tests.tls_pki import Pki
        w = self.w
        d = tempfile.TemporaryDirectory()
        self.addCleanup(d.cleanup)
        pki = Pki(d.name, "good")
        cert, key = pki.issue()
        with open(w.directory) as f:
            directory = json.load(f)
        directory["ca"] = pki.ca_file
        with open(w.directory, "w") as f:
            json.dump(directory, f)
        urls = []
        for i, kp in enumerate(w.auditor_keys[:2]):
            a = Auditor(kp, self.remote, w.policy(), os.path.join(w.dir, f"tls-auditor{i}.db"))
            srv = AuditorServer(a, tls_cert=cert, tls_key=key).start()
            w.auditors.append(a)
            w.aud_servers.append(srv)
            urls.append(srv.url)
        self.assertTrue(all(u.startswith("https://") for u in urls), urls)
        self.equivocate()
        receipt = self.claim("--gossip", urls=urls)
        self.assertEqual(receipt["accused"], w.byz.pk)
        self.assertEqual(len(receipt["auditors"]), 2)


if __name__ == "__main__":
    unittest.main()
