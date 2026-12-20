"""A witness bond collected with nothing but real processes (docs/design/BONDS.md 9, task B10).

Everything is driven the way an operator and its users would drive it:

* the bonded witnesses' constellation S (n = 4: three honest members, Rust and Python daemons started
  by ``init-store`` then ``run --bonds``, and one equivocating witness process, the chaos suite's
  ``byzantine`` script holding a real member key) and a different constellation Y (Rust and Python)
  that homes the four bond parcels, as BONDS.md requires;
* three auditors, each a ``python -m sigil.auditor run`` process with the SECURE defaults (90 day unbond
  horizon, at least 3 auditors with k >= 2, deep confirmation): no opt-out flag appears in this file;
* every wallet a separate ``python -m sigil.cli`` process with encrypted keys (``--passphrase-file``): the
  operator posts the bonds (``bond-address``, ``pay``, ``receive``), ``witnessd bonds-sign`` publishes them,
  a holder checks cover with ``bonds``, victims and a bystander run ``gossip`` and ``claim-bond``;
* clock control is the chaos harness's ``skewclock`` LD_PRELOAD shim, shared by every process, so no test
  waits for the clock: it moves the whole network past a withheld claim's expiry plus the 120 s margin.

The double spender (Mallory) is hand-written library code, because the CLI wallet will never sign two
spends of one coin; the equivocating witness is a real process answering real SPEND requests.
"""

import json
import os
import secrets
import signal
import subprocess
import sys
import time
import unittest
import urllib.request
from unittest import mock

from sigil import locks, model
from sigil.auditor import RemoteAuditor
from sigil.crypto import KeyPair
from sigil.server import RemoteWitness
from sigil.validate import Dossier
from sigil.wallet import Wallet, request_seal
from sigil.witness import Rejected
from sigil.witnessd import load_key
from tests.integration.chaos.cluster import build_skew_shim
from tests.integration.compat_harness import free_port, port_in_use_error
from tests.integration.harness import ROOT, Constellations, IntegrationCase, _env, manual_spend, poll
from tests.integration.harness import common as bench

PASSPHRASE = "bond daemons test passphrase"
STAKE = 1_000          # each bond
DAYS = 100             # the unbond horizon of every bond (the secure default asks for 90)
K = 2
BYZ = 3                # index of the equivocating witness in S
# Every process's clock jumps this far: past a withheld claim's expiry and the 120 s margin (BOND-4), and past
# DAYS - 90 days, so the bonds then have less than the 90 day horizon left and a claim is judged inside it.
SKEW_PAST_CLAIM = (DAYS - 85) * 86400


class BondConstellations(Constellations):
    """``Constellations`` in which the witness marked ``byz`` is the chaos suite's Byzantine process."""

    def command(self, i: int) -> list:
        w = self.witnesses[i]
        if not w.get("byz"):
            return super().command(i)
        return [sys.executable, "-m", "tests.integration.chaos.byzantine", "--key", w["key"],
                "--registry", self.registry, "--constellation", w["cid"], "--store", w["store"],
                "--host", self.host, "--port", str(w["port"]), "--modes", "equivocate,always",
                "--seed", "7", *w["args"]]


class Fail(Exception):
    pass


class BondClaimDaemons(IntegrationCase):
    """Mixed Rust and Python daemons everywhere."""
    S_PEERS = ["rust", "python", "rust"]            # the equivocator's honest peers (the equivocator is the 4th)
    Y_KINDS = ["rust", "python", "python", "rust"]  # the bond home

    def setUp(self):
        super().setUp()
        self.c = BondConstellations(os.path.join(self.tmp, "net"))
        self.addCleanup(self.c.stop_all, signal.SIGKILL)
        self.procs: list = []
        self.addCleanup(self._stop_procs)
        so = build_skew_shim(self.tmp)
        if so is None:
            self.skipTest("no C compiler: the clock-skew shim cannot be built")
        self.skew_file = os.path.join(self.tmp, "skew")
        self.skew = 0
        self.set_skew(0)
        patch = mock.patch.dict(os.environ, {"LD_PRELOAD": so, "SIGIL_SKEW_FILE": self.skew_file})
        patch.start()
        self.addCleanup(patch.stop)
        self.pass_file = self.file("passphrase")
        with open(self.pass_file, "w") as f:
            os.chmod(self.pass_file, 0o600)
            f.write(PASSPHRASE + "\n")

    def _stop_procs(self):
        for p in self.procs:
            if p.poll() is None:
                p.kill()
                p.wait()

    # ---------------------------------------------------------------- plumbing

    def set_skew(self, seconds: int) -> None:
        with open(self.skew_file + ".tmp", "w") as f:
            f.write(f"{int(seconds)}\n")
        os.replace(self.skew_file + ".tmp", self.skew_file)
        self.skew = int(seconds)
        time.sleep(0.3)   # the shim re-reads the file at most every 50 ms; clock-defined, nothing to poll

    def bcli(self, who: str, *argv, ok: bool = True, timeout: float = 150):
        """``python -m sigil.cli`` as its own process, encrypted wallet, passphrase from a file."""
        cmd = [sys.executable, "-m", "sigil.cli", "--wallet", self.wpath(who), "--passphrase-file", self.pass_file,
               "--directory", self.directory_file, *map(str, argv)]
        p = subprocess.run(cmd, cwd=ROOT, env=_env(), capture_output=True, text=True, timeout=timeout,
                           stdin=subprocess.DEVNULL)
        if ok:
            self.assertEqual(p.returncode, 0, f"{' '.join(cmd[5:])}\nstdout: {p.stdout}\nstderr: {p.stderr}")
            return json.loads(p.stdout)
        self.assertEqual(p.returncode, 1, f"{' '.join(cmd[5:])} should fail cleanly\nstdout: {p.stdout}\n"
                                          f"stderr: {p.stderr}")
        return json.loads(p.stderr)

    def write_json(self, name: str, obj) -> str:
        path = self.file(name)
        with open(path, "w") as f:
            json.dump(obj, f)
        return path

    def keygen(self, name: str) -> str:
        path = self.file(f"{name}.key.json")
        bench.witnessd("keygen", "--out", path)
        return path

    def start_auditor(self, i: int, key: str, policy: str) -> str:
        for attempt in range(8):
            port = free_port()
            log = open(self.file(f"auditor{i}.log"), "w")
            self.addCleanup(log.close)
            # No opt-out flag: the auditor runs with the secure defaults.
            p = subprocess.Popen([sys.executable, "-m", "sigil.auditor", "run", "--key", key, "--directory",
                                  self.directory_file, "--policy", policy, "--db", self.file(f"auditor{i}.db"),
                                  "--host", "127.0.0.1", "--port", str(port)],
                                 cwd=ROOT, env=_env(), stdout=log, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL)
            self.procs.append(p)
            url = f"http://127.0.0.1:{port}"

            def up():
                if p.poll() is not None:
                    with open(self.file(f"auditor{i}.log")) as f:
                        raise RuntimeError(f"auditor {i} exited with {p.returncode}: {f.read()[-1500:]}")
                try:
                    with urllib.request.urlopen(url + "/v0/audit/info", timeout=1) as r:
                        return json.loads(r.read())["ok"]["pk"]
                except (OSError, ValueError, KeyError):
                    return None
            try:
                poll(up, timeout=30, what=f"auditor {i}")
                return url
            except RuntimeError as exc:
                # The port was picked just before and taken since (a process that binds without
                # SO_REUSEADDR): this is its first start, so move it.
                if attempt == 7 or not port_in_use_error(str(exc)):
                    raise
        raise AssertionError("unreachable")

    # ------------------------------------------------------------------- world

    def build_world(self):
        c = self.c
        self.S, s_idx = c.constellation("sigma", [*self.S_PEERS, "python"], start=False)
        self.Y, y_idx = c.constellation("ypsilon", self.Y_KINDS)
        self.byz_i = s_idx[BYZ]
        c.witnesses[self.byz_i]["byz"] = True
        self.bond_files = {i: self.file(f"bonds-{n}.json") for n, i in enumerate(s_idx)}
        for i in s_idx:                     # every S witness publishes its bond: `--bonds` (a file made later)
            c.witnesses[i]["args"] += ["--bonds", self.bond_files[i]]
        c.start_all(s_idx)
        self.s_idx, self.y_idx = s_idx, y_idx
        self.write_directory(c.directory())
        self.byz_pk = c.expected_pk(self.byz_i)
        self.byz_url = c.url(self.byz_i)
        for who, home, other in (("op", self.Y, self.S), ("bob", self.S, self.Y), ("carol", self.S, self.Y),
                                 ("dave", self.Y, self.S)):
            init = self.bcli(who, "init", "--home", home, "--name", who)
            self.assertTrue(init["encrypted"], init)
            self.bcli(who, "trust", other)
        # The auditors: three keys, one policy, three processes (secure defaults).
        akeys = [self.keygen(f"auditor{i}") for i in range(3)]
        self.auditor_pks = [load_key(k).pk for k in akeys]
        self.pool = KeyPair.generate()
        policy = self.write_json("policy.json", {"beneficiary": {"home": self.Y, "lock": locks.sig(self.pool.pk)},
                                                 "claimer_bps": 1000, "require_real_conflict": True})
        self.urls = [self.start_auditor(i, k, policy) for i, k in enumerate(akeys)]

    def post_bonds(self):
        """The operator's CLI wallet at Y posts one bond per S witness, and each witness publishes its own."""
        self.asset = self.bcli("op", "issue", "STAKE", STAKE * 4, "--home", self.Y)["asset"]
        self.bond_ref = {}
        for i in self.s_idx:
            pk = self.c.expected_pk(i)
            args = ["--witness", pk, "-k", K, "--unbond-days", DAYS]
            for a in self.auditor_pks:
                args += ["--auditor", a]
            addr = self.write_json(f"bondaddr-{i}.json", self.bcli("op", "bond-address", *args))
            pay = self.file(f"bondpay-{i}.json")
            self.bcli("op", "pay", addr, self.asset, STAKE, "--out", pay)
            # The payee is the operator's own wallet: `pay` already took the bond parcel into custody.
            self.assertEqual(self.bcli("op", "receive", pay, "--deep"), {"already": True, "received": []})
            with open(pay) as f:
                self.bond_ref[i] = json.load(f)["refs"][0]
        dossier = self.file("op-dossier.json")
        with open(dossier, "w") as f:
            json.dump(self.bcli("op", "export-dossier"), f)
        for i in self.s_idx:                # `witnessd bonds-sign`, then the daemon re-reads the file on each request
            r = self.bond_ref[i]
            out = json.loads(bench.witnessd("bonds-sign", "--key", self.c.witnesses[i]["key"], "--constellation",
                                            self.S, "--bond", f"{r['tx']}:{r['i']}", "--dossier", dossier,
                                            "--out", self.bond_files[i]))
            self.assertEqual((out["seq"], out["bonds"]), (1, 1))

    def holder_view(self, who: str, **kw) -> dict:
        return self.bcli(who, "bonds", self.S, *sum((["--" + k.replace("_", "-"), str(v)] for k, v in kw.items()), []))

    def bond_of(self, rep: dict, pk: str) -> dict:
        return next(w for w in rep["witnesses"] if w["witness"] == pk)["bonds"][0]

    # ----------------------------------------------------------- the equivocation

    def double_spend(self):
        """Mallory pays Bob; she also has the equivocating witness vote for a payment to Carol."""
        net = self.net()
        mallory = Wallet("mallory", net, self.S)
        usd = mallory.issue("USD", 100)
        refs, _ = mallory.select(usd, 100)
        bob = self.bcli("bob", "address", "--home", self.S)
        carol = self.bcli("carol", "address", "--home", self.S)
        h1, b1, u1, r1 = manual_spend(mallory, refs, [model.parcel(self.S, usd, 100, bob["lock"], bob["salt"])])
        h2, b2, u2, r2 = manual_spend(mallory, refs, [model.parcel(self.S, usd, 100, carol["lock"], carol["salt"])])
        seal = request_seal(net, r1[0])           # honest peers and the equivocator seal the payment to Bob
        mallory.dossier.add_seal(seal)
        mallory.dossier.add_transition(h1, b1, u1)
        self.tid1, self.tid2 = model.transition_id(h1), model.transition_id(h2)
        self.sigil = r1[0]["sigil"]
        v2 = RemoteWitness(self.byz_url).spend(r2[0])   # a second vote for the same sigil and generation
        self.assertEqual((v2["tid"], v2["witness"]), (self.tid2, self.byz_pk))
        return self.write_json("pay-to-bob.json", {"dossier": json.loads(mallory.dossier.ancestry([self.tid1]).to_json()),
                                                   "refs": [model.ref(self.tid1, 0)]})

    def late_double_spend(self) -> dict:
        """Mallory again, now that every clock has moved on: a proof whose votes were cast at the new time."""
        net = self.net()
        late = Wallet("mallory2", net, self.S, clock=lambda: int(time.time()) + self.skew)
        usd = late.issue("USD", 100)
        refs, _ = late.select(usd, 100)
        exp = int(time.time()) + self.skew + 600
        h1, b1, u1, r1 = manual_spend(late, refs, [model.parcel(self.S, usd, 100, locks.sig(late.fresh_key().pk), "01" * 16)],
                                      expires=exp)
        h2, b2, u2, r2 = manual_spend(late, refs, [model.parcel(self.S, usd, 100, locks.sig(late.fresh_key().pk), "02" * 16)],
                                      expires=exp)
        seal = request_seal(net, r1[0])
        v1 = next(v for v in seal["votes"] if v["witness"] == self.byz_pk)
        v1 = {**{k: seal[k] for k in ("constellation", "version", "sigil", "gen", "tid")}, **v1}
        return {"a": v1, "b": RemoteWitness(self.byz_url).spend(r2[0])}

    # ------------------------------------------------------------- claim helpers

    def hunter_request(self, hunter: Wallet, bond: dict, proof: dict, *, outputs=None, expires=None) -> dict:
        """What ``claim-bond`` would send an auditor, built by library code so refusals can be provoked."""
        ref = bond["ref"]
        dossier = Dossier.from_json(json.dumps(bond["dossier"]))
        parcel = hunter.watch(dossier, ref)
        if outputs is None:
            claimer = parcel["amount"] // 10
            a = hunter.address(self.Y)
            outputs = [model.parcel(self.Y, parcel["asset"], claimer, a["lock"], a["salt"]),
                       model.parcel(self.Y, parcel["asset"], parcel["amount"] - claimer, locks.sig(self.pool.pk),
                                    secrets.token_hex(16))]
        header, body, _ = hunter.prepare([ref], outputs, memo="bond claim")
        return {"bond": {"ref": ref, "dossier": bond["dossier"]}, "proof": proof, "header": header, "body": body,
                "expires": int(time.time()) + self.skew + hunter.pledge_ttl if expires is None else expires}

    def signed_votes(self, key, claimed_pk, *, cid=None, sigil=None, gens=(0, 0), version=0) -> dict:
        """Two conflicting votes ``claimed_pk`` is said to have cast, signed by ``key``."""
        votes = []
        for tid, gen, s in zip(("11" * 32, "22" * 32), gens, (sigil or self.sigil, sigil or self.sigil)):
            v = {"constellation": cid or self.S, "version": version, "witness": claimed_pk, "sigil": s, "gen": gen,
                 "tid": tid, "time": int(time.time())}
            v["sig"] = key.sign("vote", model.vote_payload(v))
            votes.append(v)
        return {"a": votes[0], "b": votes[1]}

    def refused_by_every_auditor(self, req: dict, *fragments: str) -> None:
        for url in self.urls:
            with self.assertRaises(Rejected) as ctx:
                RemoteAuditor(url).sign(req)
            self.assertTrue(any(f in str(ctx.exception) for f in fragments), f"{url}: {ctx.exception}")

    # ------------------------------------------------------------------ the test

    def scenario(self):
        self.build_world()
        self.post_bonds()
        byz_pk = self.byz_pk

        # 1. A holder checks the bonds through the CLI: all four verify, the cover is the 2q - n = 2 smallest.
        rep = self.holder_view("dave", export_dir=self.file("bonds"))
        self.assertEqual((rep["n"], rep["needed"], rep["unbonded"]), (4, 2, []), rep)
        self.assertEqual(sum(rep["cover"].values()), 2 * STAKE, rep)
        bond = self.bond_of(rep, byz_pk)
        self.assertTrue(bond["ok"] and bond["unspent"] is True and bond["value"] == STAKE, bond)
        self.assertGreaterEqual(bond["unbond_time"] - time.time(), 90 * 86400)
        bond_file = next(os.path.join(self.file("bonds"), n) for n in os.listdir(self.file("bonds"))
                         if n.startswith(byz_pk[:12]))
        with open(bond_file) as f:
            bond_obj = json.load(f)

        # 2. The operator's early unbond is refused by the bond home's witnesses (Rust and Python): before T.
        err = self.bcli("op", "unbond", "--bond", "{tx}:{i}".format(**self.bond_ref[self.byz_i]), ok=False)
        self.assertEqual(err["error"], "SealFailed", err)
        self.assertTrue(self.bond_of(self.holder_view("dave"), byz_pk)["ok"])

        # 3. Mallory double-spends at S; the equivocator votes for both. Bob, who holds the paid coin, scans
        # and finds the proof; Carol (paid nothing) and Dave (no stake) learn it from gossip alone.
        pay = self.double_spend()
        self.bcli("bob", "receive", pay)
        found = self.bcli("bob", "gossip", "--scan", 10)
        self.assertEqual(found["new_proofs"], [byz_pk], found)
        proofs = self.file("proofs.json")
        self.bcli("bob", "gossip", "--out", proofs)
        with open(proofs) as f:
            proof = json.load(f)["proofs"][0]
        self.assertEqual((proof["a"]["tid"] == proof["b"]["tid"], proof["a"]["sigil"] == proof["b"]["sigil"]),
                         (False, True))
        self.assertEqual({proof["a"]["tid"], proof["b"]["tid"]}, {self.tid1, self.tid2})
        self.assertEqual(self.bcli("carol", "gossip")["new_proofs"], [byz_pk])

        # 4. Negative: forged proofs. claim-bond refuses each itself, and so does every auditor.
        hunter = Wallet("hunter", self.net(), self.Y, trusted={self.S, self.Y})
        stranger, byz_key = KeyPair.generate(), load_key(self.c.witnesses[self.byz_i]["key"])
        forged = {
            "a witness that is not in the charter": (self.signed_votes(stranger, stranger.pk),
                                                     "different witness", "known charter"),
            "the bond's witness, but another key signed": (self.signed_votes(stranger, byz_pk),
                                                           "not a valid equivocation proof", "known charter"),
            "votes for different sigils": ({"a": self.signed_votes(byz_key, byz_pk, sigil="aa" * 32)["a"],
                                            "b": self.signed_votes(byz_key, byz_pk, sigil="bb" * 32)["b"]},
                                           "not a valid equivocation proof", "known charter"),
            "votes for different generations": (self.signed_votes(byz_key, byz_pk, gens=(0, 1)),
                                                "not a valid equivocation proof", "known charter"),
            "a charter that does not exist": (self.signed_votes(byz_key, byz_pk, cid="ff" * 32),
                                              "valid", "known charter"),
        }
        for what, (forged_proof, cli_says, auditors_say) in forged.items():
            with self.subTest(forged=what):
                self.refused_by_every_auditor(self.hunter_request(hunter, bond_obj, forged_proof),
                                              "not two conflicting votes", auditors_say)
                if what == "a charter that does not exist":
                    continue   # claim-bond leaves "which constellation is real" to the auditors (BONDS.md 11)
                err = self.bcli("dave", "claim-bond", "--bond", bond_file, "--proof", self.write_json("forged.json", forged_proof),
                                "--out", self.file("forged-receipt.json"), *sum((["--auditor", u] for u in self.urls), []),
                                ok=False)
                self.assertIn(cli_says, err["message"], what)
        err = self.bcli("dave", "claim-bond", "--bond", bond_file, "--proof", self.write_json("forged.json", forged[
            "a charter that does not exist"][0]), "--out", self.file("forged-receipt.json"),
            *sum((["--auditor", u] for u in self.urls), []), ok=False)
        self.assertIn("only 0 of the 2", err["message"])

        # 5. Negative: a claim that pays the wrong beneficiary or the wrong amounts is refused by every auditor.
        a = hunter.address(self.Y)
        total = STAKE
        wrong = {
            "the claimer takes everything": [model.parcel(self.Y, self.asset, total, a["lock"], a["salt"])],
            "50/50 instead of the policy split": [
                model.parcel(self.Y, self.asset, total // 2, a["lock"], a["salt"]),
                model.parcel(self.Y, self.asset, total - total // 2, locks.sig(self.pool.pk), "aa" * 16)],
            "the beneficiary is the claimer": [
                model.parcel(self.Y, self.asset, total // 10, a["lock"], a["salt"]),
                model.parcel(self.Y, self.asset, total - total // 10, a["lock"], "bb" * 16)],
        }
        for what, outs in wrong.items():
            with self.subTest(wrong_payout=what):
                self.refused_by_every_auditor(self.hunter_request(hunter, bond_obj, proof, outputs=outs),
                                              "policy's payout", "policy's beneficiary")

        # 6. A first claim collected from two auditors and never submitted (BOND-4): it blocks any different
        # claim until its expiry plus the 120 s margin has passed.
        withheld = self.hunter_request(hunter, bond_obj, proof)
        for url in self.urls[:2]:
            self.assertTrue(RemoteAuditor(url).sign(withheld))
        receipt_file = self.file("receipt.json")
        auditors = sum((["--auditor", u] for u in self.urls), [])
        err = self.bcli("dave", "claim-bond", "--bond", bond_file, "--gossip", "--out", receipt_file, *auditors, ok=False)
        self.assertIn("already signed a different claim", err["message"])
        self.assertIn("only 1 of the 2", err["message"])
        self.assertTrue(self.bond_of(self.holder_view("dave"), byz_pk)["ok"])   # nothing was spent

        # 7. Time passes (every process: auditors, witnesses, wallets): the withheld claim has long expired, and
        # the bond now has 85 days left, less than the auditors' 90 day horizon. An equivocation that happens
        # now is refused (the bond no longer backs the witness by the holders' own rule) ...
        self.set_skew(SKEW_PAST_CLAIM)
        late_proof = self.late_double_spend()
        self.refused_by_every_auditor(self.hunter_request(hunter, bond_obj, late_proof), "shorter than the minimum")
        # ... but the equivocation of step 3 happened while the bond backed the witness (100 days left): the
        # auditors honour it although they are asked now, on f + 1 other members' attested vote times.
        receipt = self.bcli("dave", "claim-bond", "--bond", bond_file, "--gossip", "--out", receipt_file, *auditors)

        # 8. The bond went to the claimer and the beneficiary in the exact shares.
        self.assertEqual((receipt["claimer"]["amount"], receipt["beneficiary"]["amount"]), (STAKE // 10, STAKE * 9 // 10))
        self.assertEqual(receipt["accused"], byz_pk)
        self.assertEqual(self.bcli("dave", "balance", self.asset), {self.asset: STAKE // 10})
        with open(receipt["beneficiary"]["payment"]) as f:
            pay_ben = json.load(f)
        out = Dossier.from_json(json.dumps(pay_ben["dossier"])).output(pay_ben["refs"][0])
        self.assertEqual((out["amount"], out["home"], out["lock"]), (STAKE * 9 // 10, self.Y, locks.sig(self.pool.pk)))
        self.assertEqual(sum(1 for s in receipt["auditors"] if s in self.auditor_pks), len(receipt["auditors"]))
        self.assertGreaterEqual(len(receipt["auditors"]), K)

        # 9. Afterwards: every holder sees the bond spent and zero cover for that witness; the others still count.
        for who in ("bob", "carol", "dave", "op"):
            rep = self.holder_view(who, min_unbond_days=80)   # the others have 85 days left
            spent = self.bond_of(rep, byz_pk)
            self.assertEqual((spent["unspent"], spent["value"], spent["ok"]), (False, 0, False), (who, spent))
            self.assertEqual(rep["unbonded"], [byz_pk], who)
            self.assertEqual(sum(rep["cover"].values()), STAKE, (who, rep["cover"]))   # 0 + one honest bond
        # A second claim on the same bond is refused (by the CLI, and by every auditor).
        err = self.bcli("carol", "claim-bond", "--bond", bond_file, "--gossip", "--out", self.file("r2.json"), *auditors, ok=False)
        self.assertIn("bond already spent", err["message"])
        self.refused_by_every_auditor(self.hunter_request(hunter, bond_obj, proof), "does not verify", "unspent",
                                      "already spent")
        # The operator cannot unbond it either: the bond is gone.
        err = self.bcli("op", "unbond", "--bond", "{tx}:{i}".format(**self.bond_ref[self.byz_i]), ok=False)
        # (the retry repeats the transition of the early attempt: the home's witnesses now refuse a spent sigil)
        self.assertIn(err["error"], ("SealFailed", "ValueError"), err)
        for who in ("bob", "carol", "dave"):
            with open(os.path.join(self.wpath(who), "state.json")) as f:
                self.assertEqual(json.load(f)["convicted"], [byz_pk], who)

    def test_bond_is_collected(self):
        self.scenario()


class BondClaimRustPeersPythonHome(BondClaimDaemons):
    """The equivocator's honest peers are all Rust; the bond home is all Python."""
    S_PEERS = ["rust", "rust", "rust"]
    Y_KINDS = ["python"] * 4


class BondClaimPythonPeersRustHome(BondClaimDaemons):
    """The equivocator's honest peers are all Python; the bond home is all Rust."""
    S_PEERS = ["python", "python", "python"]
    Y_KINDS = ["rust"] * 4


if __name__ == "__main__":
    unittest.main()
