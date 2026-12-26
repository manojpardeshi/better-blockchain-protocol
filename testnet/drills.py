"""Repo-verifiable operator drills (release gates A1 and A4) against the LOCAL testnet.

    python -m testnet.drills --out drills.json            # one constellation of 4 witnesses
    python -m testnet.drills --out drills.json --two      # two constellations (a cross-constellation payment)
    python -m testnet.drills --out drills.json --keep DIR # keep the testnet and wallets for inspection

Every witness is its own ``sigil.witnessd`` process (``testnet.launcher``) on loopback HTTP, and every
wallet action is a separate ``python -m sigil.cli`` process with an encrypted wallet, as an operator
would run it. The drills, in order (later ones reuse the funds and witnesses of earlier ones):

``payment``                issue, pay, verified receipt, a repeated receipt credits nothing.
``same_store_restart``     SIGKILL a witness that voted, pay with it down, restart it on the SAME store:
                           its earlier votes are remembered and payments continue.
``lost_quorum``            two of four witnesses down: the payment stops, writes no file and stays
                           pending; with quorum back on the same stores it is recovered and credited once.
``wallet_backup_restore``  backup, restore into a new directory, the restored wallet pays; plaintext
                           backups and concurrent state-changing commands are refused.
``lost_store_quarantine``  a witness whose store is gone: refused by default (``run`` needs the store
                           ``init-store`` made, with or without the legacy flag); and, recorded as a
                           FINDING, what an operator's explicit ``init-store`` on the lost path does.
``bond``                   (gate B2, on a second testnet of its own: the bonded witnesses' constellation S
                           and a bond home Y, plus three auditor processes with the secure defaults) post and
                           publish a bond for every witness of S, verify the cover as a holder, make one witness
                           equivocate, collect its bond as a third party, and record before/after cover.
``paid_stamps``            (gate B2, on a third testnet of its own, started with ``python -m testnet.up --stamps``: a
                           payment home H and a stamp-requiring constellation S with a ``sigil.deskd`` process per
                           witness) a wallet with no stamps takes the free starter allowance, then buys stamps from
                           every desk of S with ONE payment, spends with them, and survives a desk that is killed
                           mid-purchase (resumed with ``buy-stamps --resume``, charged once).

The result is JSON on ``--out`` (schema_version 1): per drill ``passed``, the gate it evidences,
step-by-step observations and, where a drill found something an operator must know, ``findings``.
The exit status is 0 only if every drill passed. A local run is evidence about this build only; it cannot
substitute for the external, independently operated parts of gates A2 to A4 (docs/RELEASE_GATES.md).
"""

import argparse
import hashlib
import json
import os
import platform
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import time
import urllib.request
from datetime import datetime, timezone

from bench.common import manual_spend
from sigil import KeyPair, Wallet, locks, model, wallet_store
from sigil.server import RemoteNetwork, RemoteWitness
from sigil.wallet import request_seal
from sigil.witness import Rejected
from sigil.witnessd import load_key

from .launcher import ROOT, Testnet, _env, _witnessd

SCHEMA_VERSION = 1
PASSPHRASE = "drill passphrase, not a secret"


class DrillFailure(Exception):
    pass


def expect(condition, message: str) -> None:
    if not condition:
        raise DrillFailure(message)


class Drills:
    def __init__(self, work: str, *, constellations: int = 1, witnesses: int = 4):
        self.work = work
        self.tn = Testnet(os.path.join(work, "network"))
        self.tn.create(constellations=constellations, witnesses=witnesses)
        self.directory_file = self.tn.path("directory.json")
        self.cids = list(self.tn.directory())
        self.passphrase_file = os.path.join(work, "passphrase")
        with open(self.passphrase_file, "w") as f:
            os.chmod(self.passphrase_file, 0o600)
            f.write(PASSPHRASE + "\n")
        self.asset = None
        self.log: list = []  # the current drill's observations
        self._commands: list | None = None  # while set, every command run is recorded here (bond drill)
        self._subst: dict = {}

    # ----------------------------------------------------------------- helpers

    def note(self, what: str, **detail) -> None:
        self.log.append({"step": what, **detail})

    def wallet_dir(self, name: str) -> str:
        return os.path.join(self.work, "wallets", name)

    def cli(self, wallet: str, *args: str, offline: bool = False, expect_error: str | bool | None = None,
            passphrase: bool = True, wallet_path: str | None = None, timeout: float = 90, record: bool = True,
            passphrase_file: str | None = None):
        """One ``sigil.cli`` process. Returns its JSON result, or the error object when ``expect_error``."""
        cmd = [sys.executable, "-m", "sigil.cli", "--wallet", wallet_path or self.wallet_dir(wallet)]
        if passphrase:
            cmd += ["--passphrase-file", passphrase_file or self.passphrase_file]
        if not offline:
            cmd += ["--directory", self.directory_file]
        cmd += list(args)
        if self._commands is not None and record:
            self._commands.append(self.render(["python", "-m", "sigil.cli", *cmd[3:]]))
        r = subprocess.run(cmd, cwd=ROOT, env=_env(), capture_output=True, text=True, timeout=timeout,
                           stdin=subprocess.DEVNULL)
        if expect_error is not None:
            expect(r.returncode == 1, f"{args[0]}: expected an error, got exit {r.returncode}: {r.stdout[:200]}")
            try:
                error = json.loads(r.stderr)
            except ValueError:
                raise DrillFailure(f"{args[0]}: error was not JSON: {r.stderr[:200]}") from None
            if isinstance(expect_error, str):
                expect(error.get("error") == expect_error,
                       f"{args[0]}: expected {expect_error}, got {error.get('error')}: {error.get('message')}")
            return error
        expect(r.returncode == 0, f"{args[0]} failed: {(r.stderr or r.stdout)[:400]}")
        return json.loads(r.stdout)

    def render(self, argv: list) -> str:
        """A command line for the record, with this run's paths, keys and ids replaced by the names the
        runbook (docs/OPERATOR_TESTNET.md) uses."""
        text = " ".join(argv)
        for value, name in sorted(self._subst.items(), key=lambda kv: -len(kv[0])):
            text = text.replace(value, name)
        # The four witnesses and bonds are done one after the other by the same command: one line for all.
        text = re.sub(r"\$(WITNESS|BOND)\d", r"$\1", text)
        return re.sub(r"(bond-address|bond-payment|bonds)-\d\.json", r"\1.json", text)

    def address_file(self, wallet: str, label: str) -> str:
        path = os.path.join(self.work, f"{wallet}-address-{label}.json")
        with open(path, "w") as f:
            json.dump(self.cli(wallet, "address"), f)
        return path

    def balance(self, wallet: str) -> int:
        return self.cli(wallet, "balance", self.asset, offline=True, passphrase=False)[self.asset]

    def pay(self, sender: str, receiver: str, amount: int, label: str) -> dict:
        """sender pays receiver; returns the payment tid and the receiver's receipt."""
        out = os.path.join(self.work, f"payment-{label}.json")
        sent = self.cli(sender, "pay", self.address_file(receiver, label), self.asset, str(amount), "--out", out)
        received = self.cli(receiver, "receive", out, "--deep")
        expect([(r["asset"], r["amount"]) for r in received["received"]] == [(self.asset, amount)],
               f"receipt differs from the payment: {received}")
        return {"tid": sent["tid"], "file": out}

    def votes_by(self, wallet: str, pk: str) -> list:
        """``(sigil, tid, sig)`` of every vote of witness ``pk`` in ``wallet``'s saved dossier."""
        dossier = self.cli(wallet, "export-dossier", passphrase=False)
        return [(s["sigil"], s["tid"], v["sig"]) for s in dossier["seals"].values()
                for v in s["votes"] if v["witness"] == pk]

    def info_pk(self, i: int) -> str:
        with urllib.request.urlopen(self.tn.url(i) + "/v0/info", timeout=3) as r:
            return json.loads(r.read())["ok"]["pk"]

    def witness_with_votes(self, wallet: str, candidates: list) -> tuple:
        for i in candidates:
            pk = self.info_pk(i)
            votes = self.votes_by(wallet, pk)
            if votes:
                return i, pk, votes
        raise DrillFailure("no witness of the constellation voted in the recorded payments")

    # ------------------------------------------------------------------ drills

    def drill_payment(self):
        """Gate A1: payment end to end between two wallet processes (and constellations, with --two)."""
        os.makedirs(os.path.join(self.work, "wallets"), exist_ok=True)
        alice_home, bob_home = self.cids[0], self.cids[-1]
        init = self.cli("alice", "init", "--home", alice_home)
        expect(init.get("encrypted") is True, f"wallet keys are not encrypted: {init}")
        self.cli("bob", "init", "--home", bob_home)
        self.note("wallets initialised with encrypted keys", alice_home=alice_home[:12], bob_home=bob_home[:12],
                  cross_constellation=alice_home != bob_home)
        self.asset = self.cli("alice", "issue", "DRILL", "1000")["asset"]
        paid = self.pay("alice", "bob", 300, "first")
        expect((self.balance("alice"), self.balance("bob")) == (700, 300), "balances after the first payment")
        again = self.cli("bob", "receive", paid["file"], "--deep")
        expect(again == {"already": True, "received": []}, f"a repeated receipt credited again: {again}")
        self.note("payment received once", tid=paid["tid"], alice=700, bob=300, repeated_receipt="already")
        return {"tid": paid["tid"]}

    def drill_same_store_restart(self):
        """Gates A1/A3 (local part): a SIGKILLed witness restarts on its own store and remembers its votes."""
        constellation = [i for i, w in enumerate(self.tn.witnesses) if w["cid"] == self.cids[0]]
        victim, pk, votes = self.witness_with_votes("alice", constellation)
        sigil, tid, sig = votes[0]
        self.tn.kill(victim, signal.SIGKILL)
        self.note("witness SIGKILLed", witness=self.tn.witnesses[victim]["name"])
        paid = self.pay("alice", "bob", 50, "while-down")  # f = 1 is tolerated
        self.note("payment completed with the witness down", tid=paid["tid"])
        self.tn.start(victim)  # same key, store and port
        self.tn.wait_ready(victim)
        remembered = {(v["tid"], v["sig"]) for v in RemoteWitness(self.tn.url(victim), timeout=3).status(sigil)["votes"]}
        expect((tid, sig) in remembered, "the restarted witness forgot a vote it had given")
        self.note("earlier vote remembered after restart", sigil=sigil[:16], tid=tid)
        paid = self.pay("alice", "bob", 25, "after-restart")
        expect((self.balance("alice"), self.balance("bob")) == (625, 375), "balances after the restart")
        self.note("payment completed after the restart", tid=paid["tid"])

    def drill_lost_quorum(self):
        """Gates A1/A3 (local part): below quorum nothing completes; with quorum back the payment is recovered."""
        constellation = [i for i, w in enumerate(self.tn.witnesses) if w["cid"] == self.cids[0]]
        down = constellation[:2]
        stores = {i: os.stat(self.tn.witnesses[i]["store"]).st_ino for i in down}
        for i in down:
            self.tn.kill(i, signal.SIGKILL)
        self.note("two of four witnesses SIGKILLed", witnesses=[self.tn.witnesses[i]["name"] for i in down])
        out = os.path.join(self.work, "payment-lost-quorum.json")
        self.cli("alice", "pay", self.address_file("bob", "lost-quorum"), self.asset, "100", "--out", out,
                 expect_error="SealFailed")
        expect(not os.path.exists(out), "a payment file was written without a quorum")
        expect(self.balance("bob") == 375, "the recipient was credited without a quorum")
        pending = self.cli("alice", "pending", offline=True, passphrase=False)["pending"]
        expect(len(pending) == 1, f"expected one pending payment, got {pending}")
        self.note("payment stopped: no file, recipient unchanged, one pending id", tid=pending[0])
        for i in down:
            self.tn.start(i)
        for i in down:
            self.tn.wait_ready(i)
        expect(all(os.stat(self.tn.witnesses[i]["store"]).st_ino == stores[i] for i in down),
               "a witness store was replaced")
        self.note("quorum restored on the same stores")
        recovered = os.path.join(self.work, "payment-recovered.json")
        done = self.cli("alice", "recover-payment", pending[0], "--out", recovered)
        expect(done["tid"] == pending[0], "recovered a different payment")
        got = self.cli("bob", "receive", recovered, "--deep")
        expect([r["amount"] for r in got["received"]] == [100], f"recovered payment receipt: {got}")
        again = self.cli("bob", "receive", recovered, "--deep")
        expect(again == {"already": True, "received": []}, "the recovered payment credited twice")
        expect((self.balance("alice"), self.balance("bob")) == (525, 475), "balances after recovery")
        self.note("payment recovered and credited exactly once", tid=pending[0], alice=525, bob=475)

    def drill_wallet_backup_restore(self):
        """Gate A4: wallet backup -> restore -> pay; plaintext and concurrent use are refused."""
        archive = os.path.join(self.work, "alice-backup.tar")
        saved = self.cli("alice", "backup", "--out", archive, offline=True)
        expect(saved["encrypted_keys"] is True, "the backup holds unencrypted keys")
        self.note("encrypted wallet backed up", files=saved["files"])
        restored_dir = self.wallet_dir("alice-restored")
        done = self.cli("alice-restored", "restore", archive, offline=True, passphrase=False, wallet_path=restored_dir)
        expect("warning" in done, "restore did not carry its snapshot warning")
        expect(self.balance("alice-restored") == 525, "the restored wallet's balance differs from the original")
        self.note("restored into a new directory; balance matches", balance=525)
        wrong = os.path.join(self.work, "wrong-passphrase")
        with open(wrong, "w") as f:
            os.chmod(wrong, 0o600)
            f.write("not the passphrase\n")
        saved_pf, self.passphrase_file = self.passphrase_file, wrong
        try:
            self.cli("alice-restored", "address", expect_error=True)
        finally:
            self.passphrase_file = saved_pf
        self.note("the restored keys stay encrypted: a wrong passphrase is refused")
        # The original wallet is not used again: pledges made after a backup are unknown to a restore.
        paid = self.pay("alice-restored", "bob", 25, "restored")
        expect((self.balance("alice-restored"), self.balance("bob")) == (500, 500), "balances after the restored payment")
        self.note("restored wallet paid and the recipient verified the payment", tid=paid["tid"])
        # Concurrent state-changing commands: the wallet lock turns a second one into WalletBusy.
        with wallet_store.wallet_lock(self.wallet_dir("bob"), 0):
            self.cli("bob", "address", expect_error="WalletBusy")
        self.cli("bob", "address")
        self.note("a state-changing command on a busy wallet is refused (WalletBusy), then works")
        plain = self.wallet_dir("plain")
        self.cli("plain", "init", "--home", self.cids[0], "--no-encrypt", passphrase=False)
        self.cli("plain", "backup", "--out", os.path.join(self.work, "plain.tar"), offline=True, passphrase=False,
                 expect_error="CliError")
        self.note("a plaintext-key wallet is not backed up without --allow-plaintext-keys", wallet=plain)

    def _raw_witness(self, i: int, *extra: str) -> subprocess.Popen:
        """The daemon on witness ``i``'s key, store path and port, started by hand."""
        w = self.tn.witnesses[i]
        cmd = [sys.executable, "-m", "sigil.witnessd", "run", "--key", w["key"], "--registry", self.tn.path("registry.json"),
               "--constellation", w["cid"], "--store", w["store"], "--host", self.tn.host, "--port", str(w["port"]), *extra]
        with open(w["log"], "a") as log:
            return subprocess.Popen(cmd, cwd=ROOT, env=_env(), stdout=log, stderr=subprocess.STDOUT,
                                    stdin=subprocess.DEVNULL)

    def drill_lost_store_quarantine(self):
        """Gate A4: a witness restarted without its store must not rejoin silently.

        Enforced by default in both daemons: ``run`` and ``standby`` start only from a store that
        ``init-store`` initialised, so a missing or emptied store is refused (the legacy
        ``--require-existing-store`` flag is a no-op). What is NOT enforceable: an operator who runs
        ``init-store`` again on the lost path makes a new, empty store for the old key. That is recorded
        as a FINDING (the procedure is to quarantine the key and rotate), after the drill has shown it.
        """
        constellation = [i for i, w in enumerate(self.tn.witnesses) if w["cid"] == self.cids[0]]
        victim, pk, votes = self.witness_with_votes("alice", constellation)
        sigil, tid, _ = votes[0]
        w = self.tn.witnesses[victim]
        self.tn.kill(victim, signal.SIGKILL)
        parked = []
        for name in os.listdir(os.path.dirname(w["store"])):
            path = os.path.join(os.path.dirname(w["store"]), name)
            if path == w["store"] or path.startswith(w["store"] + "-") or path.startswith(w["store"] + "."):
                os.rename(path, path + ".quarantined")
                parked.append(path)
        expect(parked, "found no store file to remove")
        self.note("store moved aside (a lost store)", witness=w["name"], files=len(parked))
        try:
            # 1. the launcher restarts the witness: the daemon refuses (no init-store is run again).
            self.tn.start(victim)
            try:
                self.tn.wait_ready(victim, timeout=15)
            except RuntimeError as e:
                self.note("launcher restart refused: the daemon exited", reason=str(e).splitlines()[-1][:200])
            else:
                raise DrillFailure("the launcher restarted a witness whose store was gone")
            expect(not os.path.exists(w["store"]), "the refused start created a store")
            self.tn.kill(victim)  # reap
            # 2. the same restart by hand, with and without the deprecated flag: refused by default.
            for extra in ((), ("--require-existing-store",)):
                proc = self._raw_witness(victim, *extra)
                try:
                    code = proc.wait(15)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()
                    raise DrillFailure(f"a witness with a lost store started by default (flags {extra})") from None
                expect(code != 0, f"a restart on a lost store exited 0 (flags {extra})")
                expect(not os.path.exists(w["store"]), "the refused start created a store")
                self.note("restart on a lost store refused by default", flags=list(extra), exit_code=code)
            # 3. FINDING: an explicit init-store on the lost path is an operator decision no daemon can veto.
            self.tn.init_store(victim)
            reinit = self._raw_witness(victim)
            try:
                deadline = time.monotonic() + 20
                rejoined = False
                while time.monotonic() < deadline and reinit.poll() is None:
                    try:
                        rejoined = RemoteWitness(self.tn.url(victim), timeout=1).pk == pk
                        break
                    except Exception:
                        time.sleep(0.1)
                forgot = None
                if rejoined:
                    try:
                        held = {(v["tid"]) for v in RemoteWitness(self.tn.url(victim), timeout=3).status(sigil)["votes"]}
                        forgot = tid not in held
                    except Rejected:
                        forgot = True
            finally:
                reinit.kill()
                reinit.wait()
            self.note("restart after an explicit init-store on the lost path", rejoined=rejoined, forgot_its_votes=forgot)
            if rejoined:
                self.findings.append({
                    "id": "lost-store-explicit-reinit",
                    "severity": "operational hazard",
                    "summary": "A missing or emptied store is refused by default, but `init-store` on the lost path "
                               "creates a new store for the old key, which then joins version 0 again and serves, "
                               "having forgotten every vote it gave; it could vote for a conflicting spend of a sigil "
                               "it already bound. No daemon can tell that deliberate act from a first start. Only the "
                               "operator procedure prevents it: a key whose store is lost is quarantined, never "
                               "re-initialised, and the witness is rotated out (docs/OPERATOR_TESTNET.md, Lost store).",
                    "observed_forgot_vote": forgot,
                })
        finally:
            for path in parked:
                for leftover in (path, path + "-wal", path + "-shm"):
                    if os.path.exists(leftover) and os.path.exists(leftover + ".quarantined"):
                        os.remove(leftover)  # the empty store the unguarded start created
                if os.path.exists(path + ".quarantined"):
                    os.rename(path + ".quarantined", path)
            self.note("original store restored; testnet usable again")
        self.tn.start(victim)
        self.tn.wait_ready(victim)
        expect(RemoteWitness(self.tn.url(victim), timeout=3).status(sigil)["votes"], "the original store did not come back")

    # ------------------------------------------------------------------- bonds

    BOND_AMOUNT = 1000
    BOND_DAYS = 100

    def drill_bond(self):
        """Gate B2: post, publish, verify and COLLECT a witness bond, the claim drill of docs/OPERATOR_TESTNET.md.

        A second testnet of its own (so the drills above keep their one constellation): S, four witnesses of
        which the last is the chaos suite's equivocating witness process holding a real member key, and Y, the
        bond home, with no member in common. Three auditor processes run with the secure defaults. Every wallet
        action is a ``sigil.cli`` process with encrypted keys; the only library code is the double spender
        (the CLI never signs two spends of one coin). The commands run are recorded in the result.
        """
        net = Testnet(os.path.join(self.work, "bond-net"))
        S, Y = net.create(constellations=2, witnesses=4)
        s_idx = [i for i, w in enumerate(net.witnesses) if w["cid"] == S]
        byz = s_idx[3]
        net.witnesses[byz]["byzantine"] = True
        bond_files = {i: os.path.join(self.work, f"bonds-{n}.json") for n, i in enumerate(s_idx)}
        for i in s_idx:
            net.witnesses[i]["args"] = ["--bonds", bond_files[i]]
        net._save()
        saved = (self.tn, self.directory_file, self.cids)
        self.tn, self.directory_file, self.cids = net, net.path("directory.json"), [S, Y]
        commands: list = []
        self._commands = commands
        try:
            net.start_all()
            return self._bond_drill(net, S, Y, s_idx, byz, bond_files, commands)
        finally:
            self._commands = None
            net.stop_all(signal.SIGKILL)
            self.tn, self.directory_file, self.cids = saved

    def _bond_drill(self, net, S, Y, s_idx, byz, bond_files, commands):
        pk = {i: load_key(net.witnesses[i]["key"]).pk for i in s_idx}
        self._subst = {self.passphrase_file: "$PASSFILE", self.directory_file: "$DIR",
                       self.work + "/wallets/": "$WALLETS/", self.work + "/": "$WORK/", S: "$S", Y: "$Y",
                       **{pk[i]: f"$WITNESS{n}_PK" for n, i in enumerate(s_idx)},
                       **{net.witnesses[i]["key"]: f"$WITNESS{n}_KEY" for n, i in enumerate(s_idx)}}
        for who, home, other in (("b-op", Y, S), ("b-bob", S, Y), ("b-carol", S, Y), ("b-dave", Y, S)):
            self.cli(who, "init", "--home", home)
            self.cli(who, "trust", other)
        self.note("wallets of the operator, two payers and a third party initialised (encrypted keys)",
                  operator_home="Y", payers_home="S", third_party_home="Y")
        auditors = net.start_auditors(3, {"beneficiary": {"home": Y, "lock": locks.sig(KeyPair.generate().pk)},
                                          "claimer_bps": 1000, "require_real_conflict": True})
        urls = [a["url"] for a in auditors]
        self._subst.update({a["pk"]: f"$AUDITOR{n}_PK" for n, a in enumerate(auditors)})
        self._subst.update({a["url"]: f"$AUDITOR{n}_URL" for n, a in enumerate(auditors)})
        self.note("three auditors running with the secure defaults (no opt-out flag)", auditors=[a["pk"] for a in auditors])
        # 1. Post: one bond per witness of S, at Y, by the operator's CLI wallet.
        asset = self.cli("b-op", "issue", "STAKE", str(self.BOND_AMOUNT * 4), "--home", Y)["asset"]
        self._subst[asset] = "$ASSET"
        refs = {}
        for i in s_idx:
            args = ["--witness", pk[i], "-k", "2", "--unbond-days", str(self.BOND_DAYS)]
            for a in auditors:
                args += ["--auditor", a["pk"]]
            addr = os.path.join(self.work, f"bond-address-{i}.json")
            with open(addr, "w") as f:
                json.dump(self.cli("b-op", "bond-address", *args), f)
            out = os.path.join(self.work, f"bond-payment-{i}.json")
            self.cli("b-op", "pay", addr, asset, str(self.BOND_AMOUNT), "--out", out)
            with open(out) as f:
                refs[i] = json.load(f)["refs"][0]
        self._subst.update({f"{r['tx']}:{r['i']}": f"$BOND{n}" for n, r in enumerate(refs.values())})
        self.note("bonds posted at Y: one per witness of S, 100 days to the unbond time, 3 auditors, k = 2",
                  bonds=[f"{r['tx']}:{r['i']}" for r in refs.values()])
        # 2. Publish: bonds-sign, which the daemons serve from --bonds (re-read on each request, no restart).
        dossier = os.path.join(self.work, "operator-dossier.json")
        with open(dossier, "w") as f:
            json.dump(self.cli("b-op", "export-dossier", passphrase=False), f)
        for i in s_idx:
            ref = refs[i]
            cmd = ["bonds-sign", "--key", net.witnesses[i]["key"], "--constellation", S, "--bond", f"{ref['tx']}:{ref['i']}",
                   "--dossier", dossier, "--out", bond_files[i]]
            commands.append(self.render(["python", "-m", "sigil.witnessd", *cmd]))
            _witnessd(*cmd)
        # 3. Verify as a holder: cover before.
        export = os.path.join(self.work, "bonds")
        before = self.cli("b-dave", "bonds", S, "--export-dir", export)
        expect(all(w["bonds"] and w["bonds"][0]["ok"] for w in before["witnesses"]), f"a bond does not verify: {before}")
        expect(sum(before["cover"].values()) == 2 * self.BOND_AMOUNT and before["unbonded"] == [],
               f"unexpected cover before: {before['cover']}")
        bond_file = os.path.join(export, next(n for n in os.listdir(export) if n.startswith(pk[byz][:12])))
        self._subst[bond_file] = "$BOND_FILE"
        self.note("holder verified all four bonds", cover=before["cover"], needed=before["needed"], n=before["n"])
        # 4. The operator cannot unbond early: the bond home's witnesses refuse.
        r = refs[byz]
        self.cli("b-op", "unbond", "--bond", f"{r['tx']}:{r['i']}", expect_error="SealFailed")
        self.note("the operator's early unbond was refused by the bond home (SealFailed), the bond is untouched")
        # 5. One witness equivocates (the process votes for both of two conflicting spends).
        payment, proof_tids = self._double_spend(net, S, byz, pk[byz])
        self.cli("b-bob", "receive", payment)
        found = self.cli("b-bob", "gossip", "--scan", "10")
        expect(found["new_proofs"] == [pk[byz]], f"the payer found no proof: {found}")
        expect(self.cli("b-carol", "gossip")["new_proofs"] == [pk[byz]], "gossip did not spread the proof")
        proofs = os.path.join(self.work, "proofs.json")
        self.cli("b-bob", "gossip", "--out", proofs)
        with open(proofs) as f:
            proof = json.load(f)["proofs"][0]
        proof_hash = hashlib.sha256(json.dumps(proof, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
        self.note("conflicting votes found by a payer, spread by gossip", proof_sha256=proof_hash, tids=sorted(proof_tids))
        # 6. A single auditor cannot sign; a proof on an invented constellation is refused by every auditor.
        receipt = os.path.join(self.work, "receipt.json")
        err = self.cli("b-dave", "claim-bond", "--bond", bond_file, "--gossip", "--out", receipt, "--auditor", urls[0],
                       expect_error="CliError")
        expect("only 1 of the 2" in err["message"], f"one auditor alone: {err['message']}")
        invented = os.path.join(self.work, "invented-proof.json")
        with open(invented, "w") as f:
            json.dump(self._invented_proof(net.witnesses[byz]["key"], pk[byz]), f)
        err = self.cli("b-dave", "claim-bond", "--bond", bond_file, "--proof", invented, "--out", receipt,
                       *sum((["--auditor", u] for u in urls), []), expect_error="CliError")
        expect("only 0 of the 2" in err["message"] and "known charter" in err["message"],
               f"an invented constellation: {err['message']}")
        self.note("one auditor alone refused (nothing spent); a proof on an invented constellation refused by every auditor")
        # 7. Collect as a third party.
        claim = self.cli("b-dave", "claim-bond", "--bond", bond_file, "--gossip", "--out", receipt,
                         *sum((["--auditor", u] for u in urls), []))
        expect((claim["claimer"]["amount"], claim["beneficiary"]["amount"]) == (100, 900), f"shares: {claim}")
        expect(self.balance_of("b-dave", asset) == 100, "the claimer was not paid its share")
        sigs = self._claim_signatures(claim["tid"])
        expect(set(sigs) == set(claim["auditors"]) and len(sigs) >= 2, f"auditor signatures: {sigs}")
        self.note("bond collected by a third party", claim_tid=claim["tid"], claimer=claim["claimer"],
                  beneficiary={k: claim["beneficiary"][k] for k in ("ref", "amount")}, auditors=sorted(sigs))
        # 8. After: spent for every holder, cover down, a second claim refused.
        after = {}
        for who in ("b-bob", "b-carol", "b-dave", "b-op"):
            rep = self.cli(who, "bonds", S, "--min-unbond-days", "90")
            spent = next(w for w in rep["witnesses"] if w["witness"] == pk[byz])["bonds"][0]
            expect((spent["unspent"], spent["value"]) == (False, 0), f"{who} still sees the bond: {spent}")
            expect(rep["unbonded"] == [pk[byz]], f"{who}: unbonded {rep['unbonded']}")
            after[who] = rep["cover"]
        expect(len({json.dumps(c, sort_keys=True) for c in after.values()}) == 1
               and sum(after["b-dave"].values()) == self.BOND_AMOUNT, f"cover after: {after}")
        err = self.cli("b-carol", "claim-bond", "--bond", bond_file, "--gossip", "--out", receipt + ".again",
                       *sum((["--auditor", u] for u in urls), []), expect_error="CliError")
        expect("bond already spent" in err["message"], f"second claim: {err['message']}")
        self.note("every holder sees the bond spent (value 0); a second claim is refused", cover_after=after["b-dave"])
        return {"bond_ids": [f"{r['tx']}:{r['i']}" for r in refs.values()],
                "equivocator_bond": f"{refs[byz]['tx']}:{refs[byz]['i']}", "accused": pk[byz], "proof_sha256": proof_hash,
                "claim_tid": claim["tid"], "auditor_signatures": sigs, "cover_before": before["cover"],
                "cover_after": after["b-dave"], "commands": list(dict.fromkeys(commands))}

    def _double_spend(self, net, S, byz, byz_pk) -> tuple:
        """Mallory (library code: the CLI wallet never signs two spends of one coin) pays Bob; the equivocating
        witness is also asked to vote for a payment to Carol. Returns Bob's payment file and the two tids."""
        rn = RemoteNetwork(net.directory())
        mallory = Wallet("mallory", rn, S)
        usd = mallory.issue("USD", 100)
        refs, _ = mallory.select(usd, 100)
        bob = self.cli("b-bob", "address", "--home", S, record=False)
        carol = self.cli("b-carol", "address", "--home", S, record=False)
        h1, b1, u1, r1 = manual_spend(mallory, refs, [model.parcel(S, usd, 100, bob["lock"], bob["salt"])])
        h2, _b2, _u2, r2 = manual_spend(mallory, refs, [model.parcel(S, usd, 100, carol["lock"], carol["salt"])])
        mallory.dossier.add_seal(request_seal(rn, r1[0]))
        mallory.dossier.add_transition(h1, b1, u1)
        v2 = RemoteWitness(net.url(byz)).spend(r2[0])
        expect(v2["witness"] == byz_pk and v2["tid"] == model.transition_id(h2), "the equivocator did not vote twice")
        tid1 = model.transition_id(h1)
        path = os.path.join(self.work, "payment-to-bob.json")
        with open(path, "w") as f:
            json.dump({"dossier": json.loads(mallory.dossier.ancestry([tid1]).to_json()), "refs": [model.ref(tid1, 0)]}, f)
        return path, (tid1, model.transition_id(h2))

    def _invented_proof(self, key_file, byz_pk) -> dict:
        """What the witness's operator can sign: two conflicting votes for a constellation that does not exist."""
        kp, votes = load_key(key_file), []
        for tid in ("11" * 32, "22" * 32):
            v = {"constellation": "ff" * 32, "version": 0, "witness": byz_pk, "sigil": "ab" * 32, "gen": 0, "tid": tid,
                 "time": int(time.time())}
            v["sig"] = kp.sign("vote", model.vote_payload(v))
            votes.append(v)
        return {"a": votes[0], "b": votes[1]}

    def balance_of(self, wallet: str, asset: str) -> int:
        return self.cli(wallet, "balance", asset, offline=True, passphrase=False, record=False).get(asset, 0)

    def _claim_signatures(self, tid: str) -> dict:
        """``{auditor pk: signature}`` in the claim transition's unlock, from the claimer's dossier."""
        dossier = self.cli("b-dave", "export-dossier", passphrase=False, record=False)
        unlocks = dossier["transitions"][tid]["unlocks"]
        return dict(next(iter(unlocks.values()))["sigs"])

    # ------------------------------------------------------------ paid stamps

    STAMP_PRICE = 5

    def tool(self, module: str, *args: str, timeout: float = 120) -> subprocess.CompletedProcess:
        """``python -m module args`` (recorded like a CLI command); the caller reads the result."""
        if self._commands is not None:
            self._commands.append(self.render(["python", "-m", module, *args]))
        return subprocess.run([sys.executable, "-m", module, *args], cwd=ROOT, env=_env(), capture_output=True,
                              text=True, timeout=timeout, stdin=subprocess.DEVNULL)

    def drill_paid_stamps(self):
        """Gate B2 (payment-gate proof): stamps are sold only through desks, and one payment pays every desk.

        A third testnet of its own, started the way an operator does (``testnet.up --stamps``): H, the unstamped
        payment home, and S, four witnesses that require a stamp per spend, each with a ``sigil.deskd`` process.
        Every wallet action is a ``sigil.cli`` process with encrypted keys; the only other things done by hand are
        killing and restarting one desk (the library, not a command). The commands run are recorded in the result.
        """
        net_dir = os.path.join(self.work, "stamps-net")
        commands: list = []
        self._commands = commands
        directory = os.path.join(net_dir, "directory.json")
        saved = (self.tn, self.directory_file, self.cids)
        try:
            self._subst = {self.passphrase_file: "$PASSFILE", directory: "$DIR", net_dir + "/desks/passphrase": "$DESKPASS",
                           net_dir + "/desks/treasury": "$TREASURY", net_dir: "$NET",
                           self.work + "/wallets/": "$WALLETS/", self.work + "/": "$WORK/"}
            up = self.tool("testnet.up", "--dir", net_dir, "--constellations", "2", "--witnesses", "4", "--stamps")
            expect(up.returncode == 0, f"testnet.up failed: {(up.stderr or up.stdout)[-500:]}")
            net = Testnet(net_dir)   # ``testnet.up`` made it; this object reads its state and controls the desks
            try:
                self.tn, self.directory_file, self.cids = net, directory, list(net.directory())
                detail = self._paid_stamps_drill(net, commands)
            except BaseException:
                self.tool("testnet.down", "--dir", net_dir)
                net.stop_all(signal.SIGKILL)
                raise
            down = self.tool("testnet.down", "--dir", net_dir)
            expect(down.returncode == 0 and "stopped 8 witnesses and 4 desks" in down.stdout, f"testnet.down: {down.stdout}{down.stderr}")
            self.note("testnet.down stopped every witness and desk")
            detail["commands"] = list(dict.fromkeys(commands))
            return detail
        finally:
            self._commands = None
            self.tn, self.directory_file, self.cids = saved

    def _paid_stamps_drill(self, net, commands):
        H, S = list(net.directory())
        s_idx = [i for i, w in enumerate(net.witnesses) if w["cid"] == S]
        ds = net.desk_state
        asset, price = ds["asset"], ds["price"]
        directory = self.directory_file
        self._subst.update({H: "$H", S: "$S", asset: "$ASSET"})
        expect(len(net.desks()) == 4 and net.desks() == s_idx, "a desk per stamped witness was not started")
        self.note("stamp-requiring constellation S: a witness and a desk process each; H, the payment home, needs no stamps",
                  desks=[net.witnesses[i]["desk"]["url"] for i in s_idx], price=price, asset=asset)
        # 1. The preflight reaches every desk, compares it with its witness's advertisement and obtains a quote.
        pre = self.tool("testnet.preflight", "--registry", net.path("registry.json"), "--directory", directory, "--allow-http")
        expect(pre.returncode == 0, f"preflight: {pre.stdout[-600:]}{pre.stderr[-300:]}")
        self.note("preflight passed: every witness refuses tokenless sell_stamp; every desk is reachable, agrees with its "
                  "witness and quoted the advertised price")
        # 2. A wallet whose coins live at S has no stamps, and spending needs one from every witness.
        for who in ("ps-alice", "ps-bob"):
            self.cli(who, "init", "--home", S)
            self.cli(who, "trust", H)
        address = os.path.join(self.work, "ps-alice-address.json")
        with open(address, "w") as f:
            json.dump(self.cli("ps-alice", "address"), f)
        funding = os.path.join(self.work, "ps-funding.json")
        self.cli("treasury", "pay", address, asset, "1000", "--out", funding, wallet_path=ds["treasury"],
                 passphrase_file=ds["passphrase"])
        got = self.cli("ps-alice", "receive", funding, "--deep")
        expect([(r["asset"], r["amount"]) for r in got["received"]] == [(asset, 1000)], f"funding: {got}")
        self.note("the treasury (a funded wallet at H) paid a wallet at S 1000 of the price asset", alice=1000)
        # 3. The starter allowance: free, bounded stamps, to make the first payment.
        starter = self.cli("ps-alice", "buy-stamps", S, "3", "--starter")
        expect(starter["errors"] == [] and sorted(starter["stamps"].values()) == [3] * 4 and starter["spent"] == {},
               f"starter: {starter}")
        self.note("starter allowance: 3 stamps from each of the four desks, nothing paid", stamps=sorted(starter["stamps"].values()))
        again = self.cli("ps-alice", "buy-stamps", S, "1", "--starter")
        expect(again["errors"] and {e["status"] for e in again["errors"]} == {403}, f"a second starter was not refused: {again}")
        self.note("a second request in the same window is refused by every desk (403, with retry_after)")
        # 4. ONE payment pays the four desks.
        bought = self.cli("ps-alice", "buy-stamps", S, "2")
        expect(bought["errors"] == [], f"purchase: {bought['errors']}")
        (payment,) = bought["payments"]
        expect(payment["outputs"] == 4 and payment["amount"] == 4 * 2 * price, f"payment: {payment}")
        expect({o["payment_tid"] for o in bought["orders"]} == {payment["tid"]}, "orders were paid by different transitions")
        expect(sorted(bought["stamps"].values()) == [4] * 4, f"stamps after the purchase: {bought['stamps']}")
        expect(self.balance_of("ps-alice", asset) == 1000 - 4 * 2 * price, "alice's balance after the purchase")
        desk_balances = self.desk_balances(net, s_idx, asset)
        expect(desk_balances == [2 * price] * 4, f"desk balances: {desk_balances}")
        self.note("ONE payment transition with one output per desk bought 2 stamps at each of the four witnesses",
                  payment_tid=payment["tid"], outputs=payment["outputs"], paid=payment["amount"], desk_balances=desk_balances)
        # 5. Spend with the stamps: each witness redeems one.
        bob = os.path.join(self.work, "ps-bob-address.json")
        with open(bob, "w") as f:
            json.dump(self.cli("ps-bob", "address"), f)
        out = os.path.join(self.work, "ps-payment.json")
        self.cli("ps-alice", "pay", bob, asset, "10", "--out", out)
        self.cli("ps-bob", "receive", out, "--deep")
        left = self.cli("ps-alice", "buy-stamps", S, "1", "--resume")
        expect(sorted(left["stamps"].values()) == [3] * 4, f"stamps left after one payment: {left['stamps']}")
        self.note("a payment at S spent one stamp at each witness; bob verified and received it", alice_stamps_left=3, bob=10)
        # 6. A desk is killed mid-purchase: the others deliver, the order resumes, the charge is once.
        victim = s_idx[0]
        d = net.witnesses[victim]["desk"]
        net.kill_desk(victim, signal.SIGKILL)
        net.start_desk(victim, detach=True, env={"SIGIL_DESK_CRASH_AT": "after_receive_save"})
        net.wait_desk_ready(victim)
        self.note("one desk restarted with its crash hook: it kills itself after taking a payment, before signing",
                  desk=d["name"])
        paid_before = self.balance_of("ps-alice", asset)
        hurt = self.cli("ps-alice", "buy-stamps", S, "2")
        expect(len(hurt["payments"]) == 1 and hurt["payments"][0]["outputs"] == 4, f"payments: {hurt['payments']}")
        expect({e["witness"] for e in hurt["errors"]} == {load_key(net.witnesses[victim]["key"]).pk}
               and all(e["paid"] for e in hurt["errors"]), f"errors: {hurt['errors']}")
        expect(sorted(hurt["stamps"].values()) == [2, 4, 4, 4], f"stamps with a desk down: {hurt['stamps']}")
        expect(self.balance_of("ps-alice", asset) == paid_before - 4 * 2 * price, "all four desks were paid, once")
        self.note("the desk died mid-purchase: three desks delivered, the fourth's order is paid and unfinished",
                  payment_tid=hurt["payments"][0]["tid"], stamps=sorted(hurt["stamps"].values()))
        net.kill_desk(victim, signal.SIGKILL)   # (it is already dead; this reaps its pid)
        net.start_desk(victim, detach=True)
        net.wait_desk_ready(victim)
        resumed = self.cli("ps-alice", "buy-stamps", S, "2", "--resume")
        expect(resumed["errors"] == [] and resumed["payments"] == [], f"resume: {resumed['errors']} {resumed['payments']}")
        expect(sorted(resumed["stamps"].values()) == [4] * 4, f"stamps after the resume: {resumed['stamps']}")
        expect(self.balance_of("ps-alice", asset) == paid_before - 4 * 2 * price, "the resume paid again")
        final = self.desk_balances(net, s_idx, asset)
        expect(final == [4 * price] * 4, f"desk balances after the resume: {final}")
        self.note("the desk restarted on its own state recovered the purchase and signed; no second charge",
                  desk_balances=final, stamps=sorted(resumed["stamps"].values()))
        pre = self.tool("testnet.preflight", "--registry", net.path("registry.json"), "--directory", directory,
                        "--allow-http")
        expect(pre.returncode == 0, f"preflight after the restart: {pre.stdout[-600:]}")
        proc = net.desk_procs.get(victim)   # (this process started it: stop it here so that it is reaped)
        net.kill_desk(victim, signal.SIGTERM)
        expect(proc is not None and proc.returncode == 0, "a desk did not stop cleanly on SIGTERM")
        self.note("a desk stops cleanly on SIGTERM", desk=d["name"])
        return {"constellations": {"home": H, "stamped": S}, "price_asset": asset, "price": price,
                "payment_tid": payment["tid"], "payment_outputs": payment["outputs"], "paid": payment["amount"],
                "desk_balances_after_first_purchase": desk_balances, "desk_balances_final": final,
                "starter": sorted(starter["stamps"].values()), "killed_desk": d["name"],
                "second_payment_tid": hurt["payments"][0]["tid"], "commands": list(dict.fromkeys(commands))}

    def desk_balances(self, net, s_idx, asset) -> list:
        """What each desk's wallet holds of the price asset (read from its directory: the desk keeps running)."""
        with open(net.passphrase_file()) as f:
            pw = f.read().strip()
        from sigil.network import Network
        return [wallet_store.load(net.witnesses[i]["desk"]["wallet"], Network(), pw, keys=False).balance(asset) for i in s_idx]

    # ------------------------------------------------------------------ runner

    DRILLS = [
        ("payment", "A1", drill_payment),
        ("same_store_restart", "A1", drill_same_store_restart),
        ("lost_quorum", "A1", drill_lost_quorum),
        ("wallet_backup_restore", "A4", drill_wallet_backup_restore),
        ("lost_store_quarantine", "A4", drill_lost_store_quarantine),
        ("bond", "B2", drill_bond),
        ("paid_stamps", "B2", drill_paid_stamps),
    ]

    def run(self, only: set | None = None) -> dict:
        self.findings: list = []
        started = datetime.now(timezone.utc)
        results = []
        self.tn.start_all()
        try:
            for name, gate, fn in self.DRILLS:
                if only is not None and name not in only:
                    continue
                self.log = []
                t0 = time.monotonic()
                result = {"name": name, "gate": gate}
                try:
                    detail = fn(self)
                    result["passed"] = True
                    if detail:
                        result["detail"] = detail
                except Exception as exc:  # a drill that cannot run is a failed drill
                    result["passed"] = False
                    result["error"] = f"{type(exc).__name__}: {exc}"
                result["seconds"] = round(time.monotonic() - t0, 2)
                result["observations"] = self.log
                results.append(result)
        finally:
            self.tn.stop_all(signal.SIGKILL)
        return {
            "schema_version": SCHEMA_VERSION,
            "started_at_utc": started.isoformat(timespec="seconds").replace("+00:00", "Z"),
            "environment": {"python": platform.python_version(), "platform": platform.platform(),
                            "commit": _commit(), "transport": "loopback HTTP, no TLS (local fixture)",
                            "witnesses": len(self.tn.witnesses), "constellations": len(self.cids)},
            "success": bool(results) and all(r["passed"] for r in results),
            "drills": results,
            "findings": self.findings,
            "not_covered": ["independent operators and hosts (A2, A3)", "TLS and admin access control (see "
                            "testnet.preflight --require-tls)", "monitoring, alerting and disk exhaustion (A4)",
                            "rotation and succession drills"],
        }


def _commit() -> str | None:
    try:
        r = subprocess.run(["git", "rev-parse", "HEAD"], cwd=ROOT, capture_output=True, text=True, timeout=5)
        return r.stdout.strip() or None
    except (OSError, subprocess.SubprocessError):
        return None


def main(argv=None) -> int:
    p = argparse.ArgumentParser(prog="python -m testnet.drills", description=__doc__.split("\n\n")[0])
    p.add_argument("--out", required=True, help="where to write the JSON record")
    p.add_argument("--two", action="store_true", help="two constellations: the first payment crosses between them")
    p.add_argument("--only", nargs="+", metavar="DRILL", help="run only these drills (later ones need earlier ones)")
    p.add_argument("--keep", metavar="DIR", help="work in DIR and keep it (default: a temporary directory)")
    args = p.parse_args(argv)
    names = {name for name, _, _ in Drills.DRILLS}
    if args.only and not set(args.only) <= names:
        p.error(f"unknown drill; choose from {', '.join(sorted(names))}")
    if os.path.exists(args.out):
        p.error(f"{args.out} exists; it is a record and is never overwritten")
    work = args.keep or tempfile.mkdtemp(prefix="sigil-drills-")
    os.makedirs(work, exist_ok=True)
    try:
        record = Drills(work, constellations=2 if args.two else 1).run(set(args.only) if args.only else None)
    finally:
        if not args.keep:
            shutil.rmtree(work, ignore_errors=True)
    wallet_store._atomic_write(args.out, json.dumps(record, indent=2) + "\n", 0o644, replace=False)
    for d in record["drills"]:
        print(f"{'PASS' if d['passed'] else 'FAIL'} {d['gate']} {d['name']} ({d['seconds']} s)"
              + ("" if d["passed"] else f": {d['error']}"))
    for f in record["findings"]:
        print(f"FINDING {f['id']}: {f['summary']}")
    print(f"drills: {'all passed' if record['success'] else 'FAILED'}; record in {args.out}")
    return 0 if record["success"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
