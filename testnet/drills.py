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

The result is JSON on ``--out`` (schema_version 1): per drill ``passed``, the gate it evidences,
step-by-step observations and, where a drill found something an operator must know, ``findings``.
The exit status is 0 only if every drill passed. A local run is evidence about this build only; it cannot
substitute for the external, independently operated parts of gates A2 to A4 (docs/RELEASE_GATES.md).
"""

import argparse
import json
import os
import platform
import shutil
import signal
import subprocess
import sys
import tempfile
import time
import urllib.request
from datetime import datetime, timezone

from sigil import wallet_store
from sigil.server import RemoteWitness
from sigil.witness import Rejected

from .launcher import ROOT, Testnet, _env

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

    # ----------------------------------------------------------------- helpers

    def note(self, what: str, **detail) -> None:
        self.log.append({"step": what, **detail})

    def wallet_dir(self, name: str) -> str:
        return os.path.join(self.work, "wallets", name)

    def cli(self, wallet: str, *args: str, offline: bool = False, expect_error: str | bool | None = None,
            passphrase: bool = True, wallet_path: str | None = None, timeout: float = 90):
        """One ``sigil.cli`` process. Returns its JSON result, or the error object when ``expect_error``."""
        cmd = [sys.executable, "-m", "sigil.cli", "--wallet", wallet_path or self.wallet_dir(wallet)]
        if passphrase:
            cmd += ["--passphrase-file", self.passphrase_file]
        if not offline:
            cmd += ["--directory", self.directory_file]
        cmd += list(args)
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

    # ------------------------------------------------------------------ runner

    DRILLS = [
        ("payment", "A1", drill_payment),
        ("same_store_restart", "A1", drill_same_store_restart),
        ("lost_quorum", "A1", drill_lost_quorum),
        ("wallet_backup_restore", "A4", drill_wallet_backup_restore),
        ("lost_store_quarantine", "A4", drill_lost_store_quarantine),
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
