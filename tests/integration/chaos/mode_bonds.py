"""Bond mode of the chaos harness (``--bonds``): bonded witnesses, three auditors, an equivocator, claims under faults.

Setup
    Constellation 0 (``S``) has exactly one Byzantine witness (the chaos suite's ``byzantine`` process, modes
    ``equivocate,always``: it votes for any request, a second transition for a spent sigil included) and every member
    publishes its own bond (``--bonds FILE``, made by ``witnessd bonds-sign``). The bond parcels are homed at an extra,
    unstamped, never-rotated constellation ``Y`` ("ypsilon"): an operator wallet (the CLI, encrypted) issues STAKE
    there and posts one bond per S witness (``bond-address``, ``pay``, ``receive``; k = 2 of 3 auditors, 100 days).
    Three auditors are real ``python -m sigil.auditor run`` processes with the SECURE defaults (no opt-out flag) behind
    fault proxies. Rotation and succession of S are off in this mode (a bond names the witness key, not the charter).
    Victims (CLI wallets at S), claimers (CLI wallets at Y, third parties with no stake) and holders are real
    ``python -m sigil.cli`` processes.

Injected (from the mode's own RNG; the faults of ``run.py`` also hit S and Y, and, through the proxies, the auditors)
    * an adversary wallet double-spends at S: it pays a victim by a normal seal and asks only the Byzantine witness
      for a vote on a conflicting transition; the victim receives, scans and gossips (``gossip --scan``), re-gossips
      every few seconds (the daemons forget proofs on restart), and a random third party runs ``claim-bond --gossip``;
    * claimers SIGKILLed at a random time or the moment an auditor answered ``audit/sign`` (a claim half collected,
      or half sealed), then run again: first ``recover-payment`` for what the wallet had pending, else a new claim;
    * auditors SIGKILLed at random, on proxy hooks before/during/after ``audit/sign``, partitioned, delayed, dropped;
    * a claim blocked by an earlier signed-but-unfinished claim (BOND-4: the auditors wait for its expiry plus 120 s)
      is released by moving the clocks of the auditors and claimers (the ``skewclock`` shim) past that, at most
      three times per run;
    * attacks on the auditors and wallets: proofs signed by a stranger, or by an honest witness over two votes that are
      no equivocation, against honest witnesses; claims that pay a wrong split or a wrong beneficiary;
    * the operator's early ``unbond`` of random bonds (before the unbond time).

Checked
    * ``BOND-honest-witness-convicted``: no auditor signs a claim against an honest witness, and no wallet holds a
      proof against anyone but a Byzantine process;
    * ``BOND-wrong-payout``: every claim an auditor signed pays the policy's split to the policy's beneficiary and
      the claimer; every receipt a claimer got has the same shares;
    * ``BOND-auditor-second-claim``: no auditor signs a second, different claim of a bond before the first one's expiry
      plus 120 s (by that auditor's own clock), restarts included;
    * ``BOND-paid-twice``: at most one claim of a bond ever completes; ``BOND-early-unbond``: the operator's unbond
      before the unbond time never succeeds; ``BOND-honest-bond-spent``;
    * after a claim completed, every holder sees the bond spent and zero cover for that witness
      (``BOND-claim-not-visible``), the other bonds untouched.
    * liveness: after the faults stop, an equivocation an honest wallet observed is claimed (``bond-unclaimed``).
"""

import json
import os
import signal
import subprocess
import sys
import threading
import time
from collections import defaultdict

from bench.common import manual_spend, witnessd
from sigil import cli, locks, model, wallet_store
from sigil.auditor import RemoteAuditor, payout
from sigil.crypto import KeyPair
from sigil.server import RemoteNetwork, RemoteWitness
from sigil.validate import Dossier
from sigil.wallet import Wallet, request_seal
from sigil.witnessd import load_key

from .cluster import ROOT
from .modes import Mode

PASSPHRASE = "chaos bonds passphrase"
STAKE = 1000
K = 2
DAYS = 100
BPS = 1000
MAX_SKEW = 120                       # the auditors' BOND-4 margin
WARP = 600 + MAX_SKEW + 60           # past a claim's expiry (pledge_ttl 600) plus the margin
MAX_WARPS = 3                        # during the faults
MAX_SETTLE_WARPS = 10                # while settling: only the wait for a blocking claim to expire is skipped
EQUIVOCATIONS = 4


def _env() -> dict:
    env = dict(os.environ)
    env["PYTHONPATH"] = ROOT + (os.pathsep + env["PYTHONPATH"] if env.get("PYTHONPATH") else "")
    return env


class BondsLedger:
    """What the auditor proxies saw: every signed claim, judged against the policy and the auditors' own clocks."""

    def __init__(self, mode):
        self.mode = mode
        self.lock = threading.Lock()
        self.signed: dict = {}                # (auditor, bond) -> (tid, expires, last auditor clock)
        self.by_bond: dict = defaultdict(lambda: defaultdict(set))   # bond -> tid -> auditors that signed it
        self.violations: list = []
        self.signs_ok = 0
        self.signs_refused = 0

    def tap(self, source: str, method: str, req, status, rep) -> None:
        if method != "audit/sign" or not source.startswith("auditor-") or not isinstance(req, dict):
            return
        if status != 200:
            with self.lock:
                self.signs_refused += 1
            return
        m = self.mode
        try:
            ref = req["bond"]["ref"]
            bond = (ref["tx"], ref["i"])
            tid = model.transition_id(req["header"])
            expires = req["expires"]
            accused = req["proof"]["a"]["witness"]
            outs = req["body"]["outputs"]
        except (KeyError, TypeError, ValueError):
            return
        name = source.removesuffix("/admin")
        now = time.time() + m.clock_offset(name)
        with self.lock:
            self.signs_ok += 1
            self.by_bond[bond][tid].add(name)
            if accused in m.honest_pks:
                self.violations.append({"kind": "BOND-honest-witness-convicted", "auditor": name, "accused": accused[:12],
                                        "bond": f"{bond[0][:12]}:{bond[1]}"})
            claimer, rest = payout(STAKE, BPS)
            ben = m.beneficiary
            good = (isinstance(outs, list) and len(outs) == 2 and outs[-1].get("home") == ben["home"]
                    and outs[-1].get("lock") == ben["lock"] and outs[-1].get("amount") == rest
                    and outs[0].get("amount") == claimer and outs[0].get("lock") != ben["lock"])
            if not good:
                self.violations.append({"kind": "BOND-wrong-payout", "auditor": name, "bond": f"{bond[0][:12]}:{bond[1]}",
                                        "outputs": [(o.get("amount"), json.dumps(o.get("lock"), sort_keys=True)[:40]) for o in outs]
                                        if isinstance(outs, list) else None})
            prev = self.signed.get((name, bond))
            if prev is not None and prev[0] != tid and now <= prev[1] + MAX_SKEW:
                self.violations.append({"kind": "BOND-auditor-second-claim", "auditor": name,
                                        "bond": f"{bond[0][:12]}:{bond[1]}", "first": prev[0][:12], "second": tid[:12],
                                        "first_expires_in": round(prev[1] - now)})
            if prev is None or prev[0] != tid or expires > prev[1]:
                self.signed[(name, bond)] = (tid, expires if prev is None or prev[0] != tid else max(expires, prev[1]), now)


class Actor:
    """One CLI wallet directory (encrypted), run as its own processes."""

    def __init__(self, mode, name: str, home: str):
        self.mode, self.name, self.home = mode, name, home
        self.dir = os.path.join(mode.dir, "wallets", name)

    def argv(self, *argv) -> list:
        m = self.mode
        return [sys.executable, "-m", "sigil.cli", "--wallet", self.dir, "--passphrase-file", m.pass_file,
                "--directory", m.directory_file, *map(str, argv)]

    def run(self, *argv, timeout: float = 150.0, env=None, kill_after: float | None = None, on_proc=None):
        """(returncode, parsed stdout, parsed stderr); returncode None when killed."""
        p = subprocess.Popen(self.argv(*argv), cwd=ROOT, env=env or _env(), stdout=subprocess.PIPE,
                             stderr=subprocess.PIPE, stdin=subprocess.DEVNULL, text=True)
        if on_proc is not None:
            on_proc(p)
        timer = None
        killed = []
        if kill_after is not None:
            def kill():
                if p.poll() is None:
                    killed.append(1)
                    p.kill()
            timer = threading.Timer(kill_after, kill)
            timer.daemon = True
            timer.start()
        try:
            out, err = p.communicate(timeout=timeout)
        except subprocess.TimeoutExpired:
            p.kill()
            out, err = p.communicate()
            killed.append(1)
        finally:
            if timer is not None:
                timer.cancel()
        if killed and p.returncode in (None, -9):
            return None, None, None

        def parse(s):
            try:
                return json.loads(s)
            except ValueError:
                return None
        return p.returncode, parse(out), parse(err)


class BondsMode(Mode):
    name = "bonds"

    def __init__(self, run):
        super().__init__(run)
        cfg = run.cfg
        cfg.byz, cfg.byz_modes, cfg.byz_other = 1, "equivocate,always", 0
        cfg.committee = cfg.succession = False
        self.stop = threading.Event()
        self.dir = os.path.join(run.tmp, "bonds")
        os.makedirs(os.path.join(self.dir, "wallets"), exist_ok=True)
        self.pass_file = os.path.join(self.dir, "passphrase")
        with open(self.pass_file, "w") as f:
            f.write(PASSPHRASE + "\n")
        os.chmod(self.pass_file, 0o600)
        self.directory_file = os.path.join(self.dir, "directory.json")
        self.ledger = BondsLedger(self)
        run.obs.taps.append(self.ledger.tap)
        self.mutant = getattr(cfg, "bonds_mutant", None)
        self.S = self.Y = None
        self.s_idx: list = []
        self.auditors: list = []              # indices into c.witnesses
        self.auditor_pks: list = []
        self.honest_pks: set = set()
        self.byz_pk = None
        self.bond_files: dict = {}            # witness index -> its `--bonds` file
        self.bond_entry: dict = {}            # witness pk -> bond entry file (for claim-bond)
        self.bond_ref: dict = {}              # witness index -> {tx, i}
        self.pool = KeyPair.generate()
        self.beneficiary = None
        self.op = self.victims = self.claimers = None
        self.threads: list = []
        self.episodes: list = []
        self.next_fault = time.monotonic() + 2.0
        self.proof_seen = False
        self.receipts: dict = {}              # tid -> receipt (dict) of a completed claim
        self.claim_tids: set = set()
        self.warps = 0
        self.claimer_skew = os.path.join(self.dir, "claimer-skew")
        self.unbond_ok: list = []
        self.byz_i = None
        self.last_failure = None
        self.net_s = None

    # ------------------------------------------------------------- plumbing

    def clock_offset(self, auditor_name: str) -> float:
        for i in self.auditors:
            if self.c.witnesses[i]["name"] == auditor_name:
                return self.c.skew.get(i, 0)
        return 0

    def _write(self, path: str, obj) -> str:
        with open(path, "w") as f:
            json.dump(obj, f)
        return path

    def _directory(self) -> dict:
        d = {cid: [self.c.url(i) for i in self.c.indices(cid)] for cid in (self.S, self.Y)}
        if self.c.tls is not None:
            d["ca"] = self.c.tls.ca_file
        return d

    def _kw(self) -> dict:
        return self.run._tls_kw()

    def _skewed_env(self) -> dict:
        env = _env()
        if self.run.skew_so is not None:
            env["LD_PRELOAD"] = self.run.skew_so
            env["SIGIL_SKEW_FILE"] = self.claimer_skew
        return env

    def _set_claimer_skew(self, seconds: int) -> None:
        self._write(self.claimer_skew + ".tmp", seconds)
        os.replace(self.claimer_skew + ".tmp", self.claimer_skew)

    def _auditor_cmd(self, i: int) -> list:
        c = self.c
        a = c.witnesses[i]
        cmd = [sys.executable, "-m", "sigil.auditor", "run", "--key", a["key"], "--directory", self.directory_file,
               "--policy", self.policy_file, "--db", a["db"], "--host", c.host, "--port", str(a["port"])]
        if c.tls is not None:
            cert, key, _label = c.tls.cert_of(a)
            cmd += ["--tls-cert", cert, "--tls-key", key]
        if self.mutant in ("secondclaim", "forget", "anyproof", "nopolicy"):
            from . import auditor_mutant
            cmd = auditor_mutant.command(self.mutant, cmd)
        return cmd

    # ---------------------------------------------------------------- setup

    def configure(self) -> None:
        run, c = self.run, self.c
        self.S = run.cids[0]
        run.no_rotate.add(self.S)
        self.s_idx = c.indices(self.S)
        for i in self.s_idx:
            self.bond_files[i] = os.path.join(self.dir, f"bonds-{i}.json")
            c.witnesses[i]["args"] += ["--bonds", self.bond_files[i]]
        kinds = run._kinds(4)
        if self.mutant == "earlyunbond":      # the bond home's Python witnesses ignore the unbond time (mutant.py)
            kinds = ["mutant:noafter"] * 4
        self.Y = c.create("ypsilon", kinds)

    def setup(self) -> None:
        run, c = self.run, self.c
        self.byz_i = next(i for i in self.s_idx if i in run.byz_idx)
        self.byz_pk = c.witnesses[self.byz_i]["pk"]
        self.honest_pks = {c.witnesses[i]["pk"] for i in self.s_idx if i != self.byz_i}
        run.directory[self.Y] = [c.url(i) for i in c.indices(self.Y)]
        self._write(self.directory_file, self._directory())
        self.beneficiary = {"home": self.Y, "lock": locks.sig(self.pool.pk)}
        # The auditors: three keys, one policy, three real processes (secure defaults).
        self.policy_file = self._write(os.path.join(self.dir, "policy.json"), {
            "beneficiary": self.beneficiary, "claimer_bps": BPS, "require_real_conflict": True})
        for k in range(3):
            name = f"auditor-{k}"
            i = len(c.witnesses)
            key = os.path.join(self.dir, f"{name}.key")
            witnessd("keygen", "--out", key)
            self.auditor_pks.append(load_key(key).pk)
            entry = {"name": name, "cid": self.S, "kind": "auditor", "role": "auditor", "args": [], "initialised": True,
                     "ready_path": "/v0/audit/info", "env": {}, "key": key,
                     "db": os.path.join(self.dir, f"{name}.db"), "store": os.path.join(self.dir, f"{name}.db"),
                     "log": os.path.join(c.dir, "logs", f"{name}.log"), "port": c._port()}
            entry["cmd"] = lambda i=i: self._auditor_cmd(i)
            c.witnesses.append(entry)
            c._fix_ports()
            c._ensure_proxies(i)
            self.auditors.append(i)
        # The directory the auditors read names the proxies of S and Y; the auditors' own URLs are the proxies'.
        for i in self.auditors:
            c.start(i)
        for i in self.auditors:
            c.wait_ready(i)
        self.aud_urls = [c.url(i) for i in self.auditors]
        self.op = Actor(self, "op", self.Y)
        self.victims = [Actor(self, f"vic-{k}", self.S) for k in range(2)]
        self.claimers = [Actor(self, f"cl-{k}", self.Y) for k in range(3)]
        errs: list = []

        def init(a):
            try:
                other = self.Y if a.home == self.S else self.S
                self._ok(a.run("init", "--home", a.home, "--name", a.name), a.name + " init")
                self._ok(a.run("trust", other), a.name + " trust")
            except Exception as e:  # noqa: BLE001
                errs.append(e)
        ts = [threading.Thread(target=init, args=(a,)) for a in [self.op, *self.victims, *self.claimers]]
        for t in ts:
            t.start()
        for t in ts:
            t.join()
        if errs:
            raise errs[0]
        self._post_bonds()
        # Every holder sees every bond.
        rep = self.holder_view(self.op)
        if rep is None or rep.get("unbonded") or any(not b["ok"] for w in rep["witnesses"] for b in w["bonds"]):
            raise RuntimeError(f"bonds do not verify after setup: {rep}")
        export = os.path.join(self.dir, "bond-entries")
        self._ok(self.op.run("bonds", self.S, "--export-dir", export), "export")
        for fn in os.listdir(export):
            for pk in [*self.honest_pks, self.byz_pk]:
                if fn.startswith(pk[:12]):
                    self.bond_entry[pk] = os.path.join(export, fn)
        assert len(self.bond_entry) == len(self.s_idx), self.bond_entry
        self._set_claimer_skew(0)
        for target, name in () if self.cfg.manual else (
                (self._equivocator, "equivocator"), (self._regossip, "regossip"),
                (self._prober, "prober"), (self._claim_driver, "claims")):
            t = threading.Thread(target=self._guard, args=(target, name), daemon=True, name=f"bonds-{name}")
            t.start()
            self.threads.append(t)

    def _ok(self, res, what: str):
        rc, out, err = res
        if rc != 0:
            raise RuntimeError(f"bonds setup: {what} failed: rc={rc} out={out} err={err}")
        return out

    def _guard(self, fn, name: str) -> None:
        try:
            fn()
        except Exception as e:  # noqa: BLE001
            self.run.anomaly("bonds-" + name, e)

    def _post_bonds(self) -> None:
        op, c = self.op, self.c
        asset = self._ok(op.run("issue", "STAKE", STAKE * (len(self.s_idx) + 1), "--home", self.Y), "issue")["asset"]
        self.asset = asset
        for i in self.s_idx:
            pk = c.witnesses[i]["pk"]
            args = ["--witness", pk, "-k", K, "--unbond-days", DAYS]
            for a in self.auditor_pks:
                args += ["--auditor", a]
            addr = self._write(os.path.join(self.dir, f"bondaddr-{i}.json"), self._ok(op.run("bond-address", *args), "bond-address"))
            pay = os.path.join(self.dir, f"bondpay-{i}.json")
            self._ok(op.run("pay", addr, asset, STAKE, "--out", pay), "pay")
            self._ok(op.run("receive", pay, "--deep"), "receive")
            with open(pay) as f:
                self.bond_ref[i] = json.load(f)["refs"][0]
        dossier = self._write(os.path.join(self.dir, "op-dossier.json"), self._ok(op.run("export-dossier"), "export-dossier"))
        for i in self.s_idx:
            r = self.bond_ref[i]
            json.loads(witnessd("bonds-sign", "--key", c.witnesses[i]["key"], "--constellation", self.S, "--bond",
                                f"{r['tx']}:{r['i']}", "--dossier", dossier, "--out", self.bond_files[i]))

    def holder_view(self, actor, **kw):
        extra = sum((["--" + k.replace("_", "-"), str(v)] for k, v in kw.items()), [])
        rc, out, _err = actor.run("bonds", self.S, *extra, timeout=120)
        return out if rc == 0 else None

    # ------------------------------------------------------- the equivocator

    def _equivocator(self) -> None:
        r, run, c = self.rng, self.run, self.c
        n = 0
        while not self.stop.is_set() and n < EQUIVOCATIONS:
            if self.stop.wait(r.uniform(1.0, 4.0)):
                return
            n += 1
            try:
                self._equivocate_once(n)
            except Exception as e:  # noqa: BLE001 - faults make every step fallible; the cause is counted
                self.count("equivocation-failed:" + type(e).__name__)
        del run, c

    def _equivocate_once(self, n: int) -> None:
        run, c = self.run, self.c
        victim = self.rng.choice(self.victims)
        rc, addr, _ = victim.run("address", "--home", self.S, timeout=60)
        if rc != 0:
            self.count("equivocation-no-address")
            return
        net = RemoteNetwork({self.S: [c.url(i) for i in self.s_idx]}, timeout=max(4.0, run.cfg.client_timeout * 3), **self._kw())
        eve = Wallet(f"eve{n}", net, self.S)
        usd = eve.issue("USD", 100)
        refs, _ = eve.select(usd, 100)
        other = KeyPair.generate()
        exp = int(time.time()) + 600
        h1, b1, u1, r1 = manual_spend(eve, refs, [model.parcel(self.S, usd, 100, addr["lock"], addr["salt"])], expires=exp)
        h2, b2, u2, r2 = manual_spend(eve, refs, [model.parcel(self.S, usd, 100, locks.sig(other.pk), "02" * 16)], expires=exp)
        seal = request_seal(net, r1[0])
        eve.dossier.add_seal(seal)
        eve.dossier.add_transition(h1, b1, u1)
        tid1 = model.transition_id(h1)
        voted = False
        for _ in range(4):
            try:
                RemoteWitness(c.url(self.byz_i), timeout=6.0, cafile=net.cafile).spend(r2[0])
                voted = True
                break
            except Exception:  # noqa: BLE001
                time.sleep(0.5)
        pay = os.path.join(self.dir, f"pay-{n}.json")
        self._write(pay, {"dossier": json.loads(eve.dossier.ancestry([tid1]).to_json()), "refs": [model.ref(tid1, 0)]})
        self.count("equivocations-attempted")
        if voted:
            self.count("equivocations-double-voted")
        for _ in range(3):
            rc, out, _e = victim.run("receive", pay, timeout=90)
            if rc == 0:
                break
        self._victim_gossip(victim, scan=10)

    def drive_equivocation(self, tries: int = 8) -> bool:
        """(Tests.) Equivocate until an honest victim holds the proof."""
        for n in range(1, tries + 1):
            if self.proof_seen:
                break
            try:
                self._equivocate_once(100 + n)
            except Exception as e:  # noqa: BLE001
                self.count("equivocation-failed:" + type(e).__name__)
        return self.proof_seen

    def drive_claim(self, tries: int = 10) -> bool:
        """(Tests.) Claim as the settle phase does: recover what is pending, warp past a blocking claim."""
        for k in range(tries):
            if self.receipts:
                break
            what = self._claim_once(self.claimers[k % len(self.claimers)], kill=None, timeout=200)
            if what == "blocked":
                self._warp(MAX_SETTLE_WARPS)
        return bool(self.receipts)

    def _victim_gossip(self, victim, scan: int = 0) -> None:
        argv = ["gossip"] + (["--scan", scan] if scan else [])
        rc, out, _e = victim.run(*argv, timeout=90)
        if rc == 0 and out and self.byz_pk in out.get("accused", []):
            if not self.proof_seen:
                self.count("proof-observed")
            self.proof_seen = True

    def _regossip(self) -> None:
        r = self.rng
        while not self.stop.wait(r.uniform(4, 9)):
            if self.stats.get("equivocations-attempted"):
                self._victim_gossip(r.choice(self.victims))

    # --------------------------------------------------------------- probes

    def _prober(self) -> None:
        r = self.rng
        k = 0
        while not self.stop.wait(r.uniform(3, 7)):
            k += 1
            try:
                if k % 3 == 0:
                    self._probe_unbond()
                elif k % 3 == 1:
                    self._probe_forged()
                else:
                    self._probe_wrong_payout()
            except Exception as e:  # noqa: BLE001
                self.count("probe-failed:" + type(e).__name__)

    def _probe_unbond(self) -> None:
        i = self.rng.choice(self.s_idx)
        r = self.bond_ref[i]
        rc, out, err = self.op.run("unbond", "--bond", f"{r['tx']}:{r['i']}", timeout=90)
        self.count("unbond-attempted")
        if rc == 0:
            self.unbond_ok.append({"kind": "BOND-early-unbond", "witness": self.c.witnesses[i]["name"], "result": out})

    def _hunter(self) -> Wallet:
        net = RemoteNetwork({self.S: [self.c.url(i) for i in self.s_idx], self.Y: [self.c.url(i) for i in self.c.indices(self.Y)]},
                            timeout=max(4.0, self.run.cfg.client_timeout * 3), **self._kw())
        return Wallet(f"hunter-{time.monotonic_ns()}", net, self.Y, trusted={self.S, self.Y})

    def _request(self, hunter: Wallet, entry_file: str, proof: dict, outputs=None) -> dict:
        with open(entry_file) as f:
            bond = json.load(f)
        ref = bond["ref"]
        dossier = Dossier.from_json(json.dumps(bond["dossier"]))
        parcel = hunter.watch(dossier, ref)
        if outputs is None:
            claimer = parcel["amount"] // 10
            a = hunter.address(self.Y)
            outputs = [model.parcel(self.Y, parcel["asset"], claimer, a["lock"], a["salt"]),
                       model.parcel(self.Y, parcel["asset"], parcel["amount"] - claimer, locks.sig(self.pool.pk), "bb" * 16)]
        header, body, _ = hunter.prepare([ref], outputs, memo="bond claim")
        return {"bond": {"ref": ref, "dossier": bond["dossier"]}, "proof": proof, "header": header, "body": body,
                "expires": int(time.time()) + 600 + int(self.clock_offset(self.c.witnesses[self.auditors[0]]["name"]))}

    def _votes(self, key, witness_pk: str, *, sigils=("aa" * 32, "aa" * 32), gens=(0, 0)) -> dict:
        votes = []
        for tid, gen, s in zip(("11" * 32, "22" * 32), gens, sigils):
            v = {"constellation": self.S, "version": 0, "witness": witness_pk, "sigil": s, "gen": gen, "tid": tid,
                 "time": int(time.time())}
            v["sig"] = key.sign("vote", model.vote_payload(v))
            votes.append(v)
        return {"a": votes[0], "b": votes[1]}

    def _probe_forged(self) -> None:
        """Proofs against an honest witness (a stranger's signatures; the honest key over votes that are no
        equivocation): no auditor signs a claim on one, and no wallet keeps one."""
        i = self.rng.choice([j for j in self.s_idx if j != self.byz_i])
        pk = self.c.witnesses[i]["pk"]
        key = load_key(self.c.witnesses[i]["key"])
        stranger = KeyPair.generate()
        forged = [self._votes(stranger, pk), self._votes(key, pk, sigils=("aa" * 32, "bb" * 32)),
                  self._votes(key, pk, gens=(0, 1))]
        hunter = self._hunter()
        for proof in forged:
            for url in self.aud_urls:
                self.count("forged-claims-sent")
                try:
                    RemoteAuditor(url, cafile=self._kw().get("cafile")).sign(self._request(hunter, self.bond_entry[pk], proof))
                except Exception:  # noqa: BLE001 - refused (or the network failed): both fine; a signature is seen by the ledger
                    pass
            if hunter.add_proof(proof):
                self.run.violations.append({"kind": "BOND-honest-witness-convicted", "where": "wallet.add_proof",
                                            "accused": pk[:12]})

    def _real_proof(self):
        """The proof a victim holds against the Byzantine witness (``gossip --out``), or None."""
        if not self.proof_seen:
            return None
        out = os.path.join(self.dir, f"proofs-{time.monotonic_ns()}.json")
        rc, _o, _e = self.victims[0].run("gossip", "--out", out, timeout=90)
        if rc != 0 or not os.path.exists(out):
            return None
        with open(out) as f:
            found = [p for p in json.load(f)["proofs"] if p["a"]["witness"] == self.byz_pk]
        return found[0] if found else None

    def _probe_wrong_payout(self) -> None:
        proof = self._real_proof()
        if proof is None:
            return
        hunter = self._hunter()
        a = hunter.address(self.Y)
        wrong = [
            [model.parcel(self.Y, self.asset, STAKE, a["lock"], a["salt"])],
            [model.parcel(self.Y, self.asset, STAKE // 2, a["lock"], a["salt"]),
             model.parcel(self.Y, self.asset, STAKE - STAKE // 2, locks.sig(self.pool.pk), "aa" * 16)],
            [model.parcel(self.Y, self.asset, STAKE // 10, a["lock"], a["salt"]),
             model.parcel(self.Y, self.asset, STAKE - STAKE // 10, a["lock"], "bb" * 16)],
        ]
        for outs in wrong:
            req = self._request(hunter, self.bond_entry[self.byz_pk], proof, outputs=outs)
            for url in self.aud_urls:
                self.count("wrong-payout-claims-sent")
                try:
                    RemoteAuditor(url, cafile=self._kw().get("cafile")).sign(req)
                except Exception as e:  # noqa: BLE001 - refused is the point; why is kept for the summary
                    self.count("wrong-payout-refused:" + str(e)[:48])

    # --------------------------------------------------------------- claims

    def _auditor_args(self) -> list:
        return sum((["--auditor", u] for u in self.aud_urls), [])

    def _claim_once(self, cl: Actor, *, kill: str | None, timeout: float = 150.0) -> str:
        """One step of one claimer: finish what its wallet has pending, else claim. Returns what happened."""
        env = self._skewed_env()
        rc, out, _e = cl.run("pending", timeout=60)
        pending = (out or {}).get("pending") or [] if rc == 0 else []
        if pending:
            tid = pending[0] if isinstance(pending[0], str) else pending[0].get("tid")
            res = cl.run("recover-payment", tid, "--out", os.path.join(self.dir, f"rec-{cl.name}-{time.monotonic_ns()}.json"),
                         timeout=timeout, env=env, kill_after=self._kill_after(kill))
            if res[0] == 0:
                self.claim_tids.add(tid)
                self.count("claim-recovered")
                self._note_receipt(cl, tid, None)
                return "recovered"
            return "killed" if res[0] is None else "recover-failed"
        out_file = os.path.join(self.dir, f"claim-{cl.name}-{time.monotonic_ns()}.json")
        hook_proc: list = []
        undo = self._arm_kill_after_sign(hook_proc) if kill == "after-sign" else None
        res = cl.run("claim-bond", "--bond", self.bond_entry[self.byz_pk], "--gossip", "--out", out_file,
                     *self._auditor_args(), timeout=timeout, env=env, kill_after=self._kill_after(kill),
                     on_proc=hook_proc.append)
        if undo:
            undo()
        rc, out, err = res
        if rc is None:
            self.count("claim-killed")
            return "killed"
        if rc == 0 and out:
            self._note_receipt(cl, out["tid"], out)
            return "claimed"
        msg = (err or {}).get("message", "") if isinstance(err, dict) else ""
        self.last_failure = msg[:300] or repr((rc, out, err))[:300]
        if "already signed a different claim" in msg:
            self.count("claim-blocked")
            return "blocked"
        if "bond already spent" in msg:
            return "spent"
        return "failed:" + msg[:60]

    def _kill_after(self, kill):
        return self.rng.uniform(0.4, 7.0) if kill == "random" else None

    def _arm_kill_after_sign(self, holder: list):
        """Kill the claimer the moment an auditor answers ``audit/sign`` (the next answer, once)."""
        fired = []
        proxies = [self.c.proxies[i] for i in self.auditors]

        def hook(proxy, m, body):
            if m != "audit/sign" or fired or not holder:
                return None
            fired.append(1)
            self.run.faults["claimer-kill-after-sign"] += 1
            return ("after", self.rng.choice([0.0, 0.01, 0.1]), lambda: holder[0].poll() is None and holder[0].kill())

        olds = [p.kill_hook for p in proxies]
        for p in proxies:
            p.kill_hook = hook

        def undo():
            for p, old in zip(proxies, olds):
                if p.kill_hook is hook:
                    p.kill_hook = old
        return undo

    def _note_receipt(self, cl: Actor, tid: str, receipt) -> None:
        with self.ledger.lock:
            if tid not in self.receipts:
                self.receipts[tid] = receipt or {"tid": tid}
        self.count("claims-completed")

    def _warp(self, limit: int = MAX_WARPS) -> bool:
        """Release a claim blocked by an unfinished one (BOND-4): the auditors' and claimers' clocks move on."""
        if self.warps >= limit or self.run.skew_so is None:
            return False
        self.warps += 1
        self._apply_warp()
        self.run.faults["bond-clock-warp"] += 1
        return True

    def _apply_warp(self) -> None:
        """Auditors and claimers share one clock offset (``heal`` resets every process's skew: apply it again)."""
        for i in self.auditors:
            self.c.set_skew(i, self.warps * WARP)
        self._set_claimer_skew(self.warps * WARP)

    def heal_end(self) -> None:
        if self.warps:
            self._apply_warp()

    def _claim_driver(self) -> None:
        r = self.rng
        while not self.stop.wait(r.uniform(1.0, 3.0)):
            if not self.proof_seen:
                continue
            cl = r.choice(self.claimers)
            kill = r.choice([None, "random", "after-sign", "after-sign"]) if len(self.receipts) == 0 else None
            what = self._claim_once(cl, kill=kill)
            self.count("claim-step:" + what.split(":")[0])
            if what == "blocked":
                self._warp()
            if len(self.receipts) and self.stats.get("claim-step:claimed", 0) + self.stats.get("claim-step:spent", 0) >= 2:
                return

    # ---------------------------------------------------------------- faults

    def _alive_auditors(self) -> list:
        return [i for i in self.auditors if self.c.alive(i) and i not in self.c.down]

    def kill_auditor(self, i: int, downtime: float) -> None:
        c = self.c
        if not c.alive(i):
            return
        c.kill(i)
        self.run.faults["auditor-sigkill"] += 1
        t = threading.Timer(downtime, self.restart_auditor, args=(i,))
        t.daemon = True
        self.run.restart_timers.append(t)
        t.start()

    def restart_auditor(self, i: int) -> None:
        c = self.c
        for _ in range(40):
            if self.stop.is_set() or c.alive(i):
                return
            if c.restart(i):
                self.count("auditor-restarted")
                return
            time.sleep(0.5)
        self.run.faults["auditor-restart-failed"] += 1

    def _arm_auditor(self, i: int) -> None:
        r, run = self.rng, self.run
        phase = r.choice(["before", "during", "after", "after"])
        delay = r.choice([0.0, 0.003, 0.02, 0.1])
        downtime = r.uniform(0.2, 2.5)
        fired = []

        def hook(proxy, m, body):
            if m != "audit/sign" or fired:
                return None
            fired.append(1)
            run.faults[f"auditor-kill-{phase}-sign"] += 1
            return (phase, delay, lambda: self.kill_auditor(i, downtime))

        self.c.proxies[i].kill_hook = hook

    def chaos_tick(self, now: float) -> None:
        c, r, run = self.c, self.rng, self.run
        for e in [e for e in self.episodes if e[0] <= now]:
            self.episodes.remove(e)
            e[1]()
        for i in self.auditors:
            p = c.procs.get(i)
            if p is not None and p.poll() is not None and i not in c.down:
                c.down.add(i)
                run.faults["auditor-self-exit"] += 1
                threading.Thread(target=self.restart_auditor, args=(i,), daemon=True).start()
        if now < self.next_fault:
            return
        self.next_fault = now + r.uniform(0.4, 2.0)
        alive = self._alive_auditors()
        if not alive:
            return
        i = r.choice(alive)
        roll = r.random()
        f = c.proxies[i].faults
        if roll < 0.2:
            self.kill_auditor(i, r.uniform(0.1, 3.0))
        elif roll < 0.5:
            self._arm_auditor(i)
        elif roll < 0.75:
            f.p_drop = r.choice([0, 0.1, 0.3])
            f.p_lose_reply = r.choice([0, 0.1, 0.3])
            f.p_delay = r.choice([0, 0.3, 0.6])
            f.delay = (0.01, r.choice([0.2, 1.0, run.cfg.client_timeout * 2]))
            f.p_dup = r.choice([0, 0.2, 0.5])
            run.faults["auditor-net-fault-episode"] += 1
            self.episodes.append((now + r.uniform(1, 5), f.clear))
        else:
            f.partition = r.choice(["refuse", "blackhole"])
            run.faults["auditor-partition"] += 1
            self.episodes.append((now + r.uniform(0.5, 4), lambda f=f: setattr(f, "partition", None)))

    # ------------------------------------------------------------- healing

    def heal_begin(self) -> None:
        self.stop.set()
        for t in self.threads:
            t.join(200)
        for i in self.auditors:
            p = self.c.proxies[i]
            p.kill_hook = None
            p.faults.clear()
            p.faults.partition = None

    def _claim_until(self, end: float, warp_limit: int) -> int:
        tries, spent = 0, set()
        while time.monotonic() < end and not self.receipts:
            tries += 1
            for i in self.auditors:
                if not self.c.alive(i):
                    self.c.restart(i)
            cl = self.claimers[tries % len(self.claimers)]
            what = self._claim_once(cl, kill=None, timeout=200)
            self.count("settle-claim-step:" + what.split(":")[0])
            if what == "blocked":
                if not self._warp(warp_limit):
                    time.sleep(2.0)
            elif what == "spent":
                # Spent to this claimer's eyes. The claim that spent it may be another claimer's, sealed and not
                # finalised (killed in between): only that wallet can finish it, so every claimer gets its turn.
                spent.add(tries % len(self.claimers))
                if len(spent) == len(self.claimers):
                    break
                time.sleep(1.0)
            elif what not in ("claimed", "recovered"):
                time.sleep(1.0)
        return tries

    def settle(self, deadline: float) -> None:
        """Liveness: an equivocation an honest wallet observed is claimed once the faults stopped."""
        for v in self.victims:     # one more look: every proof the honest wallets can gather now
            self._victim_gossip(v, scan=10)
        if not self.proof_seen:
            return
        end = max(deadline, time.monotonic()) + 240
        tries = self._claim_until(end, MAX_SETTLE_WARPS)
        if not self.receipts:
            # The second window (gaveup.py): a claim made in it was the harness giving up, one still missing is
            # ``bond-unclaimed`` as before.
            began = time.monotonic()
            more = self._claim_until(began + self.run.extra_time(), MAX_SETTLE_WARPS + 5)
            if self.receipts:
                self.run.gave_up("bond-unclaimed", began, tries=tries, extra_tries=more, warps=self.warps)
        # Once a claim is done, confirm the others are refused (never paid twice).
        if self.receipts:
            self._claim_once(self.claimers[0], kill=None)

    # ---------------------------------------------------------------- checks

    def check(self) -> list:
        run, c = self.run, self.c
        out = list(self.ledger.violations) + self.unbond_ok + self.tap_failures()
        net = cli._network(self.directory_file)
        # -- proofs held by any honest wallet accuse Byzantine processes only
        byz_all = {c.witnesses[i]["pk"] for i in run.byz_idx}
        for a in [*self.victims, *self.claimers, self.op]:
            try:
                w = wallet_store.load(a.dir, net, PASSPHRASE)
            except Exception as e:  # noqa: BLE001
                out.append({"kind": "BOND-wallet-unreadable", "wallet": a.name, "error": repr(e)[:200]})
                continue
            for pk in w.proofs:
                if pk not in byz_all:
                    out.append({"kind": "BOND-honest-witness-convicted", "where": f"wallet {a.name}", "accused": pk[:12]})
        for name, w in run.wallets.items():
            for pk in w.proofs:
                if pk not in byz_all:
                    out.append({"kind": "BOND-honest-witness-convicted", "where": f"wallet {name}", "accused": pk[:12]})
        # -- at most one claim of the bond completed, with the designed shares
        if len(self.receipts) > 1:
            out.append({"kind": "BOND-paid-twice", "tids": sorted(t[:16] for t in self.receipts)})
        for tid, rc in self.receipts.items():
            if not rc or "claimer" not in rc:
                continue
            claimer, rest = payout(STAKE, BPS)
            if (rc["claimer"] or {}).get("amount") != claimer or rc["beneficiary"]["amount"] != rest \
                    or any(a not in self.auditor_pks for a in rc["auditors"]) or len(rc["auditors"]) < K \
                    or rc["accused"] != self.byz_pk:
                out.append({"kind": "BOND-wrong-payout", "where": "receipt", "tid": tid[:16]})
        # -- what every holder sees
        claimed = bool(self.receipts)
        for a in [self.op, *self.victims, *self.claimers]:
            rep = self.holder_view(a, min_unbond_days=80)
            if rep is None:
                run.liveness.append({"kind": "bonds-view-unavailable", "holder": a.name})
                continue
            for w in rep["witnesses"]:
                b = w["bonds"][0] if w["bonds"] else None
                if w["witness"] == self.byz_pk:
                    if claimed and not (b and b["unspent"] is False and w["witness"] in rep["unbonded"]
                                        and rep["cover"].get(w["witness"], 0) == 0):
                        out.append({"kind": "BOND-claim-not-visible", "holder": a.name, "bond": b})
                elif not (b and b["ok"] and b["unspent"] is True):
                    out.append({"kind": "BOND-honest-bond-spent", "holder": a.name, "witness": w["witness"][:12], "bond": b})
        if self.proof_seen and not claimed:
            run.liveness.append({"kind": "bond-unclaimed", "warps": self.warps, **self._unclaimed_detail(),
                                 "steps": {k: v for k, v in self.stats.items() if k.startswith(("claim", "settle-claim"))}})
        return out

    def _unclaimed_detail(self) -> dict:
        """Why no claim completed, from the run alone: the last refusal a claimer got, whether the auditors ran, the
        end of each auditor's log, and the machine's load (a claim step that only timed out under load is not a
        finding: re-run it alone)."""
        logs = {}
        for i in self.auditors:
            try:
                with open(self.c.witnesses[i]["log"], "rb") as f:
                    logs[self.c.witnesses[i]["name"]] = f.read()[-1500:].decode("utf-8", "replace")
            except OSError as e:
                logs[self.c.witnesses[i]["name"]] = repr(e)
        return {"last_failure": self.last_failure, "auditors_alive": [self.c.alive(i) for i in self.auditors],
                "max_settle_warps": MAX_SETTLE_WARPS, "loadavg": [round(x, 1) for x in os.getloadavg()],
                "auditor_log_tails": logs}

    def finish(self) -> None:
        self.stop.set()
        for i in self.auditors:
            if self.c.alive(i):
                self.c.kill(i, signal.SIGTERM)

    def summary(self) -> dict:
        lg = self.ledger
        return {**self.stats, "auditor_signs_ok": lg.signs_ok, "auditor_signs_refused": lg.signs_refused,
                "claims_completed": len(self.receipts), "warps": self.warps, "last_claim_failure": self.last_failure,
                "signed_claims_by_bond": {f"{b[0][:8]}:{b[1]}": {t[:8]: len(a) for t, a in ts.items()}
                                          for b, ts in lg.by_bond.items()}}
