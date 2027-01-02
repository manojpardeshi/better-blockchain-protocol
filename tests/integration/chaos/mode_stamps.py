"""Paid-stamp mode of the chaos harness (``--stamps``): a stamped constellation, stamp desks, purchases under faults.

Setup
    The last constellation of the run is *stamped*: its Rust and Python members run ``--stamps`` with a scoped
    ``--stamp-token`` and advertise a desk (``--desk-config``); each of them has its own stamp desk, a real
    ``python -m sigil.deskd`` process behind fault proxies, paid in an asset (DESKCOIN, price 1) at an extra,
    unstamped *desk home* constellation (4 members, Rust and Python). The workload's wallets fund themselves with
    DESKCOIN from a treasury and buy stamps through the real client (``sigil.stampdesk_client.buy_stamps``: starter
    allowance and paid) whenever their pool is low, before they spend at the stamped constellation. Two further
    buyers are real ``python -m sigil.cli buy-stamps`` processes with their own encrypted wallet directories.
    The stamped constellation is never rotated (its members' stamp keys cannot be handed over).

Injected (all from the mode's own RNG; the faults of ``run.py`` also hit the witnesses, the desk home, and, through
the proxies, the desks)
    SIGKILL of a desk at a random moment or on a proxy hook before, during or after a ``quote`` / ``purchase`` /
    ``starter`` call (so: after the quote, after the payment arrived, after the blind signatures were issued but before
    the buyer received them); a desk restarted with ``SIGIL_DESK_CRASH_AT`` naming one of its own crash points; kills of
    a stamped witness on a hook at ``sell_stamp``; drops, lost replies, delays, duplicates and partitions of the desk
    proxies; and the CLI buyers SIGKILLed at a random time or the moment their wallet file records an order as quoted
    or as paid, then simply run again.

Checked after the faults stopped and every order was resumed (``check``)
    * ``STAMPS-buyer-charged-wrongly``: the DESKCOIN a buyer lost equals the prices of the orders it recorded as paid;
    * ``STAMPS-desk-income-mismatch``: per buyer and desk, what the desk recorded as paid equals what the buyer recorded;
      ``STAMPS-desk-lost-payment``: every paid purchase's parcel is in the desk's wallet; ``STAMPS-unknown-purchase``;
    * ``STAMPS-paid-order-lost``: every order the buyer paid completed (never "paid, lost"); its detail holds the
      buyer's record of the order and its payment, each desk's row for the purchase, and the end of the client's log;
      ``STAMPS-delivered-stamps-mismatch``: a CLI buyer holds as many stamps as its finished orders delivered;
    * ``STAMPS-desk-over-issued``: the blind signatures a witness made for its desk (distinct blinded values) never
      exceed the stamps paid for plus the starter allowance the desk granted;
    * ``STAMPS-starter-exceeded``: starter stamps granted per desk never exceed the allowance of one client (all buyers
      are one client to a desk: the proxy is the peer), across any number of desk restarts;
    * ``STAMPS-stamp-redeemed-twice``: no stamp serial gets two answers from one witness that were not "missing or
      spent stamp"; ``STAMPS-duplicate-stamp-in-wallet``.
"""

import json
import os
import signal
import sqlite3
import subprocess
import sys
import threading
import time
from collections import defaultdict

from sigil import cli, wallet_store
from sigil.charter import quorum
from sigil.server import RemoteNetwork
from sigil.stampdesk_client import buy_stamps
from sigil.wallet import Wallet

from .cluster import ROOT, TOKEN  # noqa: F401
from .modes import Mode

PASSPHRASE = "chaos stamps passphrase"
PRICE = 1
LOW, TARGET = 5, 16                 # a wallet tops its pool up when a witness's stamps fall below LOW, to about TARGET
STARTER = 3
SETTLE_ROUNDS = 5                   # attempts the final resume makes at least, whatever the time
RECOVERY_POOL = 64                  # stamps per witness a wallet is given once the faults stop
FUND = 4000                         # DESKCOIN each workload wallet starts with
CLI_COINS = (700, 700, 700)         # one coin each per CLI buyer, so purchases do not wait for each other's change
REFUND_CRASH_POINTS = ("refund_after_bind", "refund_after_pledge", "refund_after_seal", "refund_after_finalise")   # sigil/desk.py
CRASH_POINTS = ("after_quote_address", "after_quote_insert", "after_bind", "after_receive_save", "after_paid",
                "after_sign", "after_deliver_commit", "starter_after_commit")


def _env() -> dict:
    env = dict(os.environ)
    env["PYTHONPATH"] = ROOT + (os.pathsep + env["PYTHONPATH"] if env.get("PYTHONPATH") else "")
    return env


class StampsLedger:
    """What the proxies saw of stamps: redemptions, blind signatures made, starter grants."""

    def __init__(self):
        self.lock = threading.Lock()
        self.redeemed: dict = defaultdict(int)       # (witness, serial) -> answers that were not "missing or spent stamp"
        self.signed: dict = defaultdict(set)         # witness -> blinded values it signed (distinct, on 200)
        self.starter_ok: dict = defaultdict(int)     # desk proxy name -> starter stamps granted
        self.starter_refused: dict = defaultdict(int)
        self.quotes: dict = defaultdict(int)
        self.purchases_ok: dict = defaultdict(int)
        self.blinded_of: dict = {}                   # purchase_id -> blinded values (hex ints) the purchase or refund request carried
        self.answered: set = set()                   # purchase ids the desk answered 200 (blind signatures left the desk)
        self.refund_ok: dict = defaultdict(int)      # desk proxy name -> refund requests answered 200
        self.refund_refused: dict = defaultdict(int)

    def tap(self, source: str, method: str, req, status, rep) -> None:
        name = source.removesuffix("/admin")
        if method == "spend" and isinstance(req, dict):
            r = req.get("request")
            stamp = r.get("stamp") if isinstance(r, dict) else None
            if isinstance(stamp, dict) and isinstance(stamp.get("serial"), str) and status is not None:
                msg = rep.get("message") if isinstance(rep, dict) else None
                if not (status == 403 and isinstance(msg, str) and "stamp" in msg):
                    with self.lock:
                        self.redeemed[(name, stamp["serial"])] += 1
        elif method == "sell_stamp" and isinstance(req, dict) and status == 200:
            with self.lock:
                self.signed[name].add(req.get("blinded"))
        elif method == "desk/starter" and isinstance(req, dict):
            n = len(req.get("blinded") or [])
            with self.lock:
                if status == 200:
                    self.starter_ok[name] += n
                else:
                    self.starter_refused[name] += 1
        elif method == "desk/quote":
            with self.lock:
                self.quotes[name] += 1
        elif method == "desk/purchase" and status == 200:
            with self.lock:
                self.purchases_ok[name] += 1
                if isinstance(req, dict) and isinstance(req.get("purchase_id"), str):
                    self.answered.add(req["purchase_id"])
        if method in ("desk/purchase", "desk/refund") and isinstance(req, dict) and isinstance(req.get("purchase_id"), str):
            blinded = req.get("blinded")
            if isinstance(blinded, list):
                with self.lock:
                    self.blinded_of.setdefault(req["purchase_id"], set()).update(
                        b for b in blinded if isinstance(b, str))
        if method == "desk/refund" and status is not None:
            with self.lock:
                (self.refund_ok if status == 200 else self.refund_refused)[name] += 1


class Buyer:
    """A wallet directory the mode runs ``sigil.cli buy-stamps`` against, as its own process."""

    def __init__(self, mode, name: str):
        self.mode, self.name = mode, name
        self.dir = os.path.join(mode.dir, "buyers", name)
        self.proc = None
        self.runs = 0
        self.kills = 0
        self.funded = 0
        self.thread = None
        self.rng = mode.rng
        self.refunder = False           # ``--refunds``: this buyer also asks for refunds (``refund_loop``)
        self.guard = threading.Lock()   # a run of the driver thread is started, or refused once healing began, under it

    def argv(self, *argv) -> list:
        m = self.mode
        return [sys.executable, "-m", "sigil.cli", "--wallet", self.dir, "--passphrase-file", m.pass_file,
                "--directory", m.dir_all, *map(str, argv)]

    def state(self) -> dict:
        try:
            with open(os.path.join(self.dir, "state.json")) as f:
                return json.load(f)
        except (OSError, ValueError):
            return {}

    def orders(self) -> dict:
        return self.state().get("stamp_orders") or {}

    def run_once(self, count: int, *, starter: bool = False, resume: bool = False, kill: str | None = None,
                 timeout: float = 120.0, driver: bool = False, refund: bool | str = False) -> int | None:
        """One ``buy-stamps``; ``kill`` is ``"random"``, ``"quoted"`` or ``"paid"`` (SIGKILL at that moment), or
        ``"refund-address"`` (at the moment an order records the refund address it has not yet sent). ``refund``:
        ``refund-stamps`` instead (of every paid, undelivered order, or of the purchase id given).
        ``driver``: a run of the buyer's own thread, which is never started once healing began (``heal_begin``)."""
        m = self.mode
        if refund:
            argv = ["refund-stamps", m.S] + (["--purchase-id", refund] if isinstance(refund, str) else [])
        else:
            argv = ["buy-stamps", m.S, str(count), "--change-home", m.D]
        if starter:
            argv.append("--starter")
        if resume:
            argv.append("--resume")
        with open(os.path.join(m.dir, f"{self.name}.log"), "ab") as log:   # what the client said, for a failed run
            with self.guard:
                if driver and m.stop.is_set():
                    return None
                self.runs += 1
                log.write(f"--- {time.strftime('%H:%M:%S')} {' '.join(argv)}\n".encode())
                log.flush()
                self.proc = subprocess.Popen(self.argv(*argv), cwd=ROOT, env=_env(), stdout=log,
                                             stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL)
        deadline = time.monotonic() + timeout
        kill_at = time.monotonic() + self.rng.uniform(0.4, 8.0) if kill == "random" else None
        while self.proc.poll() is None:
            now = time.monotonic()
            if now > deadline:
                self.proc.kill()
                break
            if kill_at is not None and now >= kill_at:
                self.proc.kill()
                self.kills += 1
                break
            if kill in ("quoted", "paid"):
                states = [o.get("state") for o in self.orders().values() if o.get("state") != "done"]
                if kill in states:
                    time.sleep(self.rng.uniform(0, 0.05))
                    self.proc.kill()
                    self.kills += 1
                    m.count(f"buyer-killed-after-{kill}")
                    break
            if kill == "refund-address" and any(o.get("refund_address") is not None for o in self.unfinished()):
                time.sleep(self.rng.uniform(0, 0.05))
                self.proc.kill()
                self.kills += 1
                m.count("buyer-killed-after-refund-address")
                break
            time.sleep(0.02)
        self.proc.wait()
        rc, self.proc = self.proc.returncode, None
        return rc

    def loop(self) -> None:
        m, r = self.mode, self.rng
        while not m.stop.is_set():
            kill = r.choice([None, "random", "quoted", "paid", "paid"])
            starter = r.random() < 0.2
            self.run_once(r.choice([2, 4, 8]), starter=starter, kill=kill, driver=True)
            m.stop.wait(r.uniform(0.2, 2.0))

    def refund_loop(self) -> None:
        """A buyer that leaves paid orders behind and then asks for the money back, for the stamps, or for both: the
        desk alone must make it one of the two (PAID_STAMPS §15.2), whatever is killed in between."""
        m, r = self.mode, self.rng
        while not m.stop.is_set():
            self.run_once(r.choice([2, 4]), kill=r.choice([None, "paid", "paid", "paid", "random"]), driver=True)
            act = r.choice(["refund", "refund", "resume", "both", "both"])
            if act in ("refund", "both"):
                self.run_once(1, refund=True, kill=r.choice([None, None, "random", "refund-address"]), driver=True)
            if act in ("resume", "both"):
                self.run_once(1, resume=True, kill=r.choice([None, None, "random"]), driver=True)
            m.stop.wait(r.uniform(0.2, 1.5))

    def unfinished(self) -> list:
        return [o for o in self.orders().values() if o.get("state") != "done"]

    def wants_refund(self, o: dict) -> bool:
        """The settle phase's choice for an order of a refunding buyer: one that already sent (or recorded) a refund
        address goes on to be refunded (the desk may have bound it), half of the others are refunded too."""
        return self.refunder and (o.get("refund_address") is not None or o["purchase_id"][0] in "01234567")


class StampsMode(Mode):
    name = "stamps"

    def __init__(self, run):
        super().__init__(run)
        self.stop = threading.Event()
        self.ledger = StampsLedger()
        run.obs.taps.append(self.ledger.tap)
        self.dir = os.path.join(run.tmp, "stamps")
        os.makedirs(os.path.join(self.dir, "buyers"), exist_ok=True)
        self.pass_file = os.path.join(self.dir, "passphrase")
        with open(self.pass_file, "w") as f:
            f.write(PASSPHRASE + "\n")
        os.chmod(self.pass_file, 0o600)
        self.token_file = os.path.join(self.dir, "stamp.token")
        with open(self.token_file, "w") as f:
            f.write("chaos-stamp-token\n")
        self.S = self.D = self.dc = None
        self.dir_all = os.path.join(self.dir, "directory.json")
        self.armed: set = set()         # desks running with a crash point they have not reached yet
        self.desks: list = []           # indices into c.witnesses
        self.stamped: list = []         # indices of the stamped witnesses that have a desk
        self.treasury = None
        self.funded: dict = {}          # workload wallet name -> DESKCOIN it was given
        self.buyers: list = []
        self.next_fault = time.monotonic() + 1.0
        self.episodes: list = []
        self.last_chaos = 0.0
        self.mutant = getattr(run.cfg, "stamps_mutant", None)
        self.pre_orders: dict = {}      # workload wallet -> orders it ended with
        self.in_buy = threading.Lock()

    # ------------------------------------------------------------------ setup

    def configure(self) -> None:
        run, c = self.run, self.c
        self.S = run.cids[-1]
        run.no_rotate.add(self.S)
        for i in c.indices(self.S):
            w = c.witnesses[i]
            if w["kind"] in ("rust", "python") or w["kind"].startswith(("rustm:", "mutant:")):
                if getattr(self.cfg, "stamps_witness_mutant", None) and w["kind"] == "python":
                    w["kind"] = "mutant:" + self.cfg.stamps_witness_mutant
                w["args"] += ["--stamps"]
                w["deferred"] = True        # started once its desk exists (``started``)
                self.stamped.append(i)
        self.D = c.create("zeta", run._kinds(4))

    def _directory(self, *cids) -> dict:
        d = {cid: [self.c.url(i) for i in self.c.indices(cid)] for cid in cids}
        if self.c.tls is not None:
            d["ca"] = self.c.tls.ca_file
        return d

    def _write(self, path: str, obj) -> str:
        with open(path, "w") as f:
            json.dump(obj, f)
        return path

    def started(self) -> None:
        """The desk home runs: issue DESKCOIN, create every desk, give its witness the desk's advertisement, start
        the stamped witnesses, then the desks."""
        run, c = self.run, self.c
        urls = [c.url(i) for i in c.indices(self.D)]
        run.directory[self.D] = urls
        net = RemoteNetwork({self.D: urls}, timeout=run.cfg.client_timeout, **run._tls_kw())
        self.treasury = Wallet("treasury", net, self.D, pledge_ttl=run.cfg.pledge_ttl, max_skew=run.cfg.max_skew)
        total = FUND * 8 + sum(CLI_COINS) * 4
        self.dc = self.treasury.issue("DESKCOIN", total, home=self.D)
        dir_d = self._write(os.path.join(self.dir, "directory-home.json"), self._directory(self.D))
        self._write(self.dir_all, self._directory(self.D, self.S))
        for j in self.stamped:
            wj = c.witnesses[j]
            i = len(c.witnesses)
            name = f"desk-{wj['name']}"
            entry = {"name": name, "cid": self.S, "kind": "desk", "role": "desk", "args": [], "initialised": True,
                     "ready_path": "/v0/desk/info", "witness": j, "env": {},
                     "key": os.path.join(self.dir, f"{name}.key"), "db": os.path.join(self.dir, f"{name}.db"),
                     "wallet": os.path.join(self.dir, name),
                     "store": os.path.join(self.dir, f"{name}.db"),
                     "log": os.path.join(c.dir, "logs", f"{name}.log"), "port": c._port()}
            entry["cmd"] = lambda i=i: self._desk_cmd(i)
            c.witnesses.append(entry)
            c._fix_ports()
            c._ensure_proxies(i)
            out = subprocess.run(
                [sys.executable, "-m", "sigil.deskd", "init", "--wallet", entry["wallet"], "--directory", dir_d,
                 "--home", self.D, "--key", entry["key"], "--db", entry["db"], "--public-url", c.url(i),
                 "--price", f"{self.dc}:{PRICE}", "--passphrase-file", self.pass_file],
                cwd=ROOT, env=_env(), capture_output=True, text=True, check=True, timeout=120)
            cfg = json.loads(out.stdout)["desk"]
            wj["args"] += ["--stamp-token", self.token_file,
                           "--desk-config", self._write(os.path.join(self.dir, f"{name}.json"), cfg)]
            self.desks.append(i)
        if self.mutant:
            from . import desk_mutant
            for i in self.desks:
                c.witnesses[i]["cmd"] = lambda i=i: desk_mutant.command(self.mutant, self._desk_cmd(i))
        c.start_all(only=[i for i in self.stamped])
        for i in self.desks:
            run._register_pk(i)
            c.start(i)
        for i in self.desks:
            c.wait_ready(i)

    def _desk_cmd(self, i: int) -> list:
        c = self.c
        d = c.witnesses[i]
        j = d["witness"]
        cmd = [sys.executable, "-m", "sigil.deskd", "run", "--wallet", d["wallet"], "--directory", self.dir_all,
               "--key", d["key"], "--db", d["db"], "--public-url", c.url(i), "--price", f"{self.dc}:{PRICE}",
               "--passphrase-file", self.pass_file, "--witness", c.url(j), "--witness-token", self.token_file,
               "--port", str(d["port"]), "--starter-count", str(STARTER), "--trust", self.S]
        if c.tls is not None:
            cert, key, _label = c.tls.cert_of(d)
            cmd += ["--witness-admin-url", c.admin_url_of(c.url(j)), "--tls-cert", cert, "--tls-key", key,
                    "--ca-file", c.tls.ca_file]
        return cmd

    def setup(self) -> None:
        run = self.run
        for name, w in run.wallets.items():
            self.treasury.pay(w, self.dc, FUND, home=self.D)
            self.funded[name] = FUND
        pw = PASSPHRASE
        names = [f"buyer-{k}" for k in range(2)] + ([f"refunder-{k}" for k in range(2)] if self.cfg.refunds else [])
        for name in names:
            b = Buyer(self, name)
            b.refunder = name.startswith("refunder")
            subprocess.run(b.argv("init", "--home", self.D, "--name", b.name), cwd=ROOT, env=_env(), check=True,
                           capture_output=True, text=True, timeout=120, stdin=subprocess.DEVNULL)
            w = wallet_store.load(b.dir, cli._network(self.dir_all), pw)
            for amount in CLI_COINS:
                self.treasury.pay(w, self.dc, amount, home=self.D)
                b.funded += amount
            wallet_store.save(w, b.dir)
            self.buyers.append(b)
        # Stamps to start with, before any fault: a starter allowance first (it is the only free stamps).
        for name, w in run.wallets.items():
            self._buy(w, 4, starter=True)
            self._buy(w, TARGET)
        for b in self.buyers if not self.cfg.manual else ():
            b.thread = threading.Thread(target=b.refund_loop if b.refunder else b.loop, daemon=True, name=f"stamps-{b.name}")
            b.thread.start()

    # --------------------------------------------------------------- buying

    def _buy(self, wallet, count: int, *, starter: bool = False, resume: bool = False,
             timeout: float = 8.0) -> dict | None:
        """The real client, in process (the workload wallets). Errors the client reports are counted, anything else
        is an anomaly of the run."""
        # The client prunes the wallet's history of spent payments once an order completes; the harness may still
        # owe a payee one of them (a payment CLI users hand over as a file first): keep what it owes.
        owed = [t for p, _q, t, _r in list(self.run.undelivered) if p == wallet.name] + list(wallet.completed)
        for tid in owed:
            if tid not in self.run.kept and tid in wallet.dossier.transitions:
                self.run.kept[tid] = wallet.dossier.ancestry([tid])
        out = self.run._safe("stamps-buy", lambda: buy_stamps(
            wallet, lambda: None, self.S, count, starter=starter, resume_only=resume, change_home=self.D, timeout=timeout))
        if out is not None:
            self.count("buy-starter" if starter else "buy-paid")
            self.count("buy-errors", len(out["errors"]))
            self.count("stamps-bought", sum(out["bought"].values()))
        return out

    def before_spend(self, wallet) -> None:
        if wallet.name not in self.run.wallets or self.stop.is_set():
            return
        ws = [w for w in wallet.network.all_witnesses(self.S) if w.stamps is not None]
        if not ws:
            return
        have = [len(wallet.stamps.get(w.pk, ())) for w in ws]
        if sum(1 for h in have if h >= LOW) >= quorum(len(self.c.indices(self.S))) and min(have) >= 1:
            return
        self.count("topup")
        self._buy(wallet, max(1, TARGET - min(have)))

    # ---------------------------------------------------------------- faults

    def _alive_desks(self) -> list:
        c = self.c
        return [i for i in self.desks if c.alive(i) and i not in c.down]

    def kill_desk(self, i: int, downtime: float) -> None:
        c = self.c
        if not c.alive(i) or self.stop.is_set():
            return   # (a kill a proxy hook delayed past the heal must not leave a desk dead through the settle)
        c.kill(i)
        self.run.faults["desk-sigkill"] += 1
        t = threading.Timer(downtime, self.restart_desk, args=(i,))
        t.daemon = True
        self.run.restart_timers.append(t)
        t.start()

    def restart_desk(self, i: int, env: dict | None = None) -> None:
        """A desk refuses to start while its witness is unreachable: try again, as a supervisor would."""
        c = self.c
        c.witnesses[i]["env"] = dict(env or {})
        if (env or {}).get("SIGIL_DESK_CRASH_AT"):
            self.armed.add(i)
        else:
            self.armed.discard(i)
        for _ in range(40):
            if self.stop.is_set() or c.alive(i):
                return
            if c.restart(i):
                self.count("desk-restarted")
                return
            time.sleep(0.5)
        self.run.faults["desk-restart-failed"] += 1

    def _arm_desk(self, i: int) -> None:
        r, run = self.rng, self.run
        method = r.choice(["desk/quote", "desk/purchase", "desk/purchase", "desk/starter"]
                           + (["desk/refund", "desk/refund"] if self.cfg.refunds else []))
        phase = r.choice(["before", "during", "after", "after"])
        delay = r.choice([0.0, 0.003, 0.02, 0.1])
        downtime = r.uniform(0.2, 2.5)
        fired = []

        def hook(proxy, m, body):
            if m != method or fired:
                return None
            fired.append(1)
            run.faults[f"desk-kill-{phase}-{method.split('/')[1]}"] += 1
            return (phase, delay, lambda: self.kill_desk(i, downtime))

        self.c.proxies[i].kill_hook = hook

    def _arm_witness_sell(self, j: int) -> None:
        r, run = self.rng, self.run
        phase = r.choice(["during", "after", "after"])
        fired = []
        downtime = r.uniform(0.2, 2.0)

        def hook(proxy, m, body):
            if m != "sell_stamp" or fired:
                return None
            fired.append(1)
            run.faults[f"witness-kill-{phase}-sell_stamp"] += 1
            return (phase, r.choice([0.0, 0.003, 0.02]), lambda: run._crash(j, downtime))

        p = self.c.admin_proxies.get(j) or self.c.proxies[j]
        p.kill_hook = hook

    def chaos_tick(self, now: float) -> None:
        c, r, run = self.c, self.rng, self.run
        for e in [e for e in self.episodes if e[0] <= now]:
            self.episodes.remove(e)
            e[1]()
        # A desk that killed itself at one of its crash points: restart it, as a supervisor would.
        for i in self.desks:
            p = c.procs.get(i)
            if p is not None and p.poll() is not None and i not in c.down:
                c.down.add(i)
                run.faults["desk-self-crash"] += 1
                threading.Thread(target=self.restart_desk, args=(i,), daemon=True).start()
        if now < self.next_fault:
            return
        self.next_fault = now + r.uniform(0.3, 1.6)
        alive = self._alive_desks()
        if not alive:
            return
        i = r.choice(alive)
        roll = r.random()
        f = c.proxies[i].faults
        if roll < 0.14:
            self.kill_desk(i, r.uniform(0.1, 3.0))
        elif roll < 0.34:
            self._arm_desk(i)
        elif roll < 0.42:
            j = c.witnesses[i]["witness"]
            if c.alive(j) and j not in c.retired:
                self._arm_witness_sell(j)
        elif roll < 0.52:
            point = r.choice(CRASH_POINTS + (REFUND_CRASH_POINTS if self.cfg.refunds else ()))
            self.kill_desk(i, 0.1)
            self.run.faults[f"desk-crash-point-{point}"] += 1
            t = threading.Timer(0.3, lambda: threading.Thread(
                target=self.restart_desk, args=(i, {"SIGIL_DESK_CRASH_AT": point}), daemon=True).start())
            t.daemon = True
            t.start()
        elif roll < 0.72:
            f.p_drop = r.choice([0, 0.1, 0.3])
            f.p_lose_reply = r.choice([0, 0.1, 0.3])
            f.p_delay = r.choice([0, 0.3, 0.6])
            f.delay = (0.01, r.choice([0.2, 1.0, run.cfg.client_timeout * 2]))
            f.p_dup = r.choice([0, 0.2, 0.5])
            run.faults["desk-net-fault-episode"] += 1
            self.episodes.append((now + r.uniform(1, 5), f.clear))
        elif roll < 0.84:
            f.partition = r.choice(["refuse", "blackhole"])
            run.faults["desk-partition"] += 1
            self.episodes.append((now + r.uniform(0.5, 4), lambda f=f: setattr(f, "partition", None)))

    # ------------------------------------------------------------- healing

    def heal_begin(self) -> None:
        self.stop.set()
        for b in self.buyers:
            with b.guard:   # a run that was being started either got its process (killed below) or sees ``stop`` and does not start
                if b.proc is not None and b.proc.poll() is None:
                    b.proc.kill()
        for b in self.buyers:
            if b.thread is not None:
                b.thread.join(30)
        for i in self.desks:
            self.c.witnesses[i]["env"] = {}
        self.revive_desks()

    def revive_desks(self) -> None:
        """After the faults, every desk runs and none is armed. A desk restarted with a crash point
        (``SIGIL_DESK_CRASH_AT``) that has not reached it yet would reach it during the settle, when a buyer's
        resume runs, and die; ``restart_desk`` (the timer a kill sets) gives up once ``stop`` is set, so it then
        stayed dead and its buyers' paid orders could not finish: ``STAMPS-paid-order-lost`` with
        ``STAMPS-buyer-charged-wrongly`` and ``STAMPS-desk-income-mismatch`` on that desk's account. So: an armed
        desk that is running is restarted unarmed, a dead one is started."""
        for i in self.desks:
            if i in self.armed and self.c.alive(i):
                self.c.kill(i)
                self.count("desk-disarmed")
            for _ in range(40):
                if self.c.alive(i):
                    break
                self.c.witnesses[i]["env"] = {}
                if self.c.restart(i):
                    self.count("desk-revived")
                    break
                time.sleep(0.5)
            self.armed.discard(i)

    def heal_end(self) -> None:
        """A user keeps stamps: every witness request costs one, and so does each re-seal a wallet's recovery makes of
        a pending payment, so a wallet that ran its pool dry cannot settle its pledges until it buys more. Top the
        workload wallets up before the settle phase; the lowest pool found is reported (``pool-min-at-heal``)."""
        self.revive_desks()   # (a desk armed with a crash point may have died since heal_begin)
        run = self.run
        low = None
        for name, w in run.wallets.items():
            ws = [x for x in w.network.all_witnesses(self.S) if x.stamps is not None]
            have = min((len(w.stamps.get(x.pk, ())) for x in ws), default=0)
            low = have if low is None else min(low, have)
            with run._locked(name):
                for _ in range(2):
                    out = self._buy(w, RECOVERY_POOL)
                    if out is not None and not out["errors"]:
                        break
        if low is not None:
            self.stats["pool-min-at-heal"] = low

    def settle_tick(self) -> None:
        """A user whose stamps ran out buys more: the wallet's recovery (every re-seal of a pending payment costs one
        stamp per member it asks) must not be starved by the harness's one-off top-up at the heal. Seen in
        ``--stamps`` seeds 25 and 32: ``pledge-unsettled`` / ``final-payment-failed`` with ``stamps_left`` 0 for every
        member after about a hundred recovery passes over several pending payments, though the wallet had been given
        ``RECOVERY_POOL`` stamps per member at the heal. Called between the passes of the settle phase."""
        run = self.run
        for i in self.desks:   # backstop: a desk that is down while the faults are over is started again
            if not self.c.alive(i):
                self.revive_desks()
                break
        for name, w in list(run.wallets.items()):
            ws = [x for x in w.network.all_witnesses(self.S) if x.stamps is not None]
            if not ws or min(len(w.stamps.get(x.pk, ())) for x in ws) >= LOW:
                continue
            with run._locked(name):
                self._buy(w, RECOVERY_POOL)
            self.count("settle-topup")

    def settle(self, deadline: float) -> None:
        """Every order a buyer paid completes: resume them all, in process and through the CLI, until none is left.

        The CLI buyers go first (their orders are the oldest), and each round is one attempt; a run that fails for a
        reason that clears by itself (a desk that only just restarted, a witness still catching up) must not use up the
        whole budget, so the loop makes at least ``SETTLE_ROUNDS`` rounds whatever the time. The invariant is not
        relaxed: an order still unfinished after the last round is a violation (``STAMPS-paid-order-lost``).

        Paid orders still unfinished then get the second window of ``gaveup.py``: one that finishes in it was the
        harness giving up (``harness:settle-gave-up``), one that does not is the violation as before."""
        began = time.monotonic()
        end = max(deadline, time.monotonic()) + 60
        rounds, left, bad = self._resume_rounds(end, SETTLE_ROUNDS, 8.0)
        late = self._unfinished_paid()
        if late:
            second = time.monotonic()
            run = self.run
            more, left, bad2 = self._resume_rounds(second + run.extra_time(), SETTLE_ROUNDS, 30.0)
            bad += bad2
            for buyer, pid in sorted(late - self._unfinished_paid()):
                run.gave_up("STAMPS-paid-order-lost", second, buyer=buyer, purchase_id=pid[:16],
                            rounds=rounds, extra_rounds=more)
            rounds += more
        self.count("settle-left", left)
        self.count("settle-rounds", rounds)
        self.count("settle-cli-failed-runs", bad)
        self.stats["settle-seconds"] = round(time.monotonic() - began, 1)

    def _unfinished_paid(self) -> set:
        """``(buyer, purchase_id)`` of the orders ``check`` would report as ``STAMPS-paid-order-lost``."""
        orders = [(b.name, b.orders()) for b in self.buyers]
        orders += [(name, dict(w.stamp_orders)) for name, w in self.run.wallets.items()]
        return {(name, pid) for name, by_id in orders for pid, o in by_id.items()
                if o.get("state") != "done" and "serials" in o and o.get("payment_tid") is not None
                and not o.get("starter") and not o.get("refunded")}

    def _resume_rounds(self, end: float, min_rounds: int, timeout: float) -> tuple:
        run = self.run
        rounds = left = bad = 0
        while True:
            rounds += 1
            left = 0
            for b in self.buyers:
                if b.unfinished():
                    for o in [o for o in b.unfinished() if o.get("state") == "paid" and b.wants_refund(o)]:
                        bad += b.run_once(1, refund=o["purchase_id"], timeout=150) != 0
                    if b.unfinished():
                        rc = b.run_once(1, resume=True, timeout=150)
                        bad += rc != 0
                left += len(b.unfinished())
            for name, w in run.wallets.items():
                with run._locked(name):
                    self._buy(w, 1, resume=True, timeout=timeout)
                    left += sum(1 for o in w.stamp_orders.values() if o.get("state") != "done" and "serials" in o)
            if not left or (time.monotonic() >= end and rounds >= min_rounds):
                break
            self.settle_tick()
            time.sleep(1.0)
        return rounds, left, bad

    # ---------------------------------------------------------------- checks

    def _rows(self, d: dict) -> list:
        db = sqlite3.connect(f"file:{d['db']}?mode=ro", uri=True)
        try:
            return [dict(zip(("purchase_id", "client", "count", "amount", "state", "sigil", "address"), r))
                    for r in db.execute("SELECT purchase_id, client, count, amount, state, sigil, address FROM purchases")]
        finally:
            db.close()

    def _starter_used(self, d: dict) -> int:
        db = sqlite3.connect(f"file:{d['db']}?mode=ro", uri=True)
        try:
            return sum(r[0] for r in db.execute("SELECT used FROM starter"))
        finally:
            db.close()

    def _dc_balance(self, w) -> int:
        return w.balance(self.dc)

    def _lost_detail(self, name: str, w, pid: str, o: dict) -> dict:
        """Everything needed to tell, from the violation alone, where a paid order stopped: the buyer's record of the
        order and of its payment, what each desk's own books say of this purchase, and the end of the client's log."""
        tid = o.get("payment_tid")
        q = o.get("quote") or {}
        pledge = [list(p) for p in w.pledged.values() if p[1] == tid]
        detail = {"order": {"count": o.get("count"), "payment_tid": tid[:16], "ref": o.get("ref"),
                            "quote_expires": q.get("expires"), "quote_amount": q.get("amount")},
                  "payment": {"pending": tid in w.pending, "completed": tid in w.completed,
                              "in_dossier": tid in w.dossier.transitions, "pledges": pledge,
                              "now": int(w.clock())}}
        rows = []
        for i in self.desks:
            d = self.c.witnesses[i]
            try:
                rows += [{"desk": d["name"], "state": r["state"], "count": r["count"]}
                         for r in self._rows(d) if r["purchase_id"] == pid]
            except sqlite3.Error as e:
                rows.append({"desk": d["name"], "error": repr(e)[:100]})
        detail["desk_rows"] = rows
        # Whether the harness gave up early or the order is stuck: how long and how often it tried, and how busy
        # the machine was (a load-induced timeout is not a finding; re-run it alone).
        detail["settle"] = {k: self.stats.get(k) for k in ("settle-seconds", "settle-rounds", "settle-left",
                                                           "settle-cli-failed-runs")}
        detail["desks_dead_at_check"] = self.stats.get("desks-dead-at-check", [])
        detail["loadavg"] = [round(x, 1) for x in os.getloadavg()]
        tail = ""
        try:
            with open(os.path.join(self.dir, f"{name}.log"), "rb") as f:   # the CLI buyers' own log
                tail = f.read()[-12000:].decode("utf-8", "replace")
        except OSError:
            pass
        detail["client_log_tail"] = tail
        return detail

    def check(self) -> list:
        run, c = self.run, self.c
        out: list = self.tap_failures()
        for i in self.desks:   # stop the desks: their files are read, not shared
            if c.alive(i):
                c.kill(i, signal.SIGTERM)
            else:   # a desk that is not running now was not running when the buyers resumed: how did it end?
                p = c.procs.get(i)
                self.stats.setdefault("desks-dead-at-check", []).append(
                    {"desk": c.witnesses[i]["name"], "returncode": None if p is None else p.returncode,
                     "armed": i in self.armed, "down": i in c.down, "env": dict(c.witnesses[i].get("env") or {})})
        net = cli._network(self.dir_all)
        # -- every buyer: its orders and its DESKCOIN
        buyers: dict = {}
        for name, w in run.wallets.items():
            buyers[name] = {"orders": dict(w.stamp_orders), "funded": self.funded.get(name, 0),
                            "balance": self._dc_balance(w), "wallet": w}
        for b in self.buyers:
            wl = wallet_store.load(b.dir, net, PASSPHRASE)
            buyers[b.name] = {"orders": dict(wl.stamp_orders), "funded": b.funded, "balance": self._dc_balance(wl),
                              "wallet": wl}
            # A CLI buyer never spends a stamp: what its finished orders say it was given is what it holds.
            given = sum(o.get("count", 0) for o in wl.stamp_orders.values()
                        if o.get("state") == "done" and not o.get("refunded"))
            have = sum(len(v) for v in wl.stamps.values())
            if given != have:
                out.append({"kind": "STAMPS-delivered-stamps-mismatch", "buyer": b.name, "orders_done_stamps": given,
                            "stamps_in_wallet": have})
        order_of: dict = {}
        for name, info in buyers.items():
            for pid, o in info["orders"].items():
                order_of[pid] = (name, o)
        recorded: dict = defaultdict(int)         # (buyer, desk witness pk) -> price of orders it recorded as paid
        total_recorded: dict = defaultdict(int)
        for name, info in buyers.items():
            for pid, o in info["orders"].items():
                paid = o.get("payment_tid") is not None and not o.get("starter") and not o.get("refunded")
                if paid:
                    amount = PRICE * o["count"]
                    recorded[(name, o["witness"])] += amount
                    total_recorded[name] += amount
                if o.get("state") != "done" and "serials" in o and paid:
                    out.append({"kind": "STAMPS-paid-order-lost", "buyer": name, "purchase_id": pid[:16],
                                "state": o.get("state"), "witness": o["witness"][:12],
                                **self._lost_detail(name, info["wallet"], pid, o)})
        for name, info in buyers.items():
            lost = info["funded"] - info["balance"]
            if lost != total_recorded[name]:
                out.append({"kind": "STAMPS-buyer-charged-wrongly", "buyer": name, "funded": info["funded"],
                            "balance": info["balance"], "charged": lost, "recorded_paid_orders": total_recorded[name]})
            pools: dict = defaultdict(set)
            for pk, stamps in info["wallet"].stamps.items():
                serials = [s["serial"] for s in stamps]
                if len(serials) != len(set(serials)):
                    out.append({"kind": "STAMPS-duplicate-stamp-in-wallet", "buyer": name, "witness": pk[:12]})
                pools[pk].update(serials)
        # -- every desk
        for i in self.desks:
            d = c.witnesses[i]
            wj = c.witnesses[d["witness"]]
            wpk = wj.get("pk")
            rows = self._rows(d)
            rows_by = {r["purchase_id"]: r for r in rows}
            income: dict = defaultdict(int)
            held = set()
            try:
                dw = wallet_store.load(d["wallet"], net, PASSPHRASE, keys=False)
                held = {h["sigil"] for h in dw.holdings.values() if h["parcel"]["asset"] == self.dc}
            except Exception as e:  # noqa: BLE001
                out.append({"kind": "STAMPS-desk-wallet-unreadable", "desk": d["name"], "error": repr(e)[:200]})
            paid_count = 0
            for row in rows:
                if row["state"] not in ("paid", "delivered"):
                    continue
                paid_count += row["count"]
                who = order_of.get(row["purchase_id"])
                if who is None:
                    out.append({"kind": "STAMPS-unknown-purchase", "desk": d["name"], "purchase_id": row["purchase_id"][:16]})
                else:
                    income[(who[0], wpk)] += row["amount"]
                if row["sigil"] not in held:
                    out.append({"kind": "STAMPS-desk-lost-payment", "desk": d["name"], "purchase_id": row["purchase_id"][:16],
                                "state": row["state"], "amount": row["amount"]})
            for key in set(income) | {k for k in recorded if k[1] == wpk}:
                if income[key] != recorded[key]:
                    out.append({"kind": "STAMPS-desk-income-mismatch", "desk": d["name"], "buyer": key[0],
                                "desk_income": income[key], "buyer_recorded": recorded[key]})
            used = self._starter_used(d)
            signed = len(self.ledger.signed.get(wj["name"], ()))
            # (a refunded purchase whose signatures never left the desk may have had some made at the witness)
            never_sent = {b for pid, bl in self.ledger.blinded_of.items() if pid not in self.ledger.answered
                          and (rows_by.get(pid) or {}).get("state") in ("refunding", "refunded") for b in bl}
            signed = len(self.ledger.signed.get(wj["name"], set()) - never_sent) if self.cfg.refunds else signed
            if signed > paid_count + used:
                out.append({"kind": "STAMPS-desk-over-issued", "desk": d["name"], "witness_signed": signed,
                            "paid_for": paid_count, "starter_allowance_used": used})
            granted = self.ledger.starter_ok.get(d["name"], 0)
            if used > STARTER or granted > STARTER:
                out.append({"kind": "STAMPS-starter-exceeded", "desk": d["name"], "allowance": STARTER,
                            "desk_says_used": used, "granted_by_proxy_count": granted})
        if self.cfg.refunds:
            out += self._check_refunds(buyers)
        for (witness, serial), n in self.ledger.redeemed.items():
            if n > 1:
                out.append({"kind": "STAMPS-stamp-redeemed-twice", "witness": witness, "serial": serial[:16], "answers": n})
        return out

    def _check_refunds(self, buyers: dict) -> list:
        """PAID_STAMPS §15.2, per paid order: one payment buys the stamps or is returned, never both, and once the
        faults stopped and every order was resumed or refunded, never neither.

        The buyer's record (``done`` with ``refunded`` set, or ``done`` as delivered), the desk's row (``refunded`` or
        ``delivered``) and the witness's blind signatures (none for a refunded purchase's blinded values) must agree.
        The money side (the buyer lost the price of delivered orders only, a desk's income is the delivered and paid
        purchases only) is the existing ``STAMPS-buyer-charged-wrongly`` / ``STAMPS-desk-income-mismatch``, which
        leave refunded orders out."""
        c, lg = self.c, self.ledger
        out: list = []
        rows: dict = {}
        for i in self.desks:
            d = c.witnesses[i]
            for r in self._rows(d):
                rows[r["purchase_id"]] = (d, r)
        tally = {"refunded": 0, "delivered": 0}
        for name, info in buyers.items():
            for pid, o in info["orders"].items():
                if o.get("payment_tid") is None or o.get("starter") or pid not in rows:
                    continue
                d, row = rows[pid]
                done, refunded = o.get("state") == "done", bool(o.get("refunded"))
                head = {"buyer": name, "purchase_id": pid[:16], "desk": d["name"], "desk_state": row["state"],
                        "order_state": o.get("state"), "order_refunded": refunded}
                if row["state"] in ("refunding", "refunded") or refunded:
                    blinded = lg.blinded_of.get(pid, set())
                    signed = lg.signed.get(c.witnesses[d["witness"]]["name"], set())
                    # Signatures the witness made but the desk never sent (it answered 503 after a failed or lost
                    # ``sell_stamp``, or died before recording) reach nobody: a refund after that is not "both".
                    # Signatures that left the desk (a 200 to the purchase, seen at its proxy) and a refund are.
                    if pid in lg.answered or row["state"] == "delivered":
                        out.append({"kind": "STAMPS-refund-and-stamps", **head, "signed_values": len(blinded & signed)})
                    elif not (done and refunded and row["state"] == "refunded"):
                        kind = "STAMPS-refund-unsettled" if row["state"] in ("refunding", "refunded") \
                            else "STAMPS-refund-recorded-without-desk"
                        out.append({"kind": kind, **head})
                    else:
                        tally["refunded"] += 1
                elif done and row["state"] != "delivered":
                    out.append({"kind": "STAMPS-order-done-desk-not-delivered", **head})
                elif done:
                    tally["delivered"] += 1
        for k, v in tally.items():
            self.count(f"refund-check-{k}-orders", v)
        return out

    # ----------------------------------------------------------------- end

    def finish(self) -> None:
        self.stop.set()
        for b in self.buyers:
            if b.proc is not None and b.proc.poll() is None:
                b.proc.kill()

    def summary(self) -> dict:
        lg = self.ledger
        return {**self.stats, "quotes": sum(lg.quotes.values()), "purchases_ok": sum(lg.purchases_ok.values()),
                "starter_granted": sum(lg.starter_ok.values()), "starter_refused": sum(lg.starter_refused.values()),
                "stamps_signed": sum(len(v) for v in lg.signed.values()),
                "refunds_answered": sum(lg.refund_ok.values()), "refunds_refused": sum(lg.refund_refused.values()),
                "stamps_redeemed": len(lg.redeemed), "cli_runs": sum(b.runs for b in self.buyers),
                "cli_kills": sum(b.kills for b in self.buyers)}
