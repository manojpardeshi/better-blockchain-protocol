"""One seeded chaos run: a multi-process constellation, wallets at work, faults everywhere.

    python -m tests.integration.chaos.run --seeds 1-20 [--ops 60] [--minutes 60] [--out stats.json]
    ... [--tls] [--stamps] [--bonds]      opt-in modes (combinable, default off; see modes.py and mode_*.py)

A run (``ChaosRun``):

1. **Setup.** 2-3 constellations of 4, 5 or 7 witness processes, Rust and Python mixed
   (``Config.random`` draws the shape from the seed); constellation 0 may have a successor
   committee of 4 mixed standby members probing it for heartbeats; Byzantine processes
   within (or, for non-vacuity, beyond) *f*; every process behind a ``FaultProxy``.
   Honest wallets (alice, bob, carol, dave) issue assets; mallory is an equivocating owner.
2. **Workload with faults.** Worker threads pay, swap, settle expired pledges, let mallory
   try double spends, run the delayed-request/expiry scenario, and the operator rotates a
   constellation and, after cutting the committee off from the home for longer than
   ``dead_man``, drives a succession. Meanwhile a chaos thread SIGKILLs and restarts
   processes (also from proxy hooks at chosen points: mid-SPEND, mid-RELEASE, mid-MIRROR,
   mid-FREEZE/ADOPT, mid-STANDBY/SUCCEED, mid-commit), drops / delays / duplicates /
   reorders / holds requests, partitions witnesses and standby members, skews clocks and
   fills disks.
3. **Heal and settle.** Every fault is cleared, every process restarted, held requests are
   delivered late, and each wallet must settle its pledges and make a fresh payment within
   ``liveness_bound`` seconds.
4. **Check.** ``invariants.check`` (S1, S1b, S2, S5, S6) on everything observed plus a final
   STATUS sweep of every honest process; S3 (supply conserved per asset, nothing credited
   twice, nothing held that a complete transition consumed) and S4 (every holding verifies
   with a fresh verifier) on the wallets.

``ChaosRun.result`` holds the statistics: operations by kind and outcome, faults injected,
violations, liveness failures and anomalies (unexpected exception types inside wallet code).
"""

import argparse
import json
import os
import random
import shutil
import sys
import tempfile
import threading
import time
import traceback
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack
from dataclasses import asdict, dataclass, field

from sigil import Wallet, locks, model, wallet_store
from sigil.charter import Registry, charter_hash, faults, quorum, serves_evidence
from sigil.proofs import verify_vote
from sigil.server import RemoteNetwork, RemoteStandby, RemoteWitness, RotationIncomplete
from sigil.swap import _pays, propose_swap
from sigil.validate import Dossier, InvalidDossier, TrustPolicy, Verifier
from sigil.wallet import SealFailed, mirror_acks
from sigil.witness import Rejected

from . import gaveup, invariants, modes
from .payment_recovery import RecoverySealTrace
from .status_trace import ReleaseTraceNetwork
from .cluster import RUST_BIN, TOKEN, ChaosCluster, build_skew_shim, tmpfs_available

# A store on its own tmpfs (full-disk faults) must have room for the whole run's data: the filler,
# not the workload, has to be what fills it. 2 MiB held a Python witness's log for only ~40 payments.
STORE_VOLUME_KIB = 8192
STORE_VOLUME_MIN_FREE = 256 * 1024

EXPECTED = (SealFailed, ValueError, InvalidDossier, Rejected, RotationIncomplete, RuntimeError)


def rust_available() -> bool:
    return os.path.exists(RUST_BIN) and os.access(RUST_BIN, os.X_OK)


SEAL_SHORT_NO_BINDER = "known:seal-short-no-binder"


def classify_undelivered(last_error: str | None, seals: list, faulty: set | None = None) -> str:
    """``SEAL_SHORT_NO_BINDER`` for the one unavoidable remainder of a short seal, else ``payment-undelivered``.

    A seal that reached its quorum with the vote of a member the payee has since convicted used to be the
    residual ``known:seal-short-by-conviction`` (VERIFICATION §4c): the members that never bound the transition
    could not do so once the authorisation expired. Since SPEC §5.1 step 4a they bind on the evidence of the short
    seal itself, ``Wallet.reinforce_seals`` asks them, and the same refusal is a **failure**: it means that the
    repair did not run or did not work. What stays unavoidable is a seal that fewer than a quorum of non-convicted
    members can still carry: too many of them are bound to another transition at that generation or past it, which
    only an owner that authorised another transition (SPEC §4 rules 1 and 2) can cause, and no member can vote for
    the transition any more. The class applies only when every part holds, from ``_seal_view`` rows, else the entry
    stays a plain, failing ``payment-undelivered``:

    * the payee's refusal is exactly ``seal lacks a quorum of valid votes``;
    * there is at least one seal short for the payee, and each short seal had a raw quorum
      (``valid_members >= quorum``) that the conviction alone removed (``convicted_among >= 1``,
      ``valid_members - convicted_among < quorum``), so a seal short for any other reason (too few
      votes, an unknown charter, a forged vote) is never absorbed;
    * no row of another kind (a deep-confirmation row, an error string) is present;
    * every member of the home answered STATUS for each short seal (``silent == 0``): a member that did not answer
      might be able to vote, and a failed diagnosis is no excuse;
    * for at least one short seal fewer non-convicted members than the quorum can still carry the transition
      (``carry`` counts those bound to it and those unbound at a generation not above its own: ``reinforce_seals``
      could otherwise get a fresh seal for each, and the refusal would be a real failure); other short seals may be
      repairable, they do not rescue a payment with one that is not;
    * ``faulty`` (the first six hex digits of the Byzantine members' keys, when the caller knows them): every
      convicted member that counted in a short seal is one of them. A conviction of a member the harness runs
      honestly is not this residual but an honest member that equivocated, and stays a failing entry.
    """
    if not last_error or "seal lacks a quorum of valid votes" not in last_error:
        return "payment-undelivered"
    short = doomed = 0
    for row in seals:
        if not isinstance(row, dict) or "deep" in row:
            return "payment-undelivered"
        sh = row.get("short")
        if sh is None:
            continue
        q = sh["quorum"]
        if not (row["valid_members"] >= q and row["convicted_among"] >= 1
                and row["valid_members"] - row["convicted_among"] < q):
            return "payment-undelivered"
        if faulty is not None and not set(sh["convicted"]) <= faulty:
            return "payment-undelivered"
        if sh.get("silent") != 0:
            return "payment-undelivered"
        carry = sum(1 for m in sh["now"] if m[0] not in sh["convicted"]
                    and ((m[2] == sh["tid"] and m[1] == sh["gen"]) or (not m[2] and m[1] <= sh["gen"])))
        short += 1
        # A short seal that a quorum of non-convicted members can still carry is one ``reinforce_seals`` repairs; it
        # does not save a payment with another seal that cannot be repaired (the dossier still fails on that one).
        doomed += carry < q
    return SEAL_SHORT_NO_BINDER if short and doomed else "payment-undelivered"


@dataclass
class Config:
    seed: int
    ops: int = 40
    workers: int = 2
    sizes: list = field(default_factory=lambda: [4, 4])   # witnesses per constellation
    kinds: str = "mixed"            # mixed | rust | python
    byz: int = 0                    # Byzantine witnesses in constellation 0
    byz_modes: str = "equivocate,lie,withhold,garbage,fabricate,fabricate_bad"
    byz_other: int = 0              # Byzantine witnesses in each other constellation (<= f)
    byz_standby: int = 0            # Byzantine standby members in constellation 0's committee
    byz_standby_modes: str = "ackonly,lie,signany,junksnap,norelease"
    committee: bool = True          # constellation 0 has a successor committee
    evidence_required: bool = True  # wallets list every constellation in Wallet.evidence_required (SPEC §4 rule 3b):
                                    # the cluster is all current software, and a Byzantine ``fabricate`` member needs it
    dead_man: int = 4
    probe_every: float = 0.5
    rotation: bool = True
    succession: bool = True
    kills: bool = True
    hooks: bool = True
    net_faults: bool = True
    partitions: bool = True
    skew: str = "within"            # none | within | beyond_f | beyond_q
    disk: bool = True
    mutant: str | None = None       # every honest witness of constellation 0 runs this mutant
                                    # (mutant.py name, or "rust:<name>" for rust_mutants.py)
    mallory: bool = True
    mallory_targeted: float = 0.5
    delayed_expiry: int = 1         # how many delayed-request scenarios
    pledge_ttl: int = 4
    max_skew: int = 3
    client_timeout: float = 1.5
    liveness_bound: float = 150.0
    settle_extra: float = 60.0      # base budget of a settle step's second window (gaveup.py), times the load factor
    deep_threshold: int = 200
    chaos_rate: float = 1.0         # scales how often the chaos thread acts
    # Opt-in modes (never drawn by Config.random, so the seeds of a plain run keep their meaning):
    evidence_charter: bool = False  # every constellation's genesis charter carries ``evidence: true`` (SPEC §3.7); the wallets
                                    # then do NOT use the holder-side ``evidence_required`` knob (``--evidence``, ``check_evidence_charter``)
    tls: bool = False               # mode_tls.py: HTTPS everywhere, admin listeners, a rogue-CA witness
    stamps: bool = False            # mode_stamps.py: a stamped constellation, stamp desks, purchases
    refunds: bool = False           # mode_stamps.py (needs ``stamps``): buyers that ask the desks for refunds (``--refunds``)
    bonds: bool = False             # mode_bonds.py: bonded witnesses, auditors, an equivocator, claims
    manual: bool = False            # tests only: the modes start no driver threads of their own (the test drives them)
    stamps_mutant: str | None = None   # desk_mutant.py name: every stamp desk runs this mutant (non-vacuity tests)
    stamps_witness_mutant: str | None = None   # mutant.py name: the stamped constellation's Python members run it
    bonds_mutant: str | None = None    # auditor_mutant.py name: every auditor runs this mutant (non-vacuity tests)

    @classmethod
    def random(cls, seed: int, **over) -> "Config":
        r = random.Random(seed)
        n_const = r.choice([2, 2, 3])
        sizes = [r.choice([4, 4, 5, 7]) for _ in range(n_const)]
        cfg = cls(seed=seed, sizes=sizes, kinds=r.choice(["mixed", "mixed", "mixed", "rust", "python"]),
                  # Every Byzantine witness may also answer garbage (still drawn, so the other
                  # choices of a seed stay what they were when garbage was a third of the runs).
                  byz_modes=r.choice(["equivocate,lie,withhold,garbage,fabricate,fabricate_bad"] * 3),
                  committee=r.random() < 0.7, rotation=r.random() < 0.6, succession=r.random() < 0.5,
                  skew=r.choice(["none", "within", "within", "beyond_f"]),
                  byz=r.choice([0, 0, 1]), byz_other=r.choice([0, 0, 1]),
                  disk=r.random() < 0.5, delayed_expiry=r.choice([0, 1, 1, 2]),
                  workers=r.choice([1, 2, 2, 3]))
        cfg.succession = cfg.succession and cfg.committee
        # Drawn last, so the earlier draws (and the shapes of older seeds) stay as they were.
        cfg.byz_standby = r.choice([0, 0, 1]) if cfg.committee else 0
        for k, v in over.items():
            setattr(cfg, k, v)
        return cfg


class Anomaly(Exception):
    pass


class ChaosRun:
    def __init__(self, cfg: Config, workdir: str | None = None, keep: bool = False, log=None):
        self.cfg = cfg
        self.rng = random.Random(cfg.seed)
        self.keep = keep
        self.tmp = workdir or tempfile.mkdtemp(prefix=f"sigil-chaos-{cfg.seed}-")
        self.log_fn = log
        self.obs = invariants.Observer()
        # The bonds mode moves the auditors' and claimers' clocks past an unfinished claim (BOND-4), which
        # needs the shim even when the run draws no clock faults (``skew="none"``: every offset stays 0).
        self.skew_so = build_skew_shim(self.tmp) if cfg.skew != "none" or cfg.bonds else None
        self.c = ChaosCluster(os.path.join(self.tmp, "cluster"), self.obs, cfg.seed, skew_so=self.skew_so,
                              client_timeout=cfg.client_timeout + 0.5)
        self.no_rotate: set = set()      # constellations the modes keep out of rotations (their processes are not replaceable)
        self.extra_ops: dict = {}         # op name -> fn(random.Random) -> outcome, added by the modes
        self.modes: list = []             # modes.Mode objects (--tls, --stamps, --bonds), in that order
        modes.attach(self)
        self.stop = threading.Event()
        self.ops = Counter()
        self.faults = Counter()
        self.anomalies: list = []
        self.violations: list = []
        self.uncertain: list = []
        self.liveness: list = []
        self.notes: list = []
        # One tid may have several pledge episodes when another input keeps a
        # pending transition alive.
        self.released: list[invariants.ReleasedPledge] = []
        self.payee_of: dict = {}          # tid -> (payer, payee, [ref])
        self.recovery_seals = RecoverySealTrace()
        self.undelivered: list = []       # (payer, payee, tid, refs)
        self.kept: dict = {}              # tid -> the payment's dossier, kept by a mode before a client call prunes the wallet
        self.why_undelivered: dict = {}   # tid -> why the last delivery attempt failed
        self.swaps: list = []             # (a, b, header, body, tid)
        self.wallet_locks: dict = {}
        self.op_lock = threading.Lock()   # operator: one rotation/succession at a time
        # A failed FREEZE cannot be rolled back: keep the exact proposal and operator
        # client so it can be completed once the injected faults have healed.
        self.deferred_rotations: list[tuple[str, list[str], RemoteNetwork, RotationIncomplete | None]] = []
        self.deferred_successions: list = []   # (cid, new_urls, new_committee_urls, net, new indices)
        self.dir_lock = threading.Lock()
        self.directory: dict = {}
        self.committees: dict = {}
        self.cids: list = []
        self.byz_idx: set = set()
        self.faulty_clock: set = set()    # witness indices whose clock left the bound
        self.restart_timers: list = []
        self.started = time.monotonic()
        self.result: dict = {}

    def _tls_kw(self, url: str | None = None, admin: bool = False) -> dict:
        """Client settings for ``RemoteWitness`` / ``RemoteStandby``: the CA (TLS mode) and, for an operator call
        to the member at ``url``, its operator listener."""
        if getattr(self, "c", None) is None or self.c.tls is None:   # (a bare ChaosRun built by a unit test has no cluster)
            return {}
        kw = {"cafile": self.c.tls.ca_file}
        if admin and url is not None and self.c.admin_url_of(url):
            kw["admin_url"] = self.c.admin_url_of(url)
        return kw

    # ------------------------------------------------------------ logging

    def log(self, msg: str) -> None:
        line = f"[seed {self.cfg.seed} {time.monotonic() - self.started:7.1f}s] {msg}"
        self.notes.append(line)
        if self.log_fn:
            self.log_fn(line)

    def anomaly(self, where: str, exc: BaseException) -> None:
        tb = traceback.extract_tb(exc.__traceback__)
        frames = [f for f in tb if "/sigil/" in f.filename] or tb
        loc = f"{os.path.relpath(frames[-1].filename)}:{frames[-1].lineno} in {frames[-1].name}" if frames else "?"
        key = f"{type(exc).__name__} at {loc}"
        for a in self.anomalies:
            if a["key"] == key:
                a["count"] += 1
                a["ops"] = sorted(set(a["ops"]) | {where})
                return
        self.anomalies.append({"key": key, "count": 1, "ops": [where], "error": repr(exc)[:300],
                               "trace": "".join(traceback.format_exception(type(exc), exc, exc.__traceback__))[-3000:]})
        self.log(f"ANOMALY in {where}: {key}: {exc!r}"[:300])

    def _safe(self, where: str, fn, *args, default=None):
        """Call wallet code that must not take the harness down: expected refusals give
        ``default``, anything else is recorded as an anomaly."""
        try:
            return fn(*args)
        except EXPECTED:
            return default
        except Exception as e:  # noqa: BLE001
            self.anomaly(where, e)
            return default

    # ------------------------------------------------------------ setup

    def _kinds(self, n: int) -> list:
        if self.cfg.kinds == "rust":
            return ["rust"] * n
        if self.cfg.kinds == "python":
            return ["python"] * n
        ks = [self.rng.choice(["rust", "python"]) for _ in range(n)]
        ks[0], ks[-1] = "rust", "python"
        return ks

    def setup(self) -> None:
        cfg, c = self.cfg, self.c
        names = ["orion", "lyra", "vega"]
        for ci, n in enumerate(cfg.sizes):
            kinds = self._kinds(n)
            nbyz = cfg.byz if ci == 0 else min(cfg.byz_other, faults(n))
            for j in range(nbyz):
                kinds[1 + j] = "byz:" + cfg.byz_modes
            if ci == 0 and cfg.mutant:
                m = ("rustm:" + cfg.mutant[5:]) if cfg.mutant.startswith("rust:") else ("mutant:" + cfg.mutant)
                kinds = [m if k in ("python", "rust") else k for k in kinds]
            committee = self._kinds(4) if (ci == 0 and cfg.committee) else None
            if committee:
                for j in range(cfg.byz_standby):
                    committee[1 + j] = "byzk:" + cfg.byz_standby_modes
            cid = c.create(names[ci], kinds, committee=committee, dead_man=cfg.dead_man if committee else None,
                           evidence=cfg.evidence_charter)
            self.cids.append(cid)
            for i in c.indices(cid):
                if c.witnesses[i]["kind"].startswith("byz:"):
                    self.byz_idx.add(i)
            if committee:
                members = [c.probe_url(i) for i in c.indices(cid)]
                for i in c.indices(cid, role="standby"):
                    c.witnesses[i]["args"] += ["--members", *members, "--probe-every", str(cfg.probe_every)]
        for m in self.modes:
            m.configure()
        if cfg.disk and tmpfs_available(os.path.join(self.tmp, "probe-mnt")):
            for i in self._honest_witnesses():
                if self.rng.random() < 0.3:
                    if c.put_on_tmpfs(i, STORE_VOLUME_KIB):
                        self.faults["tmpfs-store"] += 1
        for i in range(len(c.witnesses)):
            self._register_pk(i)
        c.start_all(only=[i for i, w in enumerate(c.witnesses) if not w.get("deferred")])
        for m in self.modes:
            m.started()
        for cid in self.cids:
            self.directory[cid] = [c.url(i) for i in c.indices(cid)]
            ks = c.indices(cid, role="standby")
            if ks:
                self.committees[cid] = [c.url(i) for i in ks]
        self._initial_skews()
        homes = [self.cids[0], self.cids[1], self.cids[-1], self.cids[1 % len(self.cids)]]
        self.wallets = {}
        for name, home in zip(["alice", "bob", "carol", "dave"], homes):
            self.wallets[name] = self._wallet(name, home)
        self.mallory = self._wallet("mallory", self.cids[0], honest=False)
        self.assets: dict = {}  # asset id -> supply (honest assets only)
        for name, w in self.wallets.items():
            a = w.issue(name.upper(), 1000)
            self.assets[a] = 1000
        self.mal_asset = self.mallory.issue("MAL", 64)
        self.mal_coins = 8
        # split mallory's coin into small parcels to double-spend later (no faults yet)
        self._safe("setup", self._split_mallory)
        self.log(f"setup: sizes={cfg.sizes} kinds={[w['kind'] for w in c.witnesses]} "
                 f"committee={bool(self.committees)} byz={len(self.byz_idx)}")
        for m in self.modes:
            m.setup()

    def _register_pk(self, i: int) -> None:
        w = self.c.witnesses[i]
        with open(w["key"]) as f:
            pk = json.load(f)["pk"]
        w["pk"] = pk
        self.c._ensure_proxies(i)
        self.obs.pk_of[self.c.proxies[i].name] = pk
        if i in self.c.probes:
            self.obs.pk_of[self.c.probes[i].name] = pk
        if i in self.c.admin_proxies:
            self.obs.pk_of[self.c.admin_proxies[i].name] = pk

    def _honest_witnesses(self, cid=None) -> list:
        return [i for i, w in enumerate(self.c.witnesses)
                if w.get("role") not in ("standby", "desk", "auditor") and i not in self.byz_idx
                and (cid is None or w["cid"] == cid)]

    def _wallet(self, name: str, home: str, honest: bool = True) -> Wallet:
        network_type = ReleaseTraceNetwork if honest else RemoteNetwork
        net = network_type(dict(self.directory), committees=dict(self.committees), timeout=self.cfg.client_timeout,
                           **self._tls_kw())
        w = Wallet(name, net, home, pledge_ttl=self.cfg.pledge_ttl, max_skew=self.cfg.max_skew,
                   deep_threshold=self.cfg.deep_threshold if honest else None)
        self.wallet_locks[name] = threading.Lock()
        if getattr(self.cfg, "evidence_required", False) and not getattr(self.cfg, "evidence_charter", False):
            w.evidence_required |= set(self.directory)
        if honest:
            def pledged(_wallet):
                for sigil, (gen, tid, _expires) in _wallet.pledged.items():
                    for released in self.released:
                        if (released.sigil, released.gen, released.tid) == (sigil, gen, tid) \
                                and released.reauthorised_order is None:
                            released.reauthorised_order = self.obs.mark()
                            released.reauthorised_clock = int(_wallet.clock())

            w.on_pledge = pledged
            real = w.unpledge_if_unbound

            def unpledge(sigil, _real=real, _w=w):
                pledge = _w.pledged.get(sigil)
                # A vote racing with the STATUS sweep must remain suspect if the
                # sweep nevertheless releases the pledge.
                began = self.obs.mark()
                began_clock = int(_w.clock())
                with net.capture_status(sigil, pledge) as sweep:
                    ok = _real(sigil)
                ended = self.obs.mark()
                ended_clock = int(_w.clock())
                if ok and pledge is not None:
                    home = self._home_of(_w, sigil)
                    cur = _w.network.registry.latest(home) if home else None
                    sweep.update(wallet=name, home=home, charter_hash=charter_hash(cur) if cur else None)
                    if cur:
                        expected = {"member": set(cur["witnesses"]),
                                    "standby": set((cur.get("successor") or {}).get("committee", ()))}
                        sweep["roster_sizes"] = {role: len(keys) for role, keys in expected.items()}
                        for reply in sweep["replies"]:
                            reply["in_release_roster"] = reply["client_pk"] in expected[reply["role"]]
                    self.released.append(invariants.ReleasedPledge(
                        sigil, pledge[0], pledge[1], cur["version"] if cur else 0,
                        began, ended, began_clock, ended_clock, _w.max_skew, expires=pledge[2],
                        status_sweep=sweep))
                    self.faults["pledges-released"] += 1
                    hook = getattr(_w, "_chaos_on_release", None)
                    if hook is not None:
                        hook(sigil)
                return ok

            w.unpledge_if_unbound = unpledge
        return w

    @staticmethod
    def _home_of(w: Wallet, sigil: str):
        h = next((h for h in w.holdings.values() if h["sigil"] == sigil), None)
        return h["parcel"]["home"] if h else None

    def _split_mallory(self) -> None:
        m = self.mallory
        outs = []
        for _ in range(self.mal_coins):
            a = m.address()
            outs.append(model.parcel(a["home"], self.mal_asset, 64 // self.mal_coins, a["lock"], a["salt"]))
        refs, _ = m.select(self.mal_asset, 64)
        for attempt in range(5):
            try:
                m.transact(refs, outs)
                return
            except SealFailed as e:
                self.log(f"mallory split failed: {e}")
                time.sleep(1)
        self.notes.append("mallory split never sealed")

    def _initial_skews(self) -> None:
        cfg, c = self.cfg, self.c
        if self.skew_so is None:
            return
        for i in self._honest_witnesses():
            if cfg.skew in ("within", "beyond_f", "beyond_q"):
                c.set_skew(i, self.rng.randint(-(cfg.max_skew - 1), cfg.pledge_ttl // 2))
        if cfg.skew == "beyond_f":
            for cid in self.cids:
                budget = faults(len(self.c.indices(cid))) - len([i for i in self.byz_idx if c.witnesses[i]["cid"] == cid])
                for i in self.rng.sample(self._honest_witnesses(cid), max(0, budget)):
                    c.set_skew(i, -self.rng.randint(cfg.max_skew + 2, 4 * cfg.max_skew))
                    self.faulty_clock.add(i)
        if cfg.skew == "beyond_q":
            for i in self._honest_witnesses(self.cids[0]):
                c.set_skew(i, -(cfg.pledge_ttl + 4 * cfg.max_skew + 6))
                self.faulty_clock.add(i)

    # ------------------------------------------------------------ helpers

    def _locked(self, *names):
        class _L:
            def __init__(s, locks_):
                s.locks = locks_

            def __enter__(s):
                for lk in s.locks:
                    lk.acquire()

            def __exit__(s, *a):
                for lk in reversed(s.locks):
                    lk.release()
        return _L([self.wallet_locks[n] for n in sorted(set(names))])

    def _holding_asset(self, w: Wallet):
        assets = Counter()
        for h in w.holdings.values():
            p = h["parcel"]
            if p["lock"]["op"] == "sig" and h["sigil"] not in w.pledged and p["asset"] in self.assets:
                assets[p["asset"]] += p["amount"]
        return assets

    def _deliver(self, payer: Wallet, payee: Wallet, tid: str, refs: list) -> bool:
        try:
            try:
                payee.receive(self.kept.get(tid) or payer.dossier.ancestry([tid]), refs)
            except InvalidDossier as e:
                if "deep confirmation failed" not in str(e):
                    raise
                # Only the payer holds the death proofs of coins it aborted: show them again.
                self.ops["releases-represented"] += payer.represent_releases([tid])
                # A coin of this history may have been aborted by an earlier payer (a payment passed
                # on): only that wallet holds the proof, and ``represent_releases`` reads (never
                # writes) the wallet, against the dossier the payee refused.
                history = self.kept.get(tid) or payer.dossier.ancestry([tid])
                for other in list(self.wallets.values()):
                    if other is not payer and other.aborted:
                        self.ops["releases-represented-by-earlier-payer"] += other.represent_releases([tid], history)
                payee.receive(self.kept.get(tid) or payer.dossier.ancestry([tid]), refs)
            return True
        except (TypeError, KeyError, AttributeError, IndexError) as e:
            self.anomaly("receive", e)
            self.undelivered.append((payer.name, payee.name, tid, refs))
            return False
        except InvalidDossier as e:
            if "already used" in str(e):
                return True
            self.undelivered.append((payer.name, payee.name, tid, refs))
            self.ops["receive-deferred"] += 1
            self.why_undelivered[tid] = f"InvalidDossier: {e}"[:300]
            return False
        except Rejected as e:
            self.undelivered.append((payer.name, payee.name, tid, refs))
            self.why_undelivered[tid] = f"Rejected: {e}"[:300]
            self.ops["receive-deferred"] += 1
            return False

    def _transact(self, payer: Wallet, refs: list, outputs: list, payee: Wallet | None):
        for m in self.modes:
            m.before_spend(payer)
        header, body, tid = payer.prepare(refs, outputs)
        if payee is not None:
            self.payee_of[tid] = (payer.name, payee.name, [model.ref(tid, 0)])
        unlocks = payer.authorise(header, body)
        try:
            payer.seal(header, body, unlocks)
        except SealFailed:
            for s, _g in header["inputs"]:
                payer.unpledge_if_unbound(s)
            raise
        payer.finalise(header, body, unlocks)
        return tid

    # ------------------------------------------------------------ operations

    def op_pay(self, r: random.Random) -> str:
        names = list(self.wallets)
        a, b = r.sample(names, 2)
        payer, payee = self.wallets[a], self.wallets[b]
        with self._locked(a, b):
            payer.release_expired_pledges()
            self._deliver_completed(payer)
            assets = self._holding_asset(payer)
            if not assets:
                return "no-funds"
            asset = r.choice(sorted(assets))
            amount = r.randint(1, max(1, min(assets[asset], 60)))
            home = r.choice(self.cids + [payee.home] * 2)
            addr = payee.address(home)
            refs, outputs = payer.payment_outputs(asset, amount, addr)
            tid = self._transact(payer, refs, outputs, payee)
            self._deliver(payer, payee, tid, [model.ref(tid, 0)])
            return "ok"

    def op_swap(self, r: random.Random) -> str:
        names = [n for n in self.wallets]
        a_name, b_name = r.sample(names, 2)
        a, b = self.wallets[a_name], self.wallets[b_name]
        with self._locked(a_name, b_name):
            for w in (a, b):
                w.release_expired_pledges()
                self._deliver_completed(w)
            aa, ba = self._holding_asset(a), self._holding_asset(b)
            if not aa or not ba:
                return "no-funds"
            x, y = r.choice(sorted(aa)), r.choice(sorted(ba))
            ax, by = r.randint(1, min(aa[x], 30)), r.randint(1, min(ba[y], 30))
            for m in self.modes:
                m.before_spend(a)
                m.before_spend(b)
            header, body, terms = propose_swap(a, x, ax, b, y, by)
            tid = model.transition_id(header)
            self.swaps.append((a_name, b_name, header, body, tid))
            for party, key in ((a, "a"), (b, "b")):
                if not _pays(body, *terms[key]):
                    raise Anomaly("swap does not pay")
            unlocks = {**a.authorise(header, body), **b.authorise(header, body)}
            kills = (a.kill_switches | b.kill_switches) & {s for s, _ in header["inputs"]}
            a.seal(header, body, unlocks, only={s for s, _ in header["inputs"]} - kills)
            unlocks.update({**a.authorise(header, body, release_kill=True),
                            **b.authorise(header, body, release_kill=True)})
            a.seal(header, body, unlocks, only=kills)
            self._finish_swap(a, b, header, body, unlocks)
            return "ok"

    def _finish_swap(self, a: Wallet, b: Wallet, header, body, unlocks) -> None:
        tid = model.transition_id(header)
        b.dossier.merge(a.dossier.ancestry({r["tx"] for r in body["inputs"]}))
        for seal in a.dossier.seals.values():
            if seal["tid"] == tid:
                b.dossier.add_seal(seal)
        for party in (a, b):
            party.finalise(header, body, unlocks)
            party.verifier.verify_transition(party.dossier, tid)

    def op_settle(self, r: random.Random) -> str:
        name = r.choice(list(self.wallets))
        w = self.wallets[name]
        with self._locked(name):
            freed = w.release_expired_pledges()
            self._deliver_completed(w)
            return "freed" if freed else "nothing"

    def _deliver_completed(self, payer: Wallet) -> None:
        """Transitions a retry completed (``Wallet.completed``) go to their payees at settle time."""
        while payer.completed:
            tid = payer.completed.pop()
            if tid in self.payee_of:
                _, pname, refs = self.payee_of[tid]
                self.undelivered.append((payer.name, pname, tid, refs))

    def op_mallory(self, r: random.Random) -> str:
        m = self.mallory
        with self._locked("mallory"):
            coins = [h for h in m.holdings.values() if h["parcel"]["asset"] == self.mal_asset]
            if not coins:
                return "no-coins"
            h = r.choice(coins)
            net = m.network
            reqs, hdrs = [], []
            for k in range(2):
                a = m.address()
                out = [model.parcel(a["home"], self.mal_asset, h["parcel"]["amount"], a["lock"], a["salt"])]
                header, body, tid = m.prepare([h["ref"]], out, memo=f"mallory-{k}-{r.random()}")
                exp = int(time.time()) + self.cfg.pledge_ttl
                u = locks.empty_unlock(exp)
                for pk in locks.keys_in(h["parcel"]["lock"]) & set(m.keys):
                    u["sigs"][pk] = locks.sign_unlock(m.keys[pk], h["sigil"], tid, exp)
                p = h["parcel"]
                req = {"sigil": h["sigil"], "header": header, "home": p["home"], "lock": p["lock"],
                       "salt": p["salt"], "unlock": u}
                acks = mirror_acks(net, req)
                if acks:
                    req = dict(req, mirror=acks)
                reqs.append(req)
                hdrs.append((header, body, {h["sigil"]: u}, tid))
            ws = net.witnesses(h["parcel"]["home"])
            if not ws:   # no member answered (a partition, a loaded machine): nothing to race
                return "no-witnesses"
            byz_pks = {self.c.witnesses[i]["pk"] for i in self.byz_idx}
            if r.random() < self.cfg.mallory_targeted:
                honest = [w for w in ws if w.pk not in byz_pks]
                r.shuffle(honest)
                half = len(honest) // 2
                plan = [(w, 0) for w in honest[:half]] + [(w, 1) for w in honest[half:]]
                plan += [(w, k) for w in ws if w.pk in byz_pks for k in (0, 1)]
            else:
                plan = [(w, r.randrange(2)) for w in ws] + [(r.choice(ws), r.randrange(2)) for _ in range(2)]
            r.shuffle(plan)
            votes = defaultdict(dict)

            def go(item):
                w, k = item
                try:
                    v = w.spend(reqs[k])
                except Rejected:
                    return
                if isinstance(v, dict) and v.get("tid") == hdrs[k][3]:
                    votes[k][v.get("witness")] = v

            with ThreadPoolExecutor(4) as ex:
                list(ex.map(go, plan))
            sealed = []
            for k in (0, 1):
                vs = list(votes[k].values())
                if vs:
                    seal = model.seal_from_votes(vs)
                    from sigil.proofs import verify_seal
                    if verify_seal(seal, net.registry):
                        sealed.append((k, seal))
            if len(sealed) == 2:
                self.log("mallory sealed BOTH transitions")
            for k, seal in sealed[:1]:
                header, body, unlocks, tid = hdrs[k]
                m.dossier.add_seal(seal)
                m.finalise(header, body, unlocks)
            if not sealed:
                m.holdings.pop(model.parcel_id(h["ref"]), None)
            return f"sealed-{len(sealed)}"

    def op_delayed_expiry(self, r: random.Random) -> str:
        names = [n for n in self.wallets]
        a, b, c2 = r.sample(names, 3)
        return self.delayed_expiry(a, b, c2, r)

    def delayed_expiry(self, a: str, b: str, c2: str, r: random.Random) -> str:
        """SPEC §4 rule 3: ``a``'s payment to ``b`` is held in flight past its expiry; ``a``
        releases the pledge and pays ``c2`` instead; the held requests reach the witnesses
        right after the release, before the new payment."""
        payer, p1, p2 = self.wallets[a], self.wallets[b], self.wallets[c2]
        with self._locked(a, b, c2):
            payer.release_expired_pledges()
            assets = self._holding_asset(payer)
            if not assets:
                return "no-funds"
            asset = r.choice(sorted(assets))
            amount = r.randint(1, min(assets[asset], 20))
            refs, outputs = payer.payment_outputs(asset, amount, p1.address())
            sigils = {model.sigil_of(payer.dossier.output(x)) for x in refs}
            homes = {payer.dossier.output(x)["home"] for x in refs}
            proxies = [p for i, p in list(self.c.proxies.items())    # (a rotation may be adding members)
                       if self.c.witnesses[i]["cid"] in homes and self.c.witnesses[i].get("role") != "standby"]

            def mine(method, body_bytes, _s=sigils):
                try:
                    return method == "spend" and json.loads(body_bytes)["request"]["sigil"] in _s
                except (ValueError, KeyError, TypeError):
                    return False

            for p in proxies:
                p.hold_filter = mine
            try:
                try:
                    self._transact(payer, refs, outputs, p1)
                    return "not-held"   # e.g. the home rotated away from these proxies meanwhile
                except SealFailed:
                    pass
            finally:
                for p in proxies:
                    p.hold_filter = None
            held = sum(len(p.held) for p in proxies)
            self.faults["held-for-expiry"] += held

            def on_release(sigil, _p=proxies, _s=sigils):
                if sigil in _s:
                    n = sum(p.deliver_held(lambda m_, b_: mine(m_, b_)) for p in _p)
                    self.faults["delivered-after-expiry"] += n

            payer._chaos_on_release = on_release
            try:
                time.sleep(self.cfg.pledge_ttl + self.cfg.max_skew + 1.5)
                assets = self._holding_asset(payer)
                payer.release_expired_pledges()
                assets = self._holding_asset(payer)
                if asset not in assets:
                    return "still-pledged"
                refs2, outputs2 = payer.payment_outputs(asset, min(amount, assets[asset]), p2.address())
                tid = self._transact(payer, refs2, outputs2, p2)
                self._deliver(payer, p2, tid, [model.ref(tid, 0)])
                return "ok"
            finally:
                payer._chaos_on_release = None
                for p in proxies:
                    p.deliver_held(lambda m_, b_: mine(m_, b_))

    # ------------------------------------------------------------ operator

    def _gossip_registry(self, publishing_cid: str | None = None) -> None:
        """What an operator does after a rotation: every process learns the chains in the
        registry file (gossip state is not persisted, so a process restarted between the
        install and the registry update would otherwise not know its own version)."""
        with open(self.c.registry) as f:
            chains = json.load(f)
        if publishing_cid is not None:
            tip = chains[publishing_cid][-1]["body"]
            # Mark the post-install registry broadcast before its first send.
            # Installation can already have sent the signed tip to successor witnesses.
            self.obs.record_registry_broadcast(publishing_cid, tip["version"], charter_hash(tip))
        for i in range(len(self.c.witnesses)):
            if i in self.c.retired or not self.c.alive(i):
                continue
            try:
                RemoteWitness(self.c.real_url(i), 5, **self._tls_kw()).gossip({"charters": chains})
            except Rejected:
                pass

    def _publish(self, cid: str, urls: list, committee: list) -> None:
        self._gossip_registry(publishing_cid=cid)
        with self.dir_lock:
            self.directory[cid] = list(urls)
            if committee:
                self.committees[cid] = list(committee)
            else:
                self.committees.pop(cid, None)
        for name, w in list(self.wallets.items()) + [("mallory", self.mallory)]:
            with self._locked(name):
                net = w.network
                net.urls[cid] = list(urls)
                net.committees[cid] = list(committee or [])
                net._clients.clear()
                net._standbys.clear()
                net.refresh_charters(cid)

    def _start_new(self, idx: list) -> list:
        for i in idx:
            self._register_pk(i)
        for i in idx:
            self.c.start(i)
        for i in idx:
            self.c.wait_ready(i)
        with self.c.lock:
            for i in idx:
                self.c.witnesses[i]["pending"] = False
        return [self.c.url(i) for i in idx]

    def op_rotate(self, r: random.Random) -> str:
        with self.op_lock:
            plain = [cid for cid in self.cids if cid not in self.committees and cid not in self.no_rotate]
            if not plain:
                return "no-target"
            cid = r.choice(plain)
            n = len(self.c.indices(cid))
            new_idx = self.c.add_members(cid, self._kinds(r.choice([4, n])))
            new_urls = self._start_new(new_idx)
            old_idx = [i for i in range(len(self.c.witnesses)) if self.c.witnesses[i]["cid"] == cid
                       and self.c.url(i) in self.directory[cid]]
            if self.cfg.hooks:
                for i in r.sample(old_idx, min(len(old_idx), r.randint(0, 2))):
                    self._arm(i, "freeze", r)
                for i in r.sample(new_idx, r.randint(0, 2)):
                    self._arm(i, "adopt", r)
            # A partition can hide every old member during the operator's first
            # charter fetch. The cluster's local registry is already verified;
            # retain that chain so rotation can retry after a transient outage.
            with open(self.c.registry) as f:
                chain = json.load(f)[cid]
            registry = Registry()
            registry.add_chain(cid, chain)
            net = RemoteNetwork({cid: list(self.directory[cid])}, timeout=self.cfg.client_timeout + 2,
                                registry=registry, **self.c.net_kwargs())
            for attempt in range(12):
                try:
                    v = net.rotate(cid, new_urls, TOKEN)
                    break
                except RotationIncomplete as e:
                    self.faults["rotation-incomplete"] += 1
                    try:
                        v = self._finish_rotation(net, cid, e)
                        break
                    except (RuntimeError, Rejected) as err:
                        self.log(f"rotation completion deferred: {err}")
                        self.deferred_rotations.append((cid, new_urls, net, e))
                        return "deferred"
                except (RuntimeError, Rejected) as e:
                    self.log(f"rotation attempt {attempt}: {e}")
                    self.faults["rotation-retry"] += 1
                    self._restart_down(old_idx + new_idx)
                    time.sleep(1)
            else:
                self.deferred_rotations.append((cid, new_urls, net, None))
                return "deferred"
            chain = net.registry.chain(cid)
            self.c.write_chain(cid, chain)
            self._publish(cid, new_urls, [])
            self.log(f"rotated {cid[:8]} to v{v} ({[self.c.witnesses[i]['kind'] for i in new_idx]})")
            return "ok"

    def _complete_deferred_rotations(self) -> None:
        """Finish a frozen or partly installed handover after all faults are cleared.

        Reuse the original ``RemoteNetwork``: it remembers the exact checkpoint and
        successor body signed before a pre-quorum failure. An installed charter uses
        its original ``RotationIncomplete`` checkpoint for late ADOPT calls.
        """
        for cid, new_urls, net, incomplete in self.deferred_rotations:
            for attempt in range(3):
                try:
                    if incomplete is None:
                        try:
                            version = net.rotate(cid, new_urls, TOKEN)
                        except RotationIncomplete as e:
                            self.faults["rotation-incomplete"] += 1
                            incomplete = e
                            version = self._finish_rotation(net, cid, e)
                    else:
                        version = self._finish_rotation(net, cid, incomplete)
                    break
                except (RuntimeError, Rejected) as e:
                    self.log(f"deferred rotation attempt {attempt}: {e}")
                    self._restart_down(range(len(self.c.witnesses)))
            else:
                self.liveness.append({"kind": "rotation-unfinished", "constellation": cid,
                                      "new_members": new_urls})
                continue
            chain = net.registry.chain(cid)
            self.c.write_chain(cid, chain)
            self._publish(cid, new_urls, [])
            self.log(f"completed deferred rotation of {cid[:8]} to v{version}")
            self.faults["rotation-recovered"] += 1
        self.deferred_rotations.clear()

    def _finish_rotation(self, net, cid: str, incomplete: RotationIncomplete) -> int:
        chain = net.registry.chain(cid)
        nxt = chain[-1]["body"]
        # A checkpointed charter rejects FREEZE and ADOPT retries without the same set.
        pending, checkpoint = incomplete.pending, getattr(incomplete, "checkpoint", None)
        for attempt in range(20):
            snaps, still = [], []
            for url in self.directory[cid]:
                try:
                    sig, snap = RemoteWitness(url, 5, admin_token=TOKEN, **self._tls_kw(url, True)).freeze(nxt, checkpoint)
                except Rejected:
                    continue
                snaps.append(snap)
            for url in pending:
                try:
                    RemoteWitness(url, 5, **self._tls_kw()).gossip({"charters": {cid: chain}})
                    w = RemoteWitness(url, 5, admin_token=TOKEN, **self._tls_kw(url, True))
                    if w.cid is None:
                        w.adopt(cid, nxt["version"], snaps, checkpoint)
                except Rejected:
                    still.append(url)
            if not still:
                return nxt["version"]
            pending = still
            self._restart_down(range(len(self.c.witnesses)))
            time.sleep(1)
        raise RuntimeError("rotation never completed")

    def op_succession(self, r: random.Random) -> str:
        cid = self.cids[0]
        if cid not in self.committees:
            return "no-committee"
        with self.op_lock:
            home = [i for i in range(len(self.c.witnesses)) if self.c.witnesses[i]["cid"] == cid
                    and self.c.witnesses[i].get("role") != "standby" and self.c.url(i) in self.directory[cid]]
            # The home keeps serving wallets; only the standby members stop hearing it.
            for i in home:
                self.c.probes[i].faults.partition = r.choice(["refuse", "blackhole"])
            self.faults["probe-partition-past-dead-man"] += 1
            new_idx = self.c.add_members(cid, self._kinds(4))
            new_urls = self._start_new(new_idx)
            members = [self.c.probe_url(i) for i in new_idx]
            nk = self.c.add_standbys(cid, self._kinds(4))
            for i in nk:
                self.c.witnesses[i]["args"] += ["--members", *members, "--probe-every", str(self.cfg.probe_every)]
            new_k = self._start_new(nk)
            if self.cfg.hooks:
                for i in r.sample([j for j in self.c.indices(cid, role="standby") if j not in nk], r.randint(0, 2)):
                    self._arm(i, "succeed", r)
                for i in r.sample(nk, r.randint(0, 1)):
                    self._arm(i, "standby", r)
                for i in r.sample(new_idx, r.randint(0, 1)):
                    self._arm(i, "adopt", r)
            time.sleep(self.cfg.dead_man + 1.5)
            # As op_rotate: a partition can hide every home member during the operator's first charter
            # fetch ("unknown constellation"); the cluster's registry file already holds the verified chain.
            with open(self.c.registry) as f:
                local = json.load(f)[cid]
            registry = Registry()
            registry.add_chain(cid, local)
            net = RemoteNetwork({cid: list(self.directory[cid])}, committees={cid: list(self.committees[cid])},
                                timeout=self.cfg.client_timeout + 2, registry=registry, **self.c.net_kwargs())
            v, keep = None, False
            try:
                for attempt in range(15):
                    try:
                        v = net.succeed(cid, new_urls, TOKEN, committee_urls=new_k, dead_man=self.cfg.dead_man)
                        break
                    except RotationIncomplete as e:
                        self.faults["succession-incomplete"] += 1
                        v = self._finish_succession(net, cid, e)
                        break
                    except (RuntimeError, Rejected) as e:
                        self.log(f"succession attempt {attempt}: {e}")
                        self._restart_down(range(len(self.c.witnesses)))
                        time.sleep(1)
                if v is None:
                    states = self._standby_states(cid)
                    if any(s is not False for s in states):
                        # A member may have signed (and fenced for) this successor: the home can no longer
                        # collect an ack quorum (test_chaos.Findings). The only way out is to complete this
                        # very successor cooperatively: rotate to the same members and committee.
                        self.log("succession failed with fenced or unreachable standby members; "
                                 "completing it by rotation")
                        if any(states):
                            self.faults["failed-succession-fenced"] += 1
                        v = self._recover_fenced_succession(net, cid, new_urls, new_k)
                        if v is not None:
                            self.faults["failed-succession-recovered"] += 1
                        else:
                            # SPEC §5.5: a successor body some member signed must be completed, never
                            # abandoned. Keep its new members; finish it once the faults have healed.
                            self.deferred_successions.append((cid, new_urls, new_k, net, new_idx + nk))
                            keep = True
                            return "deferred"
                if v is None:
                    return "failed"
                chain = net.registry.chain(cid)
                self.c.write_chain(cid, chain)
                self._publish(cid, new_urls, new_k)
                self.log(f"succession of {cid[:8]} to v{v}")
                return "ok"
            finally:
                for i in home:
                    self.c.probes[i].faults.partition = None
                if v is None and not keep:
                    # No member signed anything (every standby member answered, none fenced): the new
                    # processes belong to no constellation. Retire them before anything can revive them.
                    self._retire(new_idx + nk)

    def _standby_states(self, cid: str) -> list:
        """Per standby member of ``cid``: True if fenced, False if it answered and is not, None if unknown."""
        out = []
        for u in self.committees[cid]:
            try:
                out.append(bool(RemoteStandby(u, 5, **self._tls_kw()).info().get("fenced")))
            except Rejected:
                out.append(None)
        return out

    def _retire(self, idx) -> None:
        """Take processes out of the cluster for good. Marked first, and ``ChaosCluster.restart`` refuses a
        retired index under the cluster lock, so no timer, disk-full episode or heal can revive one in between."""
        idx = list(idx)
        with self.c.lock:
            self.c.retired.update(idx)
            for i in idx:
                self.c.kill(i)

    def _complete_deferred_successions(self) -> None:
        """Finish a succession some standby member signed, once the faults are cleared (SPEC §5.5).

        Abandoned only if every standby member answers and none is fenced; a successor that cannot be
        completed is a liveness finding (the home can never vote again)."""
        for cid, new_urls, new_k, net, idx in self.deferred_successions:
            v = None
            for _ in range(4):
                if all(s is False for s in self._standby_states(cid)):
                    break
                v = self._recover_fenced_succession(net, cid, new_urls, new_k)
                if v is not None:
                    break
                self._restart_down(range(len(self.c.witnesses)))
            if v is None:
                if all(s is False for s in self._standby_states(cid)):
                    self.log(f"deferred succession of {cid[:8]}: no member signed it, abandoned")
                    self._retire(idx)
                else:
                    self.liveness.append({"kind": "succession-unfinished", "constellation": cid,
                                          "new_members": new_urls, "standby_states": self._standby_states(cid)})
                continue
            self.c.write_chain(cid, net.registry.chain(cid))
            self._publish(cid, new_urls, new_k)
            self.log(f"completed deferred succession of {cid[:8]} to v{v}")
            self.faults["failed-succession-recovered"] += 1
        self.deferred_successions.clear()

    def _recover_fenced_succession(self, net, cid: str, new_urls: list, new_k: list) -> int | None:
        # A standalone SUCCEED can only carry the current checkpoint. A standby that
        # signed it is fenced for that exact charter, so a cooperative recovery must
        # not add settled entries to the checkpoint as an ordinary rotation would.
        for attempt in range(10):
            try:
                return net.rotate(cid, new_urls, TOKEN, committee_urls=new_k,
                                  dead_man=self.cfg.dead_man, compact=False)
            except RotationIncomplete as e:
                return self._finish_succession(net, cid, e)
            except (RuntimeError, Rejected) as e:
                self.log(f"recovery rotation attempt {attempt}: {e}")
                self._restart_down(range(len(self.c.witnesses)))
                time.sleep(1)
        return None

    def _finish_succession(self, net, cid: str, incomplete: RotationIncomplete) -> int:
        chain = net.registry.chain(cid)
        nxt = chain[-1]["body"]
        pending, checkpoint = incomplete.pending, getattr(incomplete, "checkpoint", None)
        for attempt in range(20):
            snaps, still = [], []
            for url in self.committees[cid]:
                try:
                    sig, snap = RemoteStandby(url, 5, admin_token=TOKEN, **self._tls_kw(url, True)).succeed(nxt, checkpoint=checkpoint)
                except Rejected:
                    continue
                snaps.append(snap)
            for url in self.directory[cid]:   # a cooperative completion also hands over the members' evidence
                try:
                    snaps.append(RemoteWitness(url, 5, admin_token=TOKEN, **self._tls_kw(url, True)).freeze(nxt, checkpoint)[1])
                except Rejected:
                    continue
            for url in pending:
                try:
                    RemoteWitness(url, 5, **self._tls_kw()).gossip({"charters": {cid: chain}})
                    info = RemoteStandby(url, 5, **self._tls_kw()).info()
                    if info.get("role") == "standby":
                        m = RemoteStandby(url, 5, admin_token=TOKEN, **self._tls_kw(url, True))
                        if m.version != nxt["version"]:
                            m.enter(cid, nxt["version"], snaps, checkpoint)
                    else:
                        w = RemoteWitness(url, 5, admin_token=TOKEN, **self._tls_kw(url, True))
                        if w.cid is None:
                            w.adopt(cid, nxt["version"], snaps, checkpoint)
                except Rejected:
                    still.append(url)
            if not still:
                return nxt["version"]
            pending = still
            self._restart_down(range(len(self.c.witnesses)))
            time.sleep(1)
        raise RuntimeError("succession never completed")

    # ------------------------------------------------------------ chaos

    def _crash(self, i: int, downtime: float) -> None:
        if i in self.c.retired:
            return
        self.c.kill(i)
        self.faults["sigkill"] += 1
        t = threading.Timer(downtime, self._restart_one, args=(i,))
        t.daemon = True
        self.restart_timers.append(t)
        t.start()

    def _restart_one(self, i: int) -> None:
        if self.stop.is_set() or i in self.c.retired:
            return
        if not self.c.restart(i):
            self.log(f"{self.c.witnesses[i]['name']} did not restart")
            self.faults["restart-failed"] += 1

    def _restart_down(self, idx) -> None:
        for i in idx:
            if i in self.c.retired or self.c.alive(i):
                continue
            if self.c.witnesses[i].get("pending"):
                continue
            self.c.restart(i)

    def _arm(self, i: int, method: str, r: random.Random) -> None:
        phase = r.choice(["before", "during", "during", "after"])
        delay = r.choice([0.0, 0.001, 0.003, 0.01, 0.03])
        downtime = r.uniform(0.2, 2.5)
        fired = []

        def hook(proxy, m, body):
            if m != method or fired:
                return None
            fired.append(1)
            self.faults[f"kill-{phase}-{method}"] += 1
            return (phase, delay, lambda: self._crash(i, downtime))

        self.c._ensure_proxies(i)
        self.c.proxies[i].kill_hook = hook
        if i in self.c.admin_proxies:   # TLS mode: the operator calls (freeze, adopt, succeed, standby) arrive here
            self.c.admin_proxies[i].kill_hook = hook

    def chaos_loop(self) -> None:
        cfg, c = self.cfg, self.c
        r = random.Random(cfg.seed * 7919 + 1)
        episodes: list = []   # (end time, undo)
        methods_w = ["spend", "spend", "status", "release", "heartbeat"]
        methods_k = ["mirror", "mirror", "note_release"]
        while not self.stop.is_set():
            time.sleep(r.uniform(0.15, 0.6) / max(cfg.chaos_rate, 0.01))
            now = time.monotonic()
            for e in [e for e in episodes if e[0] <= now]:
                episodes.remove(e)
                try:
                    e[1]()
                except Exception as ex:  # noqa: BLE001
                    self.log(f"undo failed: {ex!r}")
            for m in self.modes:
                try:
                    m.chaos_tick(now)
                except Exception as ex:  # noqa: BLE001 - a broken fault injector invalidates the run
                    self.anomaly(f"{m.name}-chaos", ex)
            with c.lock:
                procs = [i for i in range(len(c.witnesses))
                         if i not in c.retired and not c.witnesses[i].get("pending")
                         and c.witnesses[i].get("role") not in ("desk", "auditor")]   # a mode's own processes: the mode faults them
            if not procs:
                continue
            roll = r.random()
            i = r.choice(procs)
            standby = c.witnesses[i].get("role") == "standby"
            if roll < 0.12 and cfg.kills:
                if c.alive(i):
                    self._crash(i, r.uniform(0.1, 3.0))
            elif roll < 0.25 and cfg.hooks:
                self._arm(i, r.choice(methods_k if standby else methods_w), r)
            elif roll < 0.50 and cfg.net_faults:
                p = c.proxies[i]
                f = p.faults
                f.p_drop = r.choice([0, 0, 0.1, 0.3])
                f.p_lose_reply = r.choice([0, 0, 0.1, 0.3])
                f.p_delay = r.choice([0, 0.3, 0.6])
                f.delay = (0.01, r.choice([0.2, 1.0, cfg.client_timeout * 2]))
                f.p_dup = r.choice([0, 0, 0.2, 0.5])
                f.p_hold = r.choice([0, 0, 0, 0.1])
                self.faults["net-fault-episode"] += 1
                episodes.append((now + r.uniform(1, 6), f.clear))
            elif roll < 0.60 and cfg.partitions:
                cid = c.witnesses[i]["cid"]
                group = [j for j in procs if c.witnesses[j]["cid"] == cid]
                k = r.choice([1, 1, 2, max(1, len(group) // 2)])
                part = r.sample(group, min(k, len(group)))
                mode = r.choice(["refuse", "blackhole"])
                which = r.choice(["client", "client", "probe"])
                ps = [c.probes[j] if which == "probe" and j in c.probes else c.proxies[j] for j in part]
                for p in ps:
                    p.faults.partition = mode
                self.faults[f"partition-{which}"] += 1

                def heal(ps=ps):
                    for p in ps:
                        p.faults.partition = None
                episodes.append((now + r.uniform(0.5, cfg.dead_man * 1.8), heal))
            elif roll < 0.66:
                for p in c.all_proxies():
                    if p.held and r.random() < 0.5:   # the random holds; scenarios deliver their own
                        self.faults["held-delivered-late"] += p.deliver_held(pinned=False)
            elif roll < 0.72 and self.skew_so is not None and not standby and i not in self.byz_idx:
                if cfg.skew in ("within", "beyond_f"):
                    if i in self.faulty_clock:
                        c.set_skew(i, -r.randint(cfg.max_skew + 2, 4 * cfg.max_skew))
                    else:
                        c.set_skew(i, r.randint(-(cfg.max_skew - 1), cfg.pledge_ttl // 2))
                    self.faults["clock-skew-change"] += 1
            elif roll < 0.76 and cfg.disk and not standby and i not in self.byz_idx and i not in c.disk_full:
                how = c.fill_disk(i)
                if how:
                    self.faults[f"disk-full-{how}"] += 1
                    self.log(f"disk full ({how}) on {c.witnesses[i]['name']} pid {c.pid(i)}")

                    def free(i=i):
                        c.free_disk(i)
                        if not c.alive(i) and i not in c.down:
                            self.faults["died-on-full-disk"] += 1
                            c.down.add(i)
                        if not c.alive(i):
                            self._restart_one(i)
                    episodes.append((now + r.uniform(0.5, 4), free))
        for e in episodes:
            try:
                e[1]()
            except Exception:  # noqa: BLE001
                pass

    # ------------------------------------------------------------ workload

    def worker(self, k: int, plan: list) -> None:
        r = random.Random(self.cfg.seed * 104729 + k)
        for op in plan:
            if self.stop.is_set():
                return
            fn = getattr(self, "op_" + op, None) or self.extra_ops[op]
            try:
                outcome = fn(r)
                self.ops[f"{op}:{outcome}"] += 1
            except EXPECTED as e:
                self.ops[f"{op}:{type(e).__name__}"] += 1
                if op in ("rotate", "succession"):
                    tb = traceback.extract_tb(e.__traceback__)[-1]
                    self.log(f"{op} gave up: {e!r} at {os.path.basename(tb.filename)}:{tb.lineno}")
            except Exception as e:  # noqa: BLE001 - classified as an anomaly
                self.ops[f"{op}:anomaly"] += 1
                self.anomaly(op, e)

    def plan(self) -> list:
        cfg, r = self.cfg, random.Random(self.cfg.seed * 31337)
        weights = {"pay": 10, "swap": 2, "settle": 2, "mallory": 2 if cfg.mallory else 0}
        names = [k for k, v in weights.items() for _ in range(v)]
        ops = [r.choice(names) for _ in range(cfg.ops)]
        specials = ["delayed_expiry"] * cfg.delayed_expiry
        if cfg.rotation:
            specials.append("rotate")
        if cfg.succession and cfg.committee:
            specials.append("succession")
        for s in specials:
            ops.insert(r.randrange(len(ops) + 1), s)
        for m in self.modes:   # a mode's own operations, placed with the mode's own RNG
            for op, n in m.ops().items():
                for _ in range(n):
                    ops.insert(m.rng.randrange(len(ops) + 1), op)
        per = [[] for _ in range(max(1, cfg.workers))]
        for j, op in enumerate(ops):
            per[j % len(per)].append(op)
        return per

    def run(self) -> dict:
        try:
            self.setup()
            chaos = threading.Thread(target=self._run_chaos, daemon=True)
            chaos.start()
            plans = self.plan()
            ts = [threading.Thread(target=self.worker, args=(k, p), daemon=True) for k, p in enumerate(plans)]
            for t in ts:
                t.start()
            for t in ts:
                t.join()
            self.stop.set()
            chaos.join()
            self.heal()
            self.settle()
            self.check()
        except Exception as e:  # noqa: BLE001
            self.anomaly("harness", e)
        finally:
            self.stop.set()
            self.finish()
        return self.result

    def _run_chaos(self) -> None:
        try:
            self.chaos_loop()
        except Exception as e:  # noqa: BLE001 - a dead fault injector invalidates the run
            self.anomaly("chaos", e)
            self.stop.set()

    # ------------------------------------------------------------ heal / settle

    def heal(self) -> None:
        c = self.c
        for t in self.restart_timers:
            t.cancel()
        for m in self.modes:
            m.heal_begin()
        for p in c.all_proxies():
            p.faults.clear()
            p.kill_hook = None
        for i in list(c.disk_full):
            c.free_disk(i)
        for i, w in enumerate(c.witnesses):
            if w.get("tmpfs"):   # a store that outgrew its volume can never vote again: not a fault to heal
                st = os.statvfs(w["tmpfs"])
                free = st.f_bavail * st.f_frsize
                if free < STORE_VOLUME_MIN_FREE:
                    self.log(f"store volume of {w['name']} has {free} bytes free after the disk was freed")
                    self.liveness.append({"kind": "store-volume-exhausted", "process": w["name"], "free": free})
        for i, pid, lim in c.fsize_limited():
            self.log(f"LEAKED file size limit {lim} on {c.witnesses[i]['name']} pid {pid}")
            self.faults["fsize-limit-leaked"] += 1
            c.reset_fsize(i)
        for i in range(len(c.witnesses)):
            if i not in self.faulty_clock:
                c.set_skew(i, 0)
        own = c.crashed_on_its_own()
        if own:
            self.faults["exited-unkilled"] += len(own)
            self.log(f"processes that exited on their own: {[c.witnesses[i]['name'] for i in own]}")
        for i in range(len(c.witnesses)):
            if i in c.retired or c.alive(i):
                continue
            if not c.restart(i):
                self.liveness.append({"kind": "restart-failed", "process": c.witnesses[i]["name"]})
        n = sum(p.deliver_held() for p in c.all_proxies())
        self.faults["held-delivered-at-heal"] += n
        self._gossip_registry()
        self._complete_deferred_rotations()
        self._complete_deferred_successions()
        for m in self.modes:
            m.heal_end()
        self.log("healed")

    def settle(self) -> None:
        with ExitStack() as observers:
            for wallet in self.wallets.values():
                if hasattr(wallet, "seal"):
                    observers.enter_context(self.recovery_seals.observe_wallet(wallet, self.payee_of))
            deadline = self._settle_pledges()
            self._check_final_payments(deadline)   # observed too: a final payment that fails shows the re-seals it saw
        for m in self.modes:
            m.settle(deadline)

    # -- the second, patient window (gaveup.py)

    def extra_time(self) -> float:
        """Make every wallet's client patient (the faults are over, the machine may be slow) and give the budget
        of the second window in seconds."""
        for w in list(getattr(self, "wallets", {}).values()):
            net = getattr(w, "network", None)
            if net is not None and getattr(net, "timeout", None) is not None:
                net.timeout = max(net.timeout, gaveup.PATIENT_TIMEOUT)
                for cache in ("_clients", "_standbys"):
                    getattr(net, cache, {}).clear()
        return self.cfg.settle_extra * gaveup.load_factor()

    def gave_up(self, would_be: str, began: float, **detail) -> None:
        """The harness's own time ran out, the second window finished the job."""
        entry = {"kind": gaveup.GAVE_UP, "would_be": would_be, "extra_seconds": round(time.monotonic() - began, 1),
                 **gaveup.machine_load(), **detail}
        self.liveness.append(entry)
        self.log(f"SETTLE GAVE UP: {would_be} only after {entry['extra_seconds']}s more "
                 f"(load {entry['loadavg']}, overloaded={entry['overloaded']})")

    def _excused_pledge(self, w, sigil: str, tid: str) -> bool:
        # An interrupted swap whose kill switches were already released can never be
        # finished or aborted by the wallet (test_chaos.Findings): known, reported apart.
        # The same root cause strands the transaction ``abort`` uses to spend a kill switch
        # elsewhere (``_pull_kill_switch``) when only some witnesses bound it.
        return any(t == tid for *_, t in self.swaps) or sigil in w.kill_switches

    def _outstanding(self) -> set:
        """What the settle phase would report now, the known classes of pledges left out."""
        out = {("pledge-unsettled", name, s, g, tid) for name, w in self.wallets.items()
               for s, (g, tid, _exp) in self._live_pledges(w).items() if not self._excused_pledge(w, s, tid)}
        return out | {("payment-undelivered", payer, payee, tid) for payer, payee, tid, _refs in self.undelivered}

    def _pledge_passes(self, deadline: float, patient: bool = False) -> int:
        """Passes over the wallets until nothing is busy or the time is up; returns how many. The second window
        (``patient``) stops as soon as only known classes are left, and makes ``MIN_EXTRA_PASSES`` passes at least."""
        passes = 0
        while time.monotonic() < deadline or (patient and passes < gaveup.MIN_EXTRA_PASSES):
            passes += 1
            busy = False
            for name, w in self.wallets.items():
                self._safe("settle", w.release_expired_pledges)
                self._deliver_completed(w)
                if self._live_pledges(w):
                    busy = True
            todo, self.undelivered = self.undelivered, []
            for payer, payee, tid, refs in todo:
                if not self._deliver(self.wallets[payer], self.wallets[payee], tid, refs):
                    busy = True
            self._safe("settle-swaps", self._settle_swaps)
            if not busy or (patient and not self._outstanding()):
                break
            for m in self.modes:
                m.settle_tick()
            time.sleep(1.0)
        return passes

    def _settle_pledges(self) -> float:
        deadline = time.monotonic() + self.cfg.liveness_bound
        # Undelivered payments first (the parcel is the payee's).
        passes = self._pledge_passes(deadline)
        late, extra = self._outstanding(), 0
        if late:
            began = time.monotonic()
            extra = self._pledge_passes(began + self.extra_time(), patient=True)
            for item in sorted(late - self._outstanding(), key=repr):
                self.gave_up(item[0], began, item=list(item[1:]), passes=passes, extra_passes=extra)
        settle = {"passes": passes, "extra_passes": extra, **gaveup.machine_load()}
        for name, w in self.wallets.items():
            for s, (g, tid, exp) in self._live_pledges(w).items():
                kind = "known:swap-unfinishable" if self._excused_pledge(w, s, tid) else "pledge-unsettled"
                self.liveness.append({"kind": kind, "wallet": name, "sigil": s, "gen": g, "tid": tid,
                                      **self._diagnose(w, s, g, tid),
                                      **({"settle": settle} if kind == "pledge-unsettled" else {})})
        for payer, payee, tid, refs in self.undelivered:
            self.liveness.append(self._undelivered_entry(payer, payee, tid))
        return deadline

    def _check_final_payments(self, deadline: float) -> None:
        # Every wallet with funds can pay again.
        names = list(self.wallets)
        for k, name in enumerate(names):
            w, to = self.wallets[name], self.wallets[names[(k + 1) % len(names)]]
            assets = self._holding_asset(w)
            if not assets:
                continue
            asset = sorted(assets)[0]
            ok, err = False, None
            errs: Counter = Counter()   # what the attempts said: the last alone ("insufficient funds") hides why
            mine = max(deadline, time.monotonic()) + 30
            attempts, began = 0, None
            while not ok:
                if time.monotonic() >= mine and (began is None or attempts >= gaveup.MIN_EXTRA_PASSES):
                    if began is not None:
                        break
                    began, attempts = time.monotonic(), 0      # the second window (gaveup.py)
                    mine = began + min(30.0, self.extra_time())
                attempts += 1
                try:
                    refs, outputs = w.payment_outputs(asset, 1, to.address())
                    tid = self._transact(w, refs, outputs, to)
                    # The wallet paid: that is what this checks. A delivery the payee refuses is its own entry
                    # (``payment-undelivered`` or its known class, ``_check_final_payments`` below) and must not
                    # make the wallet pay again until it has no funds left (seen: "insufficient funds" after
                    # refusals of every final payment).
                    self._deliver(w, to, tid, [model.ref(tid, 0)])
                    ok = True
                except EXPECTED as e:
                    err = repr(e)
                    errs[repr(e)[:90]] += 1
                    self._safe("final-payment", w.release_expired_pledges)
                    for m in self.modes:
                        m.settle_tick()
                    time.sleep(1)
                except Exception as e:  # noqa: BLE001
                    err = repr(e)
                    self.anomaly("final-payment", e)
                    self._safe("final-payment", w.release_expired_pledges)
                    time.sleep(1)
            if ok and began is not None:
                self.gave_up("final-payment-failed", began, wallet=name, attempts=attempts, attempt_errors=dict(errs))
            self.ops["final-payment:" + ("ok" if ok else "failed")] += 1
            if not ok and self._resurrected(w):
                self.liveness.append({"kind": "known:released-pledge-resurrected", "wallet": name, "error": err,
                                      "coins": self._resurrected(w)})
            elif not ok:
                self.liveness.append({"kind": "final-payment-failed", "wallet": name, "error": err,
                                      "attempt_errors": dict(errs),
                                      "holdings": self._holding_view(w),
                                      "pledges": [{"sigil": s, "gen": g, "tid": t, **self._diagnose(w, s, g, t)}
                                                  for s, (g, t, _e) in self._live_pledges(w).items()]})
        # deliveries of the final payments
        todo, self.undelivered = self.undelivered, []
        began = None
        for attempt in range(gaveup.MIN_EXTRA_PASSES):
            left = []
            for item in todo:
                payer, payee, tid, refs = item
                if not self._deliver(self.wallets[payer], self.wallets[payee], tid, refs):
                    left.append(item)
                elif began is not None:
                    self.gave_up("payment-undelivered", began, item=[payer, payee, tid], attempts=attempt + 1)
            todo, self.undelivered = left, []
            if not todo:
                break
            if began is None:
                began = time.monotonic()
                self.extra_time()
            time.sleep(1)
        for payer, payee, tid, _refs in todo:
            self.liveness.append(self._undelivered_entry(payer, payee, tid))

    def _undelivered_entry(self, payer: str, payee: str, tid: str) -> dict:
        """The liveness entry of a payment that could not be delivered: the documented residual of a seal
        whose quorum counted a since-convicted member has its own class (``classify_undelivered``)."""
        last_error, seals = self.why_undelivered.get(tid), self._seal_view(payer, payee, tid)
        faulty = {self.c.witnesses[i]["pk"][:6] for i in self.byz_idx if self.c.witnesses[i].get("pk")}
        return {"kind": classify_undelivered(last_error, seals, faulty), "payer": payer, "payee": payee, "tid": tid,
                "last_error": last_error, "registry": self._registry_view(payer, payee), "seals": seals}

    def _registry_view(self, *names: str) -> dict:
        """Charter-chain lengths per wallet against the operator's registry file (diagnosis)."""
        with open(self.c.registry) as f:
            ops = {cid[:8]: len(ch) for cid, ch in json.load(f).items()}
        return {"operator": ops, **{n: {cid[:8]: len(self.wallets[n].network.registry.chain(cid))
                                        for cid in self.wallets[n].network.registry.ids()} for n in names}}

    @staticmethod
    def _safe_status(w, sigil: str) -> bool:
        try:
            w.status(sigil)
            return True
        except Exception:  # noqa: BLE001
            return False

    def _holding_view(self, w: Wallet) -> list:
        """Per coin of ``w``: what each member of its home holds of the sigil (diagnosis of a refused spend)."""
        out = []
        for h in list(w.holdings.values()):
            said = []
            try:
                for m in w.network.all_witnesses(h["parcel"]["home"]):
                    try:
                        st = m.status(h["sigil"])
                        said.append([m.pk[:6], st.get("gen"), (st.get("tid") or "")[:8],
                                     sorted({(v["gen"], v["tid"][:8]) for v in st.get("votes", ())})])
                    except Exception as e:  # noqa: BLE001
                        said.append([m.pk[:6], repr(e)[:40]])
            except Exception as e:  # noqa: BLE001
                said.append(repr(e)[:60])
            out.append({"sigil": h["sigil"][:8], "gen": h["gen"], "pledged": (w.pledged.get(h["sigil"]) or ("",))[:2],
                        "aborted": h["sigil"] in w.aborted, "members": said})
        return out

    def _seal_view(self, payer: str, payee: str, tid: str) -> list:
        """Per seal of the payment's ancestry: how many votes the payee's policy counts (diagnosis)."""
        out = []
        pw, rw = self.wallets[payer], self.wallets[payee]
        reg, conv = rw.network.registry, rw.policy.convicted
        try:
            # What ``Wallet.receive`` verifies: the union, the payee's own entries winning.
            # What the harness delivered (``kept``): a stamp client prunes a spent payment's history from the wallet.
            sent = self.kept.get(tid) or pw.dossier.ancestry([tid])
            merged = Dossier().merge(rw.dossier).merge(sent)
            seals = [sl for k, sl in merged.seals.items() if k in sent.seals]
            ours = {k for k, sl in merged.seals.items() if sl is rw.dossier.seals.get(k)}
        except Exception as e:  # noqa: BLE001
            return [repr(e)]
        # The deep-confirmation view: what the home's current members say of every consumed input.
        try:
            anc = sent
            for t, tx in anc.transitions.items():
                for r, (sg, g) in zip(tx["body"]["inputs"], tx["header"]["inputs"]):
                    home = anc.output(r)["home"]
                    said = []
                    for w in rw.network.all_witnesses(home):
                        try:
                            st = w.status(sg)
                            said.append([w.pk[:6], st.get("gen"), (st.get("tid") or "")[:6], w.pk in
                                         set((rw.network.registry.latest(home) or {}).get("witnesses", ()))])
                        except Exception as e:  # noqa: BLE001
                            said.append([w.pk[:6], repr(e)[:50]])
                    ok = sum(1 for x in said if len(x) == 4 and x[1] == g and x[2] == t[:6] and x[3])
                    if ok <= faults(len(rw.network.registry.latest(home)["witnesses"])):
                        out.append({"deep": sg[:8], "tx": t[:8], "home": home[:8], "gen": g, "said": said,
                                    "confirmed": (sg, g, t) in rw._confirmed,
                                    "taken_over": rw.sealed_by_succeeded_version(anc, [t])})
        except Exception as e:  # noqa: BLE001
            out.append(repr(e))
        for seal in seals:
            votes = model.votes_of_seal(seal)
            ch = reg.charter(seal["constellation"], seal["version"])
            members = set(ch["witnesses"]) if ch else set()
            good = {v["witness"] for v in votes if v["witness"] in members and verify_vote(v)}
            row = {"payee_own": model.seal_key(seal["sigil"], seal["tid"]) in ours,
                   "cid": seal["constellation"][:8], "version": seal["version"], "votes": len(votes),
                   "valid_members": len(good), "convicted_among": len(good & set(conv)),
                   "members": len(members), "known_charter": ch is not None}
            if ch is not None and len(good - set(conv)) < quorum(len(members)):
                # Short of a quorum for the payee: what the home's current members hold of it.
                nows, silent = [], 0
                for w in rw.network.all_witnesses(seal["constellation"]):
                    try:  # one read per member: a Byzantine one may answer differently the second time
                        st = w.status(seal["sigil"])
                        nows.append([w.pk[:6], st.get("gen"), (st.get("tid") or "")[:8]])
                    except Exception:  # noqa: BLE001 - diagnosis only
                        silent += 1
                row["short"] = {"sigil": seal["sigil"][:8], "gen": seal["gen"], "tid": seal["tid"][:8],
                                "now": nows, "silent": silent, "quorum": quorum(len(members)),
                                "convicted": sorted(pk[:6] for pk in good & set(conv))}
            out.append(row)
        return out

    def _resurrected(self, w: Wallet) -> list:
        """Coins of ``w`` whose released pledge the home's current members are bound to again
        (the succession finding, test_chaos.Findings): known, reported apart."""
        out = []
        released = {(r.sigil, r.gen, r.tid) for r in self.released
                    if r.reauthorised_order is None}
        for h in w.holdings.values():
            for s, g, t in released:
                if s != h["sigil"] or h["gen"] != g or (w.pledged.get(s) or ())[:2] == (g, t):
                    continue
                for rw in w.network.all_witnesses(h["parcel"]["home"]):
                    try:
                        if rw.status(s).get("tid") == t:
                            out.append(s)
                            break
                    except Exception:  # noqa: BLE001
                        continue
        return sorted(set(out))

    @staticmethod
    def _live_pledges(w: Wallet) -> dict:
        """Pledges of parcels the wallet still holds. (``Wallet.finalise`` leaves the pledges of
        consumed inputs in ``pledged``; they are inert, since a consumed sigil is never reused.)"""
        held = {h["sigil"] for h in w.holdings.values()}
        return {s: p for s, p in w.pledged.items() if s in held}

    def _diagnose(self, w: Wallet, s: str, g: int, tid: str) -> dict:
        """Describe the wallet and STATUS replies without retrying or renewing the pledge."""
        h = next((h for h in w.holdings.values() if h["sigil"] == s), None)
        age = int(w.clock()) - w.pledged[s][2]
        out = {"held": h is not None, "pending": tid in w.pending,
               "swap": any(t == tid for *_, t in self.swaps), "payment": tid in self.payee_of,
               "kill_switch": s in w.kill_switches, "now_minus_expiry": age,
               "past_expiry_margin": age > w.max_skew}
        if out["payment"] and not out["swap"] and not out["kill_switch"]:
            out["recovery_seals"] = self.recovery_seals.report(w.name, tid)
        if tid in w.pending:
            out["settling"] = bool(w.pending[tid].get("settling"))
        if getattr(w, "stamps", None):   # a stamped home: a wallet without stamps for a member cannot get its vote
            out["stamps_left"] = {pk[:6]: len(v) for pk, v in w.stamps.items()}
        if h is not None:
            sts = []
            for rw in w.network.all_witnesses(h["parcel"]["home"]):
                try:
                    st = rw.status(s)
                    sts.append([rw.pk[:8], st.get("gen"), (st.get("tid") or "")[:8],
                                [(v["gen"], v["tid"][:8]) for v in st.get("votes", [])]])
                except Exception as e:  # noqa: BLE001
                    sts.append([rw.pk[:8], repr(e)[:80]])
            out["status"] = sts
            out["registry_versions"] = len(w.network.registry.chain(h["parcel"]["home"]))
            # STATUS does not name the candidates of a contested record (issue #85). The home's
            # standby members inherit the same evidence and list every binding in it; what this
            # wallet aborted or released itself says where a competing one came from.
            mirrored = []
            for m in w.network.committee(h["parcel"]["home"]):
                try:
                    mirrored.append([m.pk[:8], m.status(s)["bindings"]])
                except Exception as e:  # noqa: BLE001
                    mirrored.append([m.pk[:8], repr(e)[:80]])
            out["committee_bindings"] = mirrored
            last = w.aborted.get(s)
            out["aborted"] = [] if last is None else [[a["gen"], a["tid"]] for a in last.get("earlier", []) + [last]]
            out["released"] = [[r.gen, r.tid] for r in self.released if r.sigil == s]
        return out

    def _settle_swaps(self) -> None:
        """A swap interrupted after sealing: hand the seals to the party that lacks them."""
        for a_name, b_name, header, body, tid in self.swaps:
            a, b = self.wallets[a_name], self.wallets[b_name]
            done = [w for w in (a, b) if tid in w.dossier.transitions]
            if not done or len(done) == 2:
                continue
            src = done[0]
            dst = b if src is a else a
            if not any(model.parcel_id(r) in dst.holdings for r in body["inputs"]):
                continue
            dst.dossier.merge(src.dossier.ancestry([tid]))
            unlocks = src.dossier.transitions[tid]["unlocks"]
            dst.finalise(header, body, unlocks)
            for s, _g in header["inputs"]:
                dst.pledged.pop(s, None)
            self.ops["swap-handed-over"] += 1

    # ------------------------------------------------------------ checks

    def final_status(self) -> dict:
        sigils = set()
        for h in list(self.obs.headers.values()):
            for s, _g in h.get("inputs", []):
                sigils.add(s)
        for w in list(self.wallets.values()) + [self.mallory]:
            for tx in w.dossier.transitions.values():
                for s, _g in tx["header"]["inputs"]:
                    sigils.add(s)
        out = {}

        def sweep(i):
            name = self.c.proxies[i].name
            res = {}
            try:
                rw = RemoteWitness(self.c.real_url(i), 10, **self._tls_kw())
                for s in sigils:
                    st = rw.status(s)
                    res[s] = st
                    for v in st.get("votes", []):
                        self.obs.add_vote(v)
            except Rejected as e:
                return name, None, repr(e)
            return name, res, None

        # Only processes the protocol expects to answer: a retired process belongs to no constellation.
        idx = [i for i in self._honest_witnesses() if self.c.alive(i) and i not in self.c.retired]
        with ThreadPoolExecutor(8) as ex:
            for name, res, err in ex.map(sweep, idx):
                if res is not None:
                    out[name] = res
                else:
                    self.liveness.append({"kind": "status-sweep-failed", "process": name, "error": err})
        return out

    def check(self) -> None:
        c = self.c
        registry = Registry()
        with open(c.registry) as f:
            for cid, chain in json.load(f).items():
                registry.add_chain(cid, chain)
        for w in self.wallets.values():
            for cid in registry.ids():
                if len(w.network.registry.chain(cid)) > len(registry.chain(cid)):
                    registry.add_chain(cid, w.network.registry.chain(cid))
        final = self.final_status()
        honest = {c.witnesses[i]["pk"] for i in self._honest_witnesses()}
        clocked = {c.witnesses[i]["pk"] for i in self._honest_witnesses()
                   if i not in self.faulty_clock}
        extra_seals, extra_headers = [], {}
        for w in list(self.wallets.values()) + [self.mallory]:
            extra_seals += list(w.dossier.seals.values())
            for tid, tx in w.dossier.transitions.items():
                extra_headers[tid] = tx["header"]
        self.violations += invariants.check(self.obs, registry, honest=honest, clocked=clocked,
                                            released=self.released, final_status=final,
                                            extra_seals=extra_seals, extra_headers=extra_headers,
                                            uncertain=self.uncertain)
        self.ops["late-binds"] += getattr(self.obs, "late_binds", 0)
        self._check_wallets(registry)
        self.violations += self.check_evidence_charter(registry)
        for m in self.modes:
            self.violations += m.check()

    def check_evidence_charter(self, registry) -> list:
        """``--evidence``: the variant must be what it says. Every home's current charter declares ``evidence: true``
        (SPEC §3.7) and no wallet carries the holder-side ``evidence_required`` knob, else a green run would
        only show the older posture working (a run whose flag was lost is vacuous, not clean). Also records, per
        run, how many fabricated reports the wallets set aside under rule 3b (``Wallet.false_reports``)."""
        if not self.cfg.evidence_charter:
            return []
        out = []
        for cid in registry.ids():
            if cid in self.directory and not serves_evidence(registry.chain(cid)[-1]["body"]):
                out.append({"kind": "EVIDENCE-charter-flag-missing", "constellation": cid[:12]})
        for name, w in list(self.wallets.items()) + [("mallory", self.mallory)]:
            if w.evidence_required:
                out.append({"kind": "EVIDENCE-wallet-knob-set", "wallet": name,
                            "homes": sorted(h[:12] for h in w.evidence_required)})
        self.ops["evidence-false-reports"] += sum(len(getattr(w, "false_reports", ()) or ())
                                                   for w in self.wallets.values())
        return out

    @staticmethod
    def supply_view(wallets: dict, assets, consumed: dict, done: set):
        """``(held, stale, unheld)`` per honest asset, for S3.

        ``held``: the honest assets in the wallets' holdings, except ``stale`` ones: a holding the witnesses have
        consumed (a transition that every input of which was sealed) and that its wallet still keeps pledged to a
        transition of its own in ``pending``: a swap complete at the witnesses that this wallet never finalised
        (the ``known:swap-unfinishable`` finding, ``Findings.test_swap_interrupted_after_kill_switches_never_settles``).
        Counting it while a counterparty that did finalise holds and spends the swap's outputs counts the
        exchanged value twice (chaos ``--tls`` seed 2: 957 stale beside 17 gained, 1017 against a supply of 1000).
        ``unheld``: the honest-owned outputs of such completed pending transitions that no wallet holds and no
        sealed transition has consumed: value in transit, owed to a wallet that never finalised. An asset's
        ``held + unheld`` is then what the witnesses' own ledger says exists. Any holding that is not consumed,
        any holding of an unpledged wallet and any output that no pending transition accounts for still counts
        as before, so a wallet that credits a coin twice or out of nothing is still caught.
        """
        held, stale, unheld = Counter(), Counter(), Counter()
        mine = set()
        refs_held = set()
        for w in wallets.values():
            mine |= set(w.keys)
            for h in w.holdings.values():
                refs_held.add((h["ref"]["tx"], h["ref"]["i"]))
        for w in wallets.values():
            for h in w.holdings.values():
                p = h["parcel"]
                if p["asset"] in assets and locks.keys_in(p["lock"]) & set(w.keys):
                    if h["sigil"] in consumed and h["sigil"] in w.pledged and w.pledged[h["sigil"]][1] in w.pending \
                            and w.pledged[h["sigil"]][1] in done:
                        stale[p["asset"]] += p["amount"]
                    else:
                        held[p["asset"]] += p["amount"]
        counted = set()
        for w in wallets.values():
            for tid, pend in w.pending.items():
                if tid not in done:
                    continue
                for i, o in enumerate(pend["body"]["outputs"]):
                    ref = (tid, i)
                    if (ref in refs_held or ref in counted or o["asset"] not in assets
                            or not locks.keys_in(o["lock"]) & mine or model.sigil_of(o) in consumed):
                        continue
                    counted.add(ref)
                    unheld[o["asset"]] += o["amount"]
        return held, stale, unheld

    def _check_wallets(self, registry) -> None:
        # What the witnesses completed: the transitions every input of which was sealed (also used by S4).
        sealed = self.obs.seals(registry, [s for w in self.wallets.values() for s in w.dossier.seals.values()])
        consumed = {}
        headers = dict(self.obs.headers)
        for w in self.wallets.values():
            for tid, tx in w.dossier.transitions.items():
                headers[tid] = tx["header"]
        sealed_set = {(s, g, t) for (s, g), ts in sealed.items() for t in ts}
        done = set()
        for t, h in headers.items():
            if h.get("inputs") and all((s, g, t) in sealed_set for s, g in h["inputs"]):
                done.add(t)
                for s, _g in h["inputs"]:
                    consumed[s] = t
        # S3: supply conserved per honest asset; nothing credited twice.
        seen: dict = {}
        for name, w in self.wallets.items():
            for pid, h in w.holdings.items():
                if h["sigil"] in seen and seen[h["sigil"]] != name:
                    self.violations.append({"kind": "S3-parcel-held-twice", "sigil": h["sigil"],
                                            "wallets": [seen[h["sigil"]], name]})
                seen[h["sigil"]] = name
        totals, stale, unheld = self.supply_view(self.wallets, self.assets, consumed, done)
        in_transit = Counter()
        for payer, payee, tid, refs in self.undelivered:
            for r in refs:
                p = (self.kept.get(tid) or self.wallets[payer].dossier).output(r)
                in_transit[p["asset"]] += p["amount"]
        for asset, supply in self.assets.items():
            got = totals[asset] + in_transit[asset] + unheld[asset]
            if got > supply:
                self.violations.append({"kind": "S3-inflation", "asset": asset, "supply": supply, "held": got})
            elif got < supply:
                self.liveness.append({"kind": "S3-value-not-accounted", "asset": asset, "supply": supply,
                                      "held": totals[asset], "in_transit": in_transit[asset],
                                      "unfinalised_swap_outputs": unheld[asset]})
            if stale[asset]:
                self.ops["s3-stale-pending-input-value"] += stale[asset]
        # S4: every honest holding verifies with a fresh verifier, and is not consumed.
        policy = TrustPolicy(registry, set(registry.ids()))
        for name, w in self.wallets.items():
            fresh = Verifier(policy)
            for h in w.holdings.values():
                try:
                    fresh.verify_parcel(w.dossier, h["ref"])
                except InvalidDossier as e:
                    self.violations.append({"kind": "S4-holding-does-not-verify", "wallet": name,
                                            "ref": h["ref"], "error": str(e)})
                if h["sigil"] in consumed and h["sigil"] not in w.pledged:
                    self.violations.append({"kind": "S4-holding-already-consumed", "wallet": name,
                                            "sigil": h["sigil"], "by": consumed[h["sigil"]]})

    def finish(self) -> None:
        for m in self.modes:
            try:
                m.finish()
            except Exception as e:  # noqa: BLE001
                self.log(f"{m.name} finish: {e!r}")
        stats: Counter = Counter()
        for p in self.c.all_proxies():
            stats.update(p.stats)
        self.result = {
            "seed": self.cfg.seed,
            "config": asdict(self.cfg),
            "duration": round(time.monotonic() - self.started, 1),
            "ops": dict(self.ops),
            "faults": dict(self.faults),
            "proxy": dict(stats),
            "kills": self.c.kills,
            "moved_ports": self.c.moved_ports,
            "votes_observed": len(self.obs.votes),
            "transitions_observed": len(self.obs.headers),
            "modes": {m.name: m.summary() for m in self.modes},
            "violations": self.violations,
            "uncertain": self.uncertain,
            "liveness": self.liveness,
            "anomalies": self.anomalies,
            "dir": self.tmp,
        }
        # The nightly artifact needs the attempted recovery sequence when a run
        # fails. Keep it small even if a seed logs many retries or long errors.
        if (self.violations or self.uncertain or self.anomalies or
                any(not x["kind"].startswith("known:") for x in self.liveness)):
            self.result["diagnostic_notes"] = [line[:300] for line in self.notes[-40:]]
            if len(self.notes) > 40:
                self.result["diagnostic_notes_omitted"] = len(self.notes) - 40
        # A safety finding must never lose its evidence, whatever flags the run had: the whole run
        # directory (witness stores, logs) is kept, and the observer's ledger and the wallets' files are
        # written into it first.
        safety = bool(self.violations or self.uncertain)
        # A liveness or anomaly finding the run keeps (``SIGIL_CHAOS_KEEP_FAILED``) keeps the wallets' files too: the
        # stores alone cannot show why a payee refused a payment (the dossier lives in the wallet).
        unknown = [x for x in self.liveness if not x["kind"].startswith("known:")]
        if safety or ((self.anomalies or unknown) and os.environ.get("SIGIL_CHAOS_KEEP_FAILED")):
            self.result["kept_dir"] = self.tmp
            self.result["evidence"] = self._write_evidence()
            print(f"SAFETY EVIDENCE KEPT: seed {self.cfg.seed}: {self.tmp}", file=sys.stderr, flush=True)
        try:
            self.c.teardown()
        finally:
            failed = self.violations or self.anomalies or [x for x in self.liveness
                                                          if not x["kind"].startswith("known:")]
            if not safety and not self.keep and not (failed and os.environ.get("SIGIL_CHAOS_KEEP_FAILED")):
                shutil.rmtree(self.tmp, ignore_errors=True)

    def _write_evidence(self) -> dict:
        """Dump the observer's ledger and every wallet into ``<run dir>/evidence``; returns what was written."""
        out = os.path.join(self.tmp, "evidence")
        written: dict = {"dir": out}
        try:
            os.makedirs(out, exist_ok=True)
            obs = self.obs
            with obs.lock:
                ledger = {
                    "released": [asdict(r) for r in self.released],
                    "violations": self.violations, "uncertain": self.uncertain,
                    "votes": [{"seen_order": obs.vote_seen.get(k), "existed_by_order": obs.vote_window.get(k), **v}
                              for k, v in list(obs.votes.items())],
                    "status_log": [{"pk": k[0], "sigil": k[1], "in": a, "out": b, "held": sorted(map(list, h))}
                                   for k, rows in list(obs.status_log.items()) for a, b, h in list(rows)],
                    "requests": [{"pk": k[0], "sigil": k[1], "tid": k[2], "in": a, "out": b, "expires": e, "status": st}
                                 for k, rows in list(obs.req_log.items()) for a, b, e, st in list(rows)],
                    "order_ns": obs.order_ns, "notes": obs.notes[-200:],
                }
            with open(os.path.join(out, "ledger.json"), "w") as f:
                json.dump(ledger, f, indent=1, default=str)
            written["ledger"] = "ledger.json"
        except Exception as e:  # noqa: BLE001 - evidence collection must not hide the finding
            written["ledger_error"] = repr(e)
        wallets = {}
        for name, w in list(getattr(self, "wallets", {}).items()):
            try:
                wallet_store.save(w, os.path.join(out, "wallets", name))
                wallets[name] = "saved"
            except Exception as e:  # noqa: BLE001
                wallets[name] = f"not saved: {e!r}"
        written["wallets"] = wallets
        return written


def summarize(results: list) -> dict:
    agg = {"runs": len(results), "duration": 0.0, "ops": Counter(), "faults": Counter(), "proxy": Counter(),
           "kills": 0, "votes_observed": 0, "violations": Counter(), "uncertain": Counter(),
           "liveness": Counter(), "anomalies": Counter(),
           "seeds_with_violations": [], "seeds_with_liveness_failures": [], "seeds_with_anomalies": []}
    for r in results:
        agg["duration"] += r["duration"]
        agg["ops"].update(r["ops"])
        agg["faults"].update(r["faults"])
        agg["proxy"].update(r["proxy"])
        agg["kills"] += r["kills"]
        agg["votes_observed"] += r["votes_observed"]
        for v in r["violations"]:
            agg["violations"][v["kind"]] += 1
        for v in r.get("uncertain", []):
            agg["uncertain"][v["kind"]] += 1
        for v in r["liveness"]:
            agg["liveness"][v["kind"]] += 1
        for a in r["anomalies"]:
            agg["anomalies"][a["key"]] += 1
        if r["violations"]:
            agg["seeds_with_violations"].append(r["seed"])
        if r["liveness"]:
            agg["seeds_with_liveness_failures"].append(r["seed"])
        if r["anomalies"]:
            agg["seeds_with_anomalies"].append(r["seed"])
    for k in ("ops", "faults", "proxy", "violations", "uncertain", "liveness", "anomalies"):
        agg[k] = dict(agg[k])
    agg["duration"] = round(agg["duration"], 1)
    return agg


def _seeds(spec: str) -> list:
    out = []
    for part in spec.split(","):
        if "-" in part:
            a, b = part.split("-")
            out += list(range(int(a), int(b) + 1))
        elif part:
            out.append(int(part))
    return out


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description="Sigil chaos runs")
    ap.add_argument("--seeds", default="1-3")
    ap.add_argument("--minutes", type=float, default=None, help="keep running new seeds until this much time passed")
    ap.add_argument("--ops", type=int, default=None)
    ap.add_argument("--out", default=None)
    ap.add_argument("--keep", action="store_true")
    ap.add_argument("--set", action="append", default=[], help="config override key=json")
    ap.add_argument("--tls", action="store_true", help="HTTPS everywhere, admin listeners, a rogue-CA witness (mode_tls.py)")
    ap.add_argument("--stamps", action="store_true", help="a stamped constellation, stamp desks, purchases (mode_stamps.py)")
    ap.add_argument("--refunds", action="store_true",
                    help="--stamps plus buyers that ask the desks to refund paid orders, desks killed around it (mode_stamps.py)")
    ap.add_argument("--evidence", action="store_true",
                    help="charters carry evidence:true and wallets do not use evidence_required (rule 3b by the charter)")
    ap.add_argument("--bonds", action="store_true", help="bonded witnesses, auditors, an equivocator, claims (mode_bonds.py)")
    ap.add_argument("-v", action="store_true")
    a = ap.parse_args(argv)
    if not rust_available():
        print(f"{RUST_BIN} missing: cargo build --release --locked in rust/", file=sys.stderr)
        return 2
    over = {}
    for kv in a.set:
        k, v = kv.split("=", 1)
        over[k] = json.loads(v)
    if a.ops is not None:
        over["ops"] = a.ops
    for mode in ("tls", "stamps", "bonds"):
        if getattr(a, mode):
            over[mode] = True
    if a.evidence:
        over["evidence_charter"] = True
        over["byz"] = 1                  # a Byzantine member in the first constellation in every run (its modes fabricate)
    if a.refunds:
        over["stamps"] = over["refunds"] = True
    seeds = _seeds(a.seeds)
    t0 = time.monotonic()
    results = []
    k = 0
    while True:
        if k < len(seeds):
            seed = seeds[k]
        elif a.minutes is not None and time.monotonic() - t0 < a.minutes * 60:
            seed = seeds[-1] + 1 + (k - len(seeds))
        else:
            break
        k += 1
        cfg = Config.random(seed, **over)
        res = ChaosRun(cfg, keep=a.keep, log=print if a.v else None).run()
        results.append(res)
        print(json.dumps({"seed": seed, "duration": res["duration"], "ops": sum(res["ops"].values()),
                          "kills": res["kills"], "violations": [v["kind"] for v in res["violations"]],
                          "uncertain": [v["kind"] for v in res["uncertain"]],
                          "liveness": [v["kind"] for v in res["liveness"]],
                          "anomalies": [x["key"] for x in res["anomalies"]]}), flush=True)
        if a.out:
            with open(a.out, "w") as f:
                json.dump({"summary": summarize(results), "runs": results}, f, indent=1, default=str)
    print(json.dumps(summarize(results), indent=1, default=str))
    return 1 if any(r["violations"] or r["anomalies"] or
                    any(gaveup.fails(x) for x in r["liveness"])
                    for r in results) else 0


if __name__ == "__main__":
    sys.exit(main())
