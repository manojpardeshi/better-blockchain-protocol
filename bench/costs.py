"""The cost suite: what a witness, a stamp desk, a wallet and an auditor spend on one request.

Called by ``bench/run_all.py`` (``--suite costs`` runs only this part); every number it produces is a
sandbox measurement, to be repeated on target hardware (docs/BENCHMARKS.md says what that means).
Sections, each a key of the result:

    environment      machine, versions, commit, load average and steal time before and after
    calibration      the same primitive timed at the start, middle and end: a noise probe
    spend_http       one witness pinned to one core, SPEND over plain HTTP and TLS, Python, Rust, Rust --batch-verify
    spend_committee  the same by committee size (4, 7, 16, 31)
    reject_http      the classes of request a stamp-requiring witness may see: accepted, replayed, no stamp,
                     bad stamp, burned stamp, garbage, rate limited; CPU per request and bytes
    stamp_primitives Python and Rust stamp, RSA and signature primitives
    desk             quote, order, starter and buyer costs, by batch size and by payment history depth
    dossier          wallet-side verification time and memory by history depth and committee size
    payment_latency  a payment by committee size
    store_growth     bytes per sealed input, both stores
    cold_start       time from process start to serving, by number of records in the store
    auditor          one claim check
"""

import contextlib
import json
import os
import shutil
import ssl
import statistics
import subprocess
import sys
import tempfile
import time
import urllib.request

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import ROOT, RUST_BIN, Cluster  # noqa: E402

BENCH_BIN = os.path.join(os.path.dirname(RUST_BIN), "sigil-bench")
PY_COSTS = [sys.executable, os.path.join(ROOT, "bench", "bench_costs.py")]
PY_BENCH = [sys.executable, os.path.join(ROOT, "bench", "bench_python.py")]
WITNESS_CPU, LOAD_CPUS = "0", "1-3"
CLK_TCK = os.sysconf("SC_CLK_TCK")
STAMP_TOKEN = "bench-stamp-token"
KINDS = ("rust", "python")


# ------------------------------------------------------------------ small helpers

def _json_of(cmd, **kw) -> dict:
    out = subprocess.run(cmd, capture_output=True, text=True, cwd=ROOT, **kw)
    if out.returncode:
        raise RuntimeError(f"{' '.join(map(str, cmd[:6]))} failed ({out.returncode}): {out.stderr[-1500:]}")
    return json.loads(out.stdout.strip().splitlines()[-1])


def rust_json(*args, pin=None) -> dict:
    return _json_of([*(["taskset", "-c", pin] if pin else []), BENCH_BIN, *map(str, args)])


def py_json(script, *args, env=None) -> dict:
    return _json_of([*script, *map(str, args)], env={**os.environ, **(env or {})})


def proc_cpu_seconds(pid: int) -> float:
    """utime + stime of a process, from /proc (10 ms ticks)."""
    with open(f"/proc/{pid}/stat") as f:
        rest = f.read().rpartition(")")[2].split()
    return (int(rest[11]) + int(rest[12])) / CLK_TCK


def proc_rss_kib(pid: int) -> int:
    with open(f"/proc/{pid}/status") as f:
        for line in f:
            if line.startswith("VmRSS:"):
                return int(line.split()[1])
    return 0


def summarise(runs: list, key: str) -> dict:
    xs = [r[key] for r in runs]
    return {"median": statistics.median(xs), "min": min(xs), "max": max(xs), "runs": runs}


def _first_line(*cmd) -> str | None:
    try:
        r = subprocess.run(cmd, capture_output=True, text=True, cwd=ROOT)
        return (r.stdout.strip().splitlines() or [None])[0]
    except OSError:
        return None


def _cpu_times() -> dict:
    with open("/proc/stat") as f:
        v = [int(x) for x in f.readline().split()[1:]]
    names = ("user", "nice", "system", "idle", "iowait", "irq", "softirq", "steal")
    return dict(zip(names, v[:8]))


def _loadavg() -> list:
    with open("/proc/loadavg") as f:
        return [float(x) for x in f.read().split()[:3]]


def _lock_versions() -> dict:
    out = {}
    try:
        with open(os.path.join(ROOT, "rust", "Cargo.lock")) as f:
            text = f.read()
        for name in ("ed25519-dalek", "curve25519-dalek", "rustls", "redb", "axum", "tokio", "ring", "num-bigint-dig"):
            for block in text.split("[[package]]"):
                if f'name = "{name}"\n' in block:
                    out[name] = block.split('version = "')[1].split('"')[0]
                    break
    except OSError:
        pass
    return out


def environment(storage_dir: str, cpu: str) -> dict:
    import cryptography
    import platform
    top = _first_line("sh", "-c", "ps -eo pcpu,comm --sort=-pcpu | sed -n '2,6p' | tr '\\n' ';'")
    return {"cpu": cpu, "cores": os.cpu_count(), "kernel": platform.release(), "python": platform.python_version(),
            "cryptography": cryptography.__version__, "openssl": ssl.OPENSSL_VERSION,
            "rustc": _first_line("rustc", "--version"), "cargo_lock": _lock_versions(),
            "commit": _first_line("git", "rev-parse", "HEAD"), "dirty": bool(_first_line("git", "status", "--porcelain")),
            "filesystem": _first_line("df", "-T", storage_dir), "virtualisation": _first_line("systemd-detect-virt") or "unknown",
            "loadavg_start": _loadavg(), "cpu_times_start": _cpu_times(), "busiest_processes_start": top,
            "date": time.strftime("%Y-%m-%d %H:%M:%S %Z")}


def environment_end(env: dict) -> None:
    env["loadavg_end"] = _loadavg()
    env["cpu_times_end"] = _cpu_times()
    a, b = env["cpu_times_start"], env["cpu_times_end"]
    total = sum(b.values()) - sum(a.values())
    env["during_run"] = {"steal_fraction": (b["steal"] - a["steal"]) / total if total else 0.0,
                         "iowait_fraction": (b["iowait"] - a["iowait"]) / total if total else 0.0,
                         "busy_fraction_all_cpus": 1 - ((b["idle"] - a["idle"]) / total if total else 1.0)}


def calibrate() -> dict:
    """A fixed primitive timed on the witness core: moves when the machine does."""
    m = rust_json("micro", "--iters", 20000, pin=WITNESS_CPU)["rows"]
    t0 = time.perf_counter()
    x = 0
    for i in range(2_000_000):
        x += i * i
    py = (time.perf_counter() - t0) * 1e3
    return {"rust_ed25519_verify_us": m["ed25519_verify_us"], "rust_ed25519_sign_vote_us": m["ed25519_sign_vote_us"],
            "python_loop_2m_ms": py, "loadavg": _loadavg(), "time": time.time()}


# ------------------------------------------------------------------ servers

class Lab:
    """One constellation per committee size (witness 0 Rust, witness 1 Python, the rest never started),
    a TLS CA, and a stamp key with a pool of valid stamps. A server is started on a *fresh store* each time."""

    def __init__(self, root: str, quick: bool, n_members: int = 4, stamp_pool: int = 0):
        from tests.tls_pki import Pki
        self.dir = root
        self.cluster = Cluster(root, wrap=["taskset", "-c", WITNESS_CPU])
        self.cid = self.cluster.create("bench", ["rust", "python"] + ["python"] * (n_members - 2))
        self.pki = Pki(root, "bench")
        self.cert, self.key = self.pki.issue("server")
        self.ca = self.pki.ca_file
        self.token_file = os.path.join(root, "stamp-token")
        with open(self.token_file, "w") as f:
            f.write(STAMP_TOKEN)
        self.stamp_dir = os.path.join(root, "stampkey")
        if stamp_pool:
            py_json(PY_COSTS, "stampkey", "--out", self.stamp_dir, "--pool-size", stamp_pool)

    @contextlib.contextmanager
    def server(self, kind: str, *, tls: bool = False, extra=(), stamps: bool = False, wait: bool = True):
        c = self.cluster
        i = KINDS.index(kind)
        w = c.witnesses[i]
        for suffix in ("", "-wal", "-shm", ".stamps.json"):
            with contextlib.suppress(FileNotFoundError):
                os.unlink(w["store"] + suffix)
        w["initialised"] = False
        args = list(extra)
        if stamps:
            side = w["store"] + ".stamps.json"
            shutil.copyfile(os.path.join(self.stamp_dir, "stamps.json"), side)
            os.chmod(side, 0o600)
            args += ["--stamps", "--stamp-token", self.token_file]
        if tls:
            args += ["--tls-cert", self.cert, "--tls-key", self.key]
        if kind == "rust":
            args += ["--threads", "1"]
        w["args"] = args
        c.start(i)
        url = c.url(i).replace("http://", "https://") if tls else c.url(i)
        try:
            if wait:
                self._ready(i, url, tls)
            yield url, c.procs[i].pid
        finally:
            c.kill(i, 15)

    def _ready(self, i: int, url: str, tls: bool) -> None:
        ctx = ssl.create_default_context(cafile=self.ca) if tls else None
        deadline = time.monotonic() + 40
        while True:
            p = self.cluster.procs[i]
            if p.poll() is not None:
                raise RuntimeError(f"witness exited {p.returncode}: {open(self.cluster.witnesses[i]['log']).read()[-800:]}")
            try:
                with urllib.request.urlopen(url + "/v0/info", timeout=1, context=ctx) as r:
                    if json.loads(r.read())["ok"]["pk"]:
                        return
            except OSError:
                pass
            if time.monotonic() > deadline:
                raise TimeoutError("witness did not come up")
            time.sleep(0.01)

    def load(self, url: str, pid: int, n: int, conc: int, *, bodies: str | None = None, new_conn: bool = False,
             path: str = "/v0/spend") -> dict:
        args = ["http", "--url", url, "--n", n, "--concurrency", conc, "--gen-threads", 3]
        if url.startswith("https://"):
            args += ["--tls-ca", self.ca]
        if bodies:
            args += ["--bodies", bodies, "--path", path]
        if new_conn:
            args.append("--new-conn")
        cpu0, rss0 = proc_cpu_seconds(pid), proc_rss_kib(pid)
        r = rust_json(*args, pin=LOAD_CPUS)
        r["witness_cpu_us_per_request"] = (proc_cpu_seconds(pid) - cpu0) * 1e6 / n
        r["witness_rss_kib"] = proc_rss_kib(pid)
        r["witness_rss_growth_kib"] = r["witness_rss_kib"] - rss0
        if bodies is None and (r["ok"] != n or r["errors"]):
            raise RuntimeError(f"incomplete HTTP benchmark: n={n} ok={r['ok']} errors={r['errors']}")
        if bodies is not None and (r["completed"] != n or r["io_errors"]):
            raise RuntimeError(f"incomplete HTTP load: n={n} completed={r['completed']} io_errors={r['io_errors']}")
        return r

    def close(self) -> None:
        self.cluster.stop_all(15)


def _pick(r: dict, *keys) -> dict:
    return {k: r[k] for k in keys if k in r}


SPEND_KEYS = ("votes_per_s", "p50_ms", "p90_ms", "p99_ms", "max_ms", "mean_ms", "witness_cpu_us_per_request",
              "bytes_out_per_request", "bytes_in_per_request", "witness_rss_kib", "seconds", "n", "concurrency")


# ------------------------------------------------------------------ sections

def spend_http(lab: Lab, quick: bool, reps: int) -> dict:
    """Votes per second and latency of one witness on one core, by daemon and transport."""
    q = (lambda full, small: small if quick else full)
    configs = [("rust", False, []), ("rust", True, []), ("rust_batch_verify", False, ["--batch-verify"]),
               ("rust_batch_verify", True, ["--batch-verify"]), ("python", False, []), ("python", True, [])]
    out: dict = {}
    for _ in range(reps):
        for name, tls, extra in configs:
            kind = name.split("_")[0]
            with lab.server(kind, tls=tls, extra=extra) as (url, pid):
                # one pass warms the server's allocator and connections and is discarded
                lab.load(url, pid, q(300, 50), 16)
                n = q(6000 if kind == "rust" and not tls else 3000 if kind == "rust" else 600 if not tls else 300, 120)
                for conc in (1, 16):
                    nn = max(60, n // 6) if conc == 1 else n
                    r = lab.load(url, pid, nn, conc)
                    out.setdefault(f"{name}_{'tls' if tls else 'http'}_c{conc}", []).append(_pick(r, *SPEND_KEYS))
                if kind == "rust" or not tls:
                    r = lab.load(url, pid, q(1500, 100) if kind == "rust" else q(300, 60), 16, new_conn=True)
                    out.setdefault(f"{name}_{'tls' if tls else 'http'}_c16_newconn", []).append(_pick(r, *SPEND_KEYS))
    return {k: summarise(v, "votes_per_s") for k, v in out.items()}


def spend_committee(quick: bool, reps: int, root: str) -> dict:
    """The same witness, one core, in constellations of 4, 7, 16 and 31 members (only one member runs)."""
    out: dict = {}
    for n in ((4, 7) if quick else (4, 7, 16, 31)):
        with tempfile.TemporaryDirectory(prefix=f"sigil-committee{n}-", dir=root) as d:
            lab = Lab(d, quick, n)
            try:
                for _ in range(reps):
                    for kind in KINDS:
                        with lab.server(kind) as (url, pid):
                            lab.load(url, pid, 200 if quick else 500, 16)
                            r = lab.load(url, pid, 100 if quick else 6000 if kind == "rust" else 700, 16)
                            out.setdefault(f"{kind}_n{n}", []).append(_pick(r, *SPEND_KEYS))
            finally:
                lab.close()
    return {k: summarise(v, "votes_per_s") for k, v in out.items()}


CLASSES = ("ok_stamped", "replay", "no_stamp", "bad_stamp", "burn", "garbage")


def reject_http(lab: Lab, quick: bool, reps: int) -> dict:
    """Every class of request a witness that requires stamps can be sent, per daemon and transport."""
    nmax = 80 if quick else 2500
    corpus = os.path.join(lab.dir, "corpus")
    py_json(PY_COSTS, "corpus", "--dir", corpus, "--cid", lab.cid, "--n", nmax, "--pool", os.path.join(lab.stamp_dir, "pool.json"))
    out: dict = {}
    for _ in range(reps):
        for kind in KINDS:
            for tls in (False, True):
                n = min(nmax, (80 if quick else 2500) if kind == "rust" else (60 if quick else 500))
                if kind == "python" and tls:
                    n = min(n, 60 if quick else 250)
                tag = f"{kind}_{'tls' if tls else 'http'}"
                with lab.server(kind, tls=tls, stamps=True) as (url, pid):
                    for cls in CLASSES:
                        body = os.path.join(corpus, ("ok_stamped" if cls == "replay" else cls) + ".jsonl")
                        r = lab.load(url, pid, n, 16, bodies=body)
                        out.setdefault(f"{tag}_{cls}", []).append(_pick(r, "requests_per_s", "p50_ms", "p99_ms", "witness_cpu_us_per_request",
                                                                       "bytes_out_per_request", "bytes_in_per_request", "statuses", "n"))
                    r = lab.load(url, pid, max(40, n // 3), 16, bodies=os.path.join(corpus, "no_stamp.jsonl"), new_conn=True)
                    out.setdefault(f"{tag}_no_stamp_newconn", []).append(_pick(r, "requests_per_s", "p50_ms", "p99_ms", "witness_cpu_us_per_request",
                                                                               "bytes_out_per_request", "bytes_in_per_request", "statuses", "n"))
                # the rate limiter answers before it reads the body
                with lab.server(kind, tls=tls, stamps=True, extra=["--rate-limit", "1", "--rate-burst", "1"]) as (url, pid):
                    r = lab.load(url, pid, n, 16, bodies=os.path.join(corpus, "no_stamp.jsonl"))
                    out.setdefault(f"{tag}_rate_limited", []).append(_pick(r, "requests_per_s", "p50_ms", "p99_ms", "witness_cpu_us_per_request",
                                                                          "bytes_out_per_request", "bytes_in_per_request", "statuses", "n"))
    return {k: summarise(v, "requests_per_s") for k, v in out.items()}


def stamp_primitives(lab: Lab, quick: bool) -> dict:
    it = 40 if quick else 200
    py = py_json(PY_COSTS, "stampmicro", "--iters", it)["rows"]
    side = os.path.join(lab.stamp_dir, "stamps.json")
    ru = rust_json("micro", "--iters", 2000 if quick else 20000, "--stamp-key", side, pin=WITNESS_CPU)["rows"]
    return {"python_us": py, "rust_us": ru}


def desk(lab: Lab, quick: bool) -> dict:
    out = {}
    for kind in KINDS if not quick else ("rust",):
        with lab.server(kind, stamps=True) as (url, pid):
            cpu0 = proc_cpu_seconds(pid)
            r = py_json(PY_COSTS, "desk", "--witness-url", url, "--stamp-token", STAMP_TOKEN,
                        "--reps", 4 if quick else 20, "--order-reps", 2 if quick else 5,
                        "--counts", "1,8" if quick else "1,8,64",
                        "--open-quotes", "1,50" if quick else "1,100,500,1000,2000", "--depths", "1,10" if quick else "1,10,100,1000")
            r["witness_cpu_seconds_total"] = proc_cpu_seconds(pid) - cpu0
            r["witness_kind"] = kind
        out[kind] = r
    return out


def dossier(quick: bool) -> dict:
    out = {}
    sizes = (4, 7) if quick else (4, 7, 16, 31)
    for n in sizes:
        # Depth 1000 at n=16/31 costs minutes and verification is linear in depth
        # (see n=4/7), so the larger committees stop at depth 100.
        lengths = "1,10" if quick else ("1,10,100,1000" if n <= 7 else "1,10,100")
        out[f"n{n}"] = py_json(PY_BENCH, "dossier", "--lengths", lengths, "--witnesses", n)
    return out


def payment_latency(quick: bool, reps: int) -> dict:
    out = {}
    for n in ((4, 7) if quick else (4, 7, 16, 31)):
        runs = [py_json(PY_BENCH, "latency", "--kind", "rust", "--n", 20 if quick else 30, "--witnesses", n) for _ in range(min(reps, 2))]
        out[f"rust_n{n}"] = summarise(runs, "pay_p50_ms")
    return out


def store_growth(quick: bool, root: str) -> dict:
    sizes = (300, 1500) if quick else (1000, 6000, 21000)
    rust = []
    for n in sizes:
        rust.append(rust_json("inproc", "--n", n, "--threads", 32, "--store", "redb", "--dir", root))
    pts = [(r["n"], r["store_bytes"]) for r in rust]
    py = py_json(PY_COSTS, "storegrowth", "--sizes", "200,800" if quick else "500,2500")
    return {"rust_redb": {"points": pts, "bytes_per_input": (pts[-1][1] - pts[0][1]) / (pts[-1][0] - pts[0][0]),
                          "note": "redb grows its file in steps; the slope is over the whole range"},
            "python_sqlite": py}


def cold_start(lab: Lab, quick: bool, reps: int) -> dict:
    sizes = (100, 1000) if quick else (1000, 10_000, 100_000)
    out: dict = {}
    for kind in KINDS:
        points = []
        i = KINDS.index(kind)
        w = lab.cluster.witnesses[i]
        for suffix in ("", "-wal", "-shm"):
            with contextlib.suppress(FileNotFoundError):
                os.unlink(w["store"] + suffix)
        w["initialised"] = False
        w["args"] = ["--threads", "1"] if kind == "rust" else []
        lab.cluster.ensure_store(i)
        have = 0
        for target in sizes:
            add = target - have
            if kind == "python":
                py_json(PY_COSTS, "fillstore", "--store", w["store"], "--records", add)
            else:
                lab.cluster.start(i)
                lab._ready(i, lab.cluster.url(i), False)
                pid = lab.cluster.procs[i].pid
                lab.load(lab.cluster.url(i), pid, add, 32)
                lab.cluster.kill(i, 15)
            have = target
            times = []
            for _ in range(reps):
                t0 = time.perf_counter()
                lab.cluster.start(i)
                lab._ready(i, lab.cluster.url(i), False)
                times.append((time.perf_counter() - t0) * 1e3)
                pid = lab.cluster.procs[i].pid
                rss = proc_rss_kib(pid)
                lab.cluster.kill(i, 15)
            files = sum(os.path.getsize(w["store"] + s) for s in ("", "-wal") if os.path.exists(w["store"] + s))
            points.append({"records": target, "ready_ms_runs": times, "ready_ms_median": statistics.median(times),
                           "store_bytes": files, "rss_kib_after_load": rss})
        out[kind] = points
    return out


def auditor(quick: bool) -> dict:
    return py_json(PY_COSTS, "auditor", "--reps", 5 if quick else 20)


# ------------------------------------------------------------------ the suite

def cost_suite(quick: bool, reps: int, storage_dir: str, cpu: str, log=print) -> dict:
    """Run every section; ``quick`` shrinks every count so the whole suite takes about a minute."""
    started = time.monotonic()
    res: dict = {"environment": environment(storage_dir, cpu), "calibration": [], "timing_seconds": {}}
    res["calibration"].append(calibrate())

    def section(name, fn):
        t0 = time.monotonic()
        log(f"{name} ...", flush=True)
        res[name] = fn()
        res["timing_seconds"][name] = round(time.monotonic() - t0, 1)

    with tempfile.TemporaryDirectory(prefix="sigil-costs-", dir=storage_dir) as root:
        lab_dir = os.path.join(root, "lab")
        os.makedirs(lab_dir)
        lab = Lab(lab_dir, quick, 4, stamp_pool=2 * (80 if quick else 2500))
        try:
            section("spend_http", lambda: spend_http(lab, quick, reps))
            section("reject_http", lambda: reject_http(lab, quick, reps))
            res["calibration"].append(calibrate())
            section("stamp_primitives", lambda: stamp_primitives(lab, quick))
            section("desk", lambda: desk(lab, quick))
            section("cold_start", lambda: cold_start(lab, quick, 2 if quick else 3))
        finally:
            lab.close()
        section("spend_committee", lambda: spend_committee(quick, max(1, reps - 1), root))
        section("dossier", lambda: dossier(quick))
        section("payment_latency", lambda: payment_latency(quick, 1 if quick else 2))
        section("store_growth", lambda: store_growth(quick, root))
        section("auditor", lambda: auditor(quick))
    res["calibration"].append(calibrate())
    environment_end(res["environment"])
    res["timing_seconds"]["total"] = round(time.monotonic() - started, 1)
    return res
