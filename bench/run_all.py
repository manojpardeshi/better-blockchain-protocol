#!/usr/bin/env python3
"""Run every benchmark and write bench/results.json (summarised in docs/BENCHMARKS.md).

    cargo build --release --manifest-path rust/Cargo.toml
    python3 bench/run_all.py [--quick] [--suite all|classic|costs] [--out bench/results.json]

``classic`` is the throughput and latency suite (in-process votes, HTTP votes, payment latency, dossier
verification); ``costs`` (bench/costs.py) adds TLS, committee sizes, the stamp and reject paths, the stamp
desk, the stores' growth and cold start, and the auditor. The default runs both (about 20 minutes on
the sandbox machine in docs/BENCHMARKS.md; ``--quick`` about two).

Durable benchmarks are dominated by the disk's flush latency, which on a shared VM moves
around between runs, so they are repeated (``--reps``) with Rust and Python interleaved, a
raw fsync probe is recorded next to them, and the median and the range are reported.
"""

import argparse
import json
import os
import platform
import shutil
import signal
import stat
import statistics
import subprocess
import sys
import tempfile
import time
from contextlib import ExitStack, contextmanager, suppress

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import RUST_BIN, ROOT, Cluster  # noqa: E402
from costs import cost_suite  # noqa: E402

BENCH_BIN = os.path.join(os.path.dirname(RUST_BIN), "sigil-bench")
PY = [sys.executable, os.path.join(ROOT, "bench", "bench_python.py")]
REQUIRED_CPUS = {0, 1, 2, 3}


def cpu_description(cpuinfo: str) -> str:
    """Read model names or per-processor ARM identifiers from Linux /proc/cpuinfo."""
    descriptions = []
    arm_fields = ("CPU implementer", "CPU part", "CPU architecture", "CPU variant", "CPU revision")
    for record in cpuinfo.split("\n\n"):
        fields = {}
        for line in record.splitlines():
            key, sep, value = line.partition(":")
            if sep:
                fields[key.strip()] = value.strip()
        name = fields.get("model name")
        if fields.get("CPU implementer") and fields.get("CPU part"):
            identifiers = (f"{key.removeprefix('CPU ')}={fields[key]}" for key in arm_fields if fields.get(key))
            description = "ARM " + ", ".join(identifiers)
        elif name and name != "-":
            description = name
        elif "processor" in fields or any(key in fields for key in arm_fields):
            raise RuntimeError("missing CPU model name or ARM implementer/part in /proc/cpuinfo processor record")
        else:
            continue  # System-wide records can contain board details instead of processor fields.
        if description not in descriptions:
            descriptions.append(description)
    if not descriptions:
        raise RuntimeError("/proc/cpuinfo has no CPU model name or ARM implementer/part")
    return "; ".join(descriptions)


def preflight(reps: int, output: str) -> str:
    """Reject hosts that cannot reproduce the fixed CPU placement in this suite."""
    if reps < 1:
        raise ValueError("--reps must be at least 1")
    if sys.platform != "linux":
        raise RuntimeError("bench/run_all.py requires Linux (/proc/cpuinfo and taskset CPU affinity)")
    try:
        with open("/proc/cpuinfo", encoding="utf-8") as f:
            cpu = cpu_description(f.read())
    except OSError as e:
        raise RuntimeError(f"cannot read /proc/cpuinfo: {e}") from e
    taskset = shutil.which("taskset")
    if taskset is None:
        raise RuntimeError("taskset is required for fixed CPU pinning")
    try:
        available = os.sched_getaffinity(0)
    except (AttributeError, OSError) as e:
        raise RuntimeError(f"cannot inspect CPU affinity: {e}") from e
    if not REQUIRED_CPUS <= available:
        raise RuntimeError(f"CPUs 0-3 must be available to this process; allowed CPUs: {sorted(available)}")
    for name, path in (("Rust witness", RUST_BIN), ("Rust benchmark", BENCH_BIN)):
        if not os.path.isfile(path) or not os.access(path, os.X_OK):
            raise RuntimeError(f"{name} executable missing: {path}; build with cargo build --release --manifest-path rust/Cargo.toml")
    for pin in ("0", "1-3"):
        try:
            probe = subprocess.run([taskset, "-c", pin, sys.executable, "-c", "pass"],
                                   capture_output=True, text=True)
        except OSError as e:
            raise RuntimeError(f"cannot run taskset: {e}") from e
        if probe.returncode:
            raise RuntimeError(f"taskset cannot pin to CPUs {pin}: {probe.stderr.strip()}")
    parent = os.path.dirname(os.path.abspath(output))
    if not os.path.isdir(parent):
        raise RuntimeError(f"output directory does not exist: {parent}")
    if os.path.isdir(output):
        raise RuntimeError(f"output path is a directory: {output}")
    try:
        fd, probe_path = tempfile.mkstemp(prefix=".sigil-preflight-", dir=parent)
    except OSError as e:
        raise RuntimeError(f"cannot create a temporary file in output directory {parent}: {e}") from e
    try:
        os.close(fd)
    finally:
        os.unlink(probe_path)
    return cpu


def write_results(output: str, results: dict) -> None:
    """Replace the old result only after the complete JSON is on disk."""
    parent = os.path.dirname(os.path.abspath(output))
    fd, temp_path = tempfile.mkstemp(prefix=".sigil-results-", suffix=".json", dir=parent)
    try:
        if os.path.exists(output):
            os.fchmod(fd, stat.S_IMODE(os.stat(output).st_mode))
        with os.fdopen(fd, "w", encoding="utf-8") as f:
            fd = -1
            json.dump(results, f, indent=1, sort_keys=True)
            f.write("\n")
            f.flush()
            os.fsync(f.fileno())
        os.replace(temp_path, output)
    finally:
        if fd >= 0:
            os.close(fd)
        if os.path.exists(temp_path):
            os.unlink(temp_path)


def sh(cmd, **kw) -> dict:
    try:
        out = subprocess.run(cmd, capture_output=True, text=True, check=True, cwd=ROOT, **kw)
    except subprocess.CalledProcessError as e:
        raise RuntimeError(f"{' '.join(map(str, e.cmd[:8]))} exited {e.returncode}: {(e.stderr or '')[-1200:]}") from e
    return json.loads(out.stdout.strip().splitlines()[-1])


def rust(*args, pin=None) -> dict:
    result = sh([*(["taskset", "-c", pin] if pin else []), BENCH_BIN, *args])
    if args and args[0] == "http":
        requested_n = int(args[args.index("--n") + 1])
        validate_http_result(result, requested_n)
    return result


def validate_http_result(result: dict, requested_n: int) -> None:
    """Keep partial or mislabeled load runs out of published results."""
    if (result.get("bench") != "http_spend"
            or type(result.get("n")) is not int or result["n"] != requested_n
            or type(result.get("ok")) is not int
            or type(result.get("errors")) is not int
            or result["ok"] != requested_n or result["errors"] != 0):
        raise RuntimeError(f"incomplete HTTP benchmark: requested {requested_n}, "
                           f"reported n={result.get('n')}, ok={result.get('ok')}, "
                           f"errors={result.get('errors')}")


def python(*args) -> dict:
    # sh() starts children in ROOT, which can differ from the caller's current directory.
    return sh([*PY, *args], env={**os.environ, "TMPDIR": tempfile.gettempdir()})


def summary(runs: list, key: str) -> dict:
    xs = [r[key] for r in runs]
    return {"median": statistics.median(xs), "min": min(xs), "max": max(xs), "runs": runs}


def machine(cpu: str, storage_dir: str) -> dict:
    def cmd(*c):
        try:
            return subprocess.run(c, capture_output=True, text=True).stdout.strip()
        except OSError:
            return None
    import cryptography
    import ssl
    return {"cpu": cpu, "cores": os.cpu_count(), "kernel": platform.release(), "python": platform.python_version(),
            "cryptography": cryptography.__version__, "openssl": ssl.OPENSSL_VERSION, "rustc": cmd("rustc", "--version"),
            "filesystem": cmd("df", "-T", storage_dir), "virtualisation": cmd("systemd-detect-virt") or "unknown",
            "commit": cmd("git", "rev-parse", "HEAD"), "date": time.strftime("%Y-%m-%d %H:%M:%S %Z")}


@contextmanager
def http_server(kind: str, extra: list, pin: str):
    # `--unsafe-memory-store` has no store file and no init-store: it joins the constellation itself.
    memory = "--unsafe-memory-store" in extra
    with tempfile.TemporaryDirectory(prefix="sigil-httpbench-") as tmp, ExitStack() as cleanup:
        c = Cluster(tmp, wrap=["taskset", "-c", pin])
        cleanup.callback(c.stop_all, signal.SIGTERM)
        c.create("bench", [kind], extra_args={kind: extra})
        if memory:
            c.witnesses[0]["initialised"] = True
            if os.path.lexists(c.witnesses[0]["store"]):
                os.unlink(c.witnesses[0]["store"])
        try:
            c.start_all()
        except Exception:
            # The readiness error may point to a log in the soon-to-be-removed directory.
            with suppress(OSError), open(c.witnesses[0]["log"], "rb") as log:
                size = log.seek(0, os.SEEK_END)
                log.seek(max(0, size - 4096))
                tail = log.read(4096).decode("utf-8", errors="replace").strip()
                if tail:
                    print(f"{kind} benchmark witness log tail:\n{tail}", file=sys.stderr)
            raise
        yield c


def classic_suite(res, reps, q, storage_dir):
    print("in-process votes/s ...", flush=True)
    inproc = {k: [] for k in ("rust_memory_1t", "python_memory", "rust_redb_1t", "python_sqlite", "rust_redb_32t", "rust_memory_4t")}
    for _ in range(reps):
        inproc["rust_memory_1t"].append(rust("inproc", "--n", q("20000", "3000"), "--threads", "1", "--store", "memory", pin="0"))
        inproc["python_memory"].append(python("inproc", "--n", q("3000", "500")))
        inproc["rust_redb_1t"].append(rust("inproc", "--n", q("1500", "300"), "--threads", "1", "--store", "redb", "--dir", storage_dir))
        inproc["python_sqlite"].append(python("inproc", "--n", q("1500", "300"), "--store"))
        inproc["rust_redb_32t"].append(rust("inproc", "--n", q("20000", "3000"), "--threads", "32", "--store", "redb", "--dir", storage_dir))
        inproc["rust_memory_4t"].append(rust("inproc", "--n", q("40000", "4000"), "--threads", "4", "--store", "memory"))
    res["inproc"] = {k: summary(v, "votes_per_s") for k, v in inproc.items()}

    print("seal verification ...", flush=True)
    res["seal"] = {"rust": rust("seal", "--iters", q("2000", "200")), "python": python("seal")}

    print("HTTP votes/s, witness pinned to one core ...", flush=True)
    http = {}
    configs = [
        ("rust_durable", "rust", ["--threads", "1"], [("c1", "1", False), ("c16", "16", False), ("c64", "64", False), ("c16_newconn", "16", True)]),
        ("python_durable", "python", [], [("c1", "1", False), ("c16", "16", False)]),
        ("rust_memory", "rust", ["--threads", "1", "--unsafe-memory-store"], [("c16", "16", False)]),
    ]
    for _ in range(reps):
        for name, kind, extra, loads in configs:
            with http_server(kind, extra, "0") as c:
                for lname, conc, newc in loads:
                    n = q("20000", "2000") if kind == "rust" else q("3000", "500")
                    if lname == "c1":
                        n = q("1000", "200")
                    args = ["http", "--url", c.url(0), "--n", n, "--concurrency", conc, "--gen-threads", "3"]
                    if newc:
                        args.append("--new-conn")
                    http.setdefault(f"{name}_{lname}", []).append(rust(*args, pin="1-3"))
    res["http"] = {k: summary(v, "votes_per_s") for k, v in http.items()}

    print("payment latency (Python wallet, 4 witnesses over HTTP) ...", flush=True)
    lat = {"rust": [], "python": []}
    for _ in range(reps):
        for kind in ("rust", "python"):
            lat[kind].append(python("latency", "--kind", kind, "--n", q("200", "30")))
    res["latency"] = {k: summary(v, "pay_p50_ms") for k, v in lat.items()}

    print("holder-side dossier verification ...", flush=True)
    res["dossier"] = python("dossier", "--lengths", q("1,10,100,1000", "1,10,100"))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--quick", action="store_true")
    ap.add_argument("--reps", type=int, default=3)
    ap.add_argument("--suite", choices=("all", "classic", "costs"), default="all")
    ap.add_argument("--out", default=os.path.join(ROOT, "bench", "results.json"))
    a = ap.parse_args()
    reps = 1 if a.quick else a.reps
    try:
        cpu = preflight(a.reps, a.out)
    except (RuntimeError, ValueError) as e:
        ap.error(str(e))
    q = (lambda full, quick: quick if a.quick else full)
    storage_dir = tempfile.gettempdir()
    res = {"machine": machine(cpu, storage_dir), "fsync": [rust("fsync", "--iters", "500", "--dir", storage_dir)]}

    if a.suite in ("all", "classic"):
        classic_suite(res, reps, q, storage_dir)
    if a.suite in ("all", "costs"):
        res["costs"] = cost_suite(a.quick, reps, storage_dir, cpu)
    res["fsync"].append(rust("fsync", "--iters", "500", "--dir", storage_dir))

    write_results(a.out, res)
    if "inproc" in res:
        print(json.dumps({"inproc": {k: round(v["median"]) for k, v in res["inproc"].items()},
                          "http": {k: round(v["median"]) for k, v in res["http"].items()},
                          "latency_p50_ms": {k: round(v["median"], 2) for k, v in res["latency"].items()}}, indent=1))
    if "costs" in res:
        print(json.dumps({"costs_seconds": res["costs"].get("timing_seconds")}, indent=1))
    print("wrote", a.out)


if __name__ == "__main__":
    main()
