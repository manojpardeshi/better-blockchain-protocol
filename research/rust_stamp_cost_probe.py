#!/usr/bin/env python3
"""Measure stamp paths through a local Rust witness daemon over loopback HTTP.

This is a resource probe, not a price estimate. Client request construction,
blinding, key generation, and daemon startup are outside the timed phases.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
import platform
import secrets
import signal
import socket
import subprocess
import sys
import tempfile
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)

from research.stamp_cost_probe import TOKEN, _latency_summary, _request  # noqa: E402
from sigil.crypto import KeyPair  # noqa: E402
from sigil.server import RemoteWitness  # noqa: E402
from sigil.stamps import StampMint, blind, unblind, verify_stamp  # noqa: E402
from sigil.witness import Rejected  # noqa: E402
from sigil.witnessd import generate_key, genesis  # noqa: E402

DEFAULT_RUST_BIN = os.path.join(ROOT, "rust", "target", "release", "sigil-witness")


def _free_port() -> int:
    with socket.socket() as listener:
        listener.bind(("127.0.0.1", 0))
        return listener.getsockname()[1]


def _log_tail(path: str) -> str:
    try:
        with open(path, errors="replace") as stream:
            return stream.read()[-2048:]
    except OSError as exc:
        return f"<unavailable: {exc}>"


def _wait_ready(url: str, process: subprocess.Popen, log: str) -> RemoteWitness:
    deadline = time.monotonic() + 20
    while time.monotonic() < deadline:
        if process.poll() is not None:
            raise RuntimeError(f"Rust witness exited with {process.returncode}: {_log_tail(log)}")
        try:
            return RemoteWitness(url, timeout=1)
        except Rejected:
            time.sleep(0.05)
    raise TimeoutError(f"Rust witness did not become ready: {_log_tail(log)}")


def _stop(process: subprocess.Popen, log: str) -> None:
    if process.poll() is None:
        process.send_signal(signal.SIGTERM)
        try:
            process.wait(timeout=10)
        except subprocess.TimeoutExpired as exc:
            tail = _log_tail(log)
            process.kill()
            process.wait()
            raise RuntimeError(f"Rust witness did not stop: {tail}") from exc
    if process.returncode != 0:
        raise RuntimeError(f"Rust witness exited with {process.returncode}: {_log_tail(log)}")


def _binary_sha256(path: str) -> str:
    digest = hashlib.sha256()
    with open(path, "rb") as stream:
        for chunk in iter(lambda: stream.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def _phase(store: str, values: list, fn, executor: ThreadPoolExecutor | None) -> tuple[list, dict]:
    before = os.path.getsize(store)

    def timed(value):
        started = time.perf_counter()
        result = fn(value)
        return result, (time.perf_counter() - started) * 1000

    started = time.perf_counter()
    completed = ([timed(value) for value in values] if executor is None
                 else list(executor.map(timed, values)))
    wall = time.perf_counter() - started
    after = os.path.getsize(store)
    return ([result for result, _ in completed],
            {"operations": len(values), "wall_seconds": wall,
             "wall_ms_per_operation": wall * 1000 / len(values),
             "request_latency_ms": _latency_summary([elapsed for _, elapsed in completed]),
             "redb_file_bytes_delta": after - before})


def run(count: int = 100, stamp_bits: int = 2048, concurrency: int = 1,
        rust_bin: str = DEFAULT_RUST_BIN) -> dict:
    if count <= 0 or concurrency <= 0:
        raise ValueError("count and concurrency must be positive")
    if stamp_bits not in (1024, 2048, 3072, 4096):
        raise ValueError("stamp_bits must be one of 1024, 2048, 3072, 4096")
    rust_bin = os.path.abspath(rust_bin)
    if not os.path.isfile(rust_bin) or not os.access(rust_bin, os.X_OK):
        raise FileNotFoundError(f"Rust witness not built: {rust_bin}; run cargo build --release --locked --manifest-path rust/Cargo.toml")

    owner = KeyPair.from_seed(b"rust-stamp-cost-probe-owner")
    with tempfile.TemporaryDirectory(prefix="sigil-rust-stamp-cost-") as tmp:
        key, registry, store, log = (os.path.join(tmp, name) for name in
                                     ("witness.json", "registry.json", "witness.redb", "witness.log"))
        witness_key = generate_key(key)
        cid, chain = genesis("rust-cost-probe", [witness_key.pk])
        with open(registry, "w") as stream:
            json.dump({cid: chain}, stream)
        mint = StampMint(stamp_bits)
        with open(store + ".stamps.json", "x") as stream:
            json.dump({field: format(value, "x") for field, value in mint.numbers().items()}, stream)
        token_file = os.path.join(tmp, "stamp.token")
        with open(token_file, "w") as stream:
            stream.write(TOKEN + "\n")
        port = _free_port()
        # A daemon starts only from a store init-store made; --stamps pins the key written above.
        subprocess.run([rust_bin, "init-store", "--key", key, "--registry", registry, "--constellation", cid,
                        "--store", store, "--stamps"], cwd=ROOT, check=True, capture_output=True)
        command = [rust_bin, "run", "--key", key, "--registry", registry,
                   "--constellation", cid, "--store", store, "--host", "127.0.0.1",
                   "--port", str(port), "--stamps", "--stamp-token", token_file]
        with open(log, "w") as output:
            process = subprocess.Popen(command, cwd=ROOT, stdout=output,
                                       stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL)
        try:
            witness = _wait_ready(f"http://127.0.0.1:{port}", process, log)
            witness.admin_token = TOKEN  # sell_stamp is an operator call
            if witness.cid != cid or witness.pk != witness_key.pk or witness.stamps is None:
                raise RuntimeError("Rust witness announced unexpected identity or stamp key")
            public = witness.stamps.public
            if public != mint.public:
                raise RuntimeError("Rust witness announced a different stamp key")
            executor = ThreadPoolExecutor(max_workers=concurrency) if concurrency > 1 else None
            try:
                prepared = []
                for _ in range(2 * count):
                    serial = secrets.token_hex(16)
                    blinded, factor = blind(public, serial)
                    prepared.append((serial, blinded, factor))
                signatures, sale = _phase(store, [b for _, b, _ in prepared],
                                          witness.sell_stamp, executor)
                stamps = []
                for (serial, _, factor), signed in zip(prepared, signatures):
                    stamp = {"serial": serial,
                             "sig": format(unblind(public, signed, factor), "x")}
                    if not verify_stamp(public, stamp):
                        raise RuntimeError("sale returned an invalid stamp")
                    stamps.append(stamp)

                accepted_requests = [{**_request(cid, owner, i), "stamp": stamps[i]}
                                     for i in range(count)]
                rejected_requests = [{**_request(cid, owner, count + i),
                                      "home": "0" * 64, "stamp": stamps[count + i]}
                                     for i in range(count)]
                accepted_votes, accepted = _phase(store, accepted_requests,
                                                   witness.spend, executor)
                for req, vote in zip(accepted_requests, accepted_votes):
                    if vote.get("sigil") != req["sigil"]:
                        raise RuntimeError("accepted SPEND returned the wrong vote")

                def expect_rejected(req, message):
                    try:
                        witness.spend(req)
                    except Rejected as exc:
                        if str(exc) == message:
                            return message
                        raise RuntimeError(f"unexpected rejection: {exc}") from exc
                    raise RuntimeError(f"SPEND was accepted instead of {message!r}")

                wrong_home, rejected = _phase(store, rejected_requests,
                                              lambda req: expect_rejected(req, "sigil does not live here"),
                                              executor)
                replay, replayed = _phase(store, accepted_requests,
                                          lambda req: expect_rejected(req, "missing or spent stamp"),
                                          executor)
                for req, vote in zip(accepted_requests, accepted_votes):
                    if witness.status(req["sigil"])["votes"] != [vote]:
                        raise RuntimeError("accepted vote was not found in witness status")
                return {"probe": "rust_witness_http_stamp_cost", "transport": "loopback_http",
                        "count_per_spend_path": count, "stamp_bits": stamp_bits,
                        "concurrency": concurrency, "platform": platform.platform(),
                        "python": platform.python_version(), "rust_binary_sha256": _binary_sha256(rust_bin),
                        "outcomes": {"sale_signed": len(signatures),
                                     "spend_accepted": len(accepted_votes),
                                     "spend_rejected_valid_stamp": len(wrong_home),
                                     "spend_rejected_replay": len(replay)},
                        "phases": {"sale_sign": sale, "spend_accepted": accepted,
                                   "spend_rejected_valid_stamp": rejected,
                                   "spend_rejected_replay": replayed}}
            finally:
                if executor is not None:
                    executor.shutdown(wait=True)
        finally:
            _stop(process, log)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--count", type=int, default=100, help="operations per SPEND path")
    parser.add_argument("--stamp-bits", type=int, default=2048,
                        choices=(1024, 2048, 3072, 4096))
    parser.add_argument("--concurrency", type=int, default=1, help="simultaneous HTTP requests per phase")
    parser.add_argument("--rust-bin", default=DEFAULT_RUST_BIN, help="path to release sigil-witness binary")
    args = parser.parse_args()
    if args.count <= 0 or args.concurrency <= 0:
        parser.error("--count and --concurrency must be positive")
    print(json.dumps(run(args.count, args.stamp_bits, args.concurrency, args.rust_bin), sort_keys=True))


if __name__ == "__main__":
    main()
