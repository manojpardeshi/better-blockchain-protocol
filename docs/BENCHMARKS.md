# Benchmarks and measured costs

This page reports what it costs to run a witness, a stamp desk and a wallet, and how those
numbers were measured. It covers the Rust witness (`rust/sigil-witness`) against the Python
reference, plain HTTP and TLS, the stamp desk, the reject path, the holder-side dossier check,
store growth, cold start and the auditor. The economics that follow from it are in
[design/PAID_STAMPS.md](design/PAID_STAMPS.md) section 14 and [design/BONDS.md](design/BONDS.md)
section 12.

> **Read this first. These are noisy lower bounds from a shared sandbox, not target-hardware
> figures.**
>
> * The machine is a 4-vCPU cloud sandbox (Intel Xeon @ 2.30 GHz, Firecracker microVM) that
>   other heavy jobs were using the whole time: **load average 9.8 / 15.8 / 13.6 (1, 5, 15 min)
>   when the final run started and 12.7 / 15.7 / 15.0 when it ended, all four CPUs 93% busy over
>   the run, steal 0.4%, iowait 0.6%** (recorded in `costs.environment` of the JSON). The machine
>   never became quiet, so there is no quiet-machine pass. Throughput figures (requests per
>   second) fell by up to 3x between an earlier trial and this run for the same code; **CPU
>   microseconds per request moved by under 10%**, so those are the figures the economics use.
> * A calibration (a fixed Ed25519 verify loop and a Python loop) is taken at the start, middle
>   and end of the cost suite: the Rust verify read 34.0, 36.4 and 36.5 µs and the Python loop
>   85.8, 93.4 and 91.3 ms. That drift is small, but a shared vCPU can lose more to a neighbour
>   than a calibration loop shows.
> * "Median [min to max]" is over the repetitions of one configuration (3 for the throughput
>   matrix, 2 for committee sizes and payment latency, 3 to 20 for microbenchmarks). With 2 or 3
>   repetitions the range is the honest summary, not a confidence interval.
> * Nothing here is a claim about production hardware, a real network, or an operator's disk.
>   Every figure is for one core of this sandbox over loopback. A real deployment needs the
>   same suite on its own hardware (RELEASE_GATES B2).
> * The raw data (every run, every sample set, the machine and load description) is in
>   [`bench/results.json`](../bench/results.json). The run was started from the working tree
>   that adds the cost suite (`dirty: true` at commit 3be1757 in the JSON); the suite itself is
>   committed with it.

## What changed since the previous version of this page

The previous page predated TLS, the `ed25519-dalek` 3 upgrade, single (non-batch) verification
by default, the validation limits, and the store-init changes, and had no number for stamps, the
desk, the reject path or cold start. Every table below was re-measured with the current tree.
Figures from the old page are **not** repeated as results; where a comparison is useful it names
its origin. The old page's 6 941 votes/s "memory store over HTTP" row is re-measured (below): a
regression had made `--unsafe-memory-store` witnesses report `constellation: null` (after
`init-store` took over joining, the memory store, which has no marker, waited for ADOPT); it
joins the constellation on its command line again.

## Machine

| | |
|---|---|
| CPU | Intel Xeon (virtualised) @ 2.30 GHz, 4 vCPUs; witness pinned to CPU 0, load generator to CPUs 1-3 |
| Kernel / virtualisation | 6.18.44-fc (Firecracker microVM), container, shared host |
| Disk | virtio block, ext4 on `/`; raw `fdatasync` p50 0.107 and 0.115 ms, p99 0.43 and 1.90 ms (the two probes taken before and after the run) |
| Software | Python 3.13.18, `cryptography` 50.0.1 on OpenSSL 3.5.9; rustc 1.97.0, `ed25519-dalek` 3.0.0 on `curve25519-dalek` 5.1.0, `redb` 2.6.4, `axum` 0.7.9, `tokio` 1.54.1, `rustls` 0.23.49 with `ring` 0.17.14 (versions from `Cargo.lock`) |
| Date, commit | 2026-12-16, 3be1757 plus the uncommitted suite |

## How to reproduce

```sh
cargo build --release --locked --manifest-path rust/Cargo.toml
python3 bench/run_all.py                    # about 15 min on this machine; writes bench/results.json
python3 bench/run_all.py --quick            # about 1 min, every section at toy sizes
python3 bench/run_all.py --suite costs      # only the cost suite (about 9 min)
python3 bench/run_all.py --suite classic    # only the throughput and latency suite (about 6 min)
python3 bench/economics_report.py bench/results.json     # the economics of section 14 / section 12
python3 bench/interop.py                    # wire-compatibility check (not a benchmark)
```

`--out PATH` keeps a run separate from the checked-in results. `TMPDIR=/mnt/bench` selects the
filesystem for stores and probes. The runner needs Linux, `taskset`, CPUs 0-3 in its affinity
set, both release executables (`sigil-witness`, `sigil-bench`) and `/proc`; it stops before
measuring when they are missing, and a failed measurement leaves an existing results file intact.
The unit suite runs the whole cost suite at toy sizes (`tests/test_benchmark_costs.py`) and
checks only that it runs and that the JSON has the expected shape, never a timing.

Individual pieces:

```sh
rust/target/release/sigil-bench inproc --n 20000 --threads 1 --store memory|redb
rust/target/release/sigil-bench seal   --sizes 4,7,10,31,100
rust/target/release/sigil-bench http   --url http://127.0.0.1:7000 --n 20000 --concurrency 16 [--new-conn]
rust/target/release/sigil-bench http   --url https://localhost:7000 --tls-ca ca.pem ...     # TLS
rust/target/release/sigil-bench http   --url ... --bodies requests.jsonl --path /v0/spend   # recorded bodies, tally of statuses
rust/target/release/sigil-bench micro  [--stamp-key stamps.json]                           # cost of each primitive
rust/target/release/sigil-bench fsync  --dir /tmp
python3 bench/bench_python.py inproc [--store] | seal | dossier --lengths 1,10,100,1000 --witnesses 31 | latency --kind rust|python
python3 bench/bench_costs.py stampkey|corpus|stampmicro|desk|storegrowth|fillstore|auditor ...
python3 bench/bench_connections.py --reps 5                                                # the connection-per-request figures
python3 bench/bench_release.py --kind rust|python [--committee 4]                          # releasing a pledge
python3 bench/bench_handover.py --sigils 1000,10000,100000                                 # size and cost of a hand-over
python3 bench/bench_handover.py --sigils 300000 --how paged                                # ... in pages
```

## Methodology

* **What one vote costs.** Each spend is a fresh one-input transition with a `sig(pk)` lock and
  an owner signature over `{sigil, tid, expires}`, pre-generated (owner signing is client
  work). A timed vote includes parsing the request, the authorisation check (one Ed25519
  verify), the record update, signing the vote, persisting the record when there is a store,
  and encoding the reply.
* **A witness does not see the dossier.** A SPEND request is 750 B at every history depth and
  every committee size (measured, `spend_request_bytes` in the dossier rows), and a witness
  keeps one record per input. Witness cost is therefore O(1) in history depth. Committee size
  matters to a witness only through registry lookups, and to the wallet through the number of
  votes it must collect and verify.
* **In-process.** Python `Witness` with no store or the SQLite store (WAL, `synchronous=FULL`);
  Rust `Witness` with the memory store or redb (`Durability::Immediate`); a fresh store per run.
* **HTTP and TLS.** The witness process is pinned to CPU 0 (the Rust one with `--threads 1`) and
  the load generator `sigil-bench http` (Rust, blocking sockets) to CPUs 1-3, so a result is per
  witness core. TLS runs use a throwaway CA and `--tls-cert/--tls-key` on the witness. Every
  run uses a fresh witness and a fresh store, and counts only responses that carry the
  requested vote; a run with failed requests aborts the suite. `c1` is one client, `c16` sixteen.
  The witness closes each connection after its reply (WIRE.md "Request framing"), so **every
  request has its own TCP (and TLS) connection** in every mode; the `newconn` runs, where the
  client also asks for the close, measure the same thing.
* **Witness CPU per request** is the witness process's `utime + stime` from `/proc/<pid>/stat`
  across the run, divided by the requests. Ticks are 10 ms, so a figure is exact to a few
  percent only over a run of thousands of requests. It is a better measure than requests per
  second on a shared machine.
* **Reject path.** Recorded request bodies are replayed verbatim through the same pinned
  witness: `ok_stamped` (valid stamp, valid spend), `replay` (a stamp already redeemed),
  `no_stamp`, `bad_stamp` (a forged signature), `burn` (a valid stamp on a spend for a wrong
  home: the stamp is redeemed and persisted before the spend is checked, so the request is
  rejected but the stamp is gone), `garbage` (not JSON) and `rate_limited` (a witness started
  with `--rate-limit` so the 429 comes before the body is read).
* **Stamp desk.** `bench/bench_costs.py desk` runs a real `StampDesk` in the harness process
  against a real witness process (Rust or Python) over HTTP with the home constellation
  in-process. It records the desk process's CPU time and wall time per call, the phases of a
  purchase (`verify_parcel`, `receive` with custody and STATUS, wallet save, signatures from
  the witness) and the bytes of each request. Buyer cost is the time the `Buyer` spends paying,
  blinding, and unblinding/verifying.
* **Dossier.** One coin is passed back and forth L times between two wallets of an n-witness
  constellation; a fresh `Verifier` verifies the received parcel from its dossier. Reported:
  median of `max(3, min(15, 400/L))` verifications, tracemalloc peak and process RSS around it.
* **Payment latency.** A Python `Wallet` pays another through `RemoteNetwork` to n Rust (or 4
  Python) witnesses over HTTP, sequentially, 30 payments, 2 runs. It covers selecting coins,
  signing, one SPEND round trip per witness with vote and seal verification, and the recipient's
  full receive.
* **Store growth** appends N realistic inputs through the real store code and reads the file
  size; the figure is the slope between sizes. **Cold start** fills a store with N records
  (10^3 to 10^5), restarts the witness, and times until `/v0/info` answers.
* **Auditor.** `Auditor.sign` on a real bond claim in the in-process bond world: CPU and wall
  per claim, with the STATUS calls counted (they are in-process here, so their network time is
  not in the figure).

## Results

### Votes per second, in-process (CPU only, and durable)

Median [min to max], votes/s; 3 runs.

| Configuration | Python | Rust |
|---|---:|---:|
| No store, 1 thread | 2 499 [2 385 to 2 509] | 10 145 [9 787 to 10 473] |
| No store, 4 threads | (GIL) | 9 877 [9 504 to 14 521] (the other three vCPUs were busy; this is not scaling data) |
| Durable, 1 thread, one request at a time | 1 185 [1 067 to 1 381] (SQLite WAL) | 2 285 [2 157 to 2 826] (redb) |
| Durable, 32 threads (group commit) | (serial) | 3 396 [3 076 to 6 179] |

The earlier page's in-process figures (9 911 and 24 419 votes/s for Rust without a store) were
taken on an idle machine; the 4-thread row here cannot reproduce them while three of four CPUs
are taken by other jobs. A durable one-at-a-time vote is bound by the flush (0.1 ms p50 on this
disk): Rust is 1.9x Python with a durable store and 4.1x without one.

### Votes per second over HTTP and TLS (witness pinned to one core, durable, fresh store per run)

> **Measured again on 2026-12-31, one connection per request, on a heavily loaded machine**: load
> average 25 to 35 on 4 vCPUs throughout (other jobs shared it; all CPUs 100% busy). These are
> loaded-machine numbers: compare rows of one table with each other, not with the other sections
> of this page, and do not read them as capacity. CPU per request is also higher than on a quieter
> machine. Raw data: [`bench/results-connections.json`](../bench/results-connections.json)
> (`python3 bench/bench_connections.py --reps 5`, about 40 minutes at this load).

Rust `sigil-witness` (redb) and Python `sigil.witnessd` (SQLite), SPEND of one input, no
stamp (the stamp rows are in the reject-path table). Median [min to max] of 5 runs; CPU is
the witness process's microseconds per request.

| Witness | Transport | Clients | Votes/s | CPU per vote |
|---|---|---:|---:|---:|
| Rust | HTTP | 1 | 549 [427 to 624] | 620 µs |
| Rust | HTTP | 16 | 1 547 [1 467 to 1 870] | 310 µs |
| Rust | HTTP | 64 | 1 685 [1 375 to 1 924] | 325 µs |
| Rust | TLS | 1 | 151 [136 to 197] | 1 580 µs |
| Rust | TLS | 16 | 297 [256 to 322] | 1 247 µs |
| Rust `--batch-verify` | HTTP | 1 | 515 [474 to 614] | 630 µs |
| Rust `--batch-verify` | HTTP | 16 | 1 711 [1 550 to 1 924] | 305 µs |
| Rust `--batch-verify` | TLS | 16 | 287 [263 to 329] | 1 247 µs |
| Python | HTTP | 1 | 322 [281 to 360] | 1 300 µs |
| Python | HTTP | 16 | 499 [464 to 574] | 1 117 µs |
| Python | TLS | 1 | 199 [180 to 232] | 1 833 µs |
| Python | TLS | 16 | 338 [292 to 381] | 1 733 µs |

* **Memory store over HTTP** (`--unsafe-memory-store`, benchmarks only: no store file, a restart
  forgets every vote, and the flag is refused on a non-loopback host or next to an existing
  store): 2 070 [1 952 to 2 183] votes/s against 1 444 [1 145 to 1 465] for redb,
  16 clients, 5 runs each, so the flush costs about 30 percent of the HTTP rate here.
* **TLS is now expensive for every client**, because each request pays a full handshake: a Rust
  TLS witness spends about 1 247 µs of CPU per vote against 310 µs over plain HTTP, and serves
  5.2 times fewer votes per second at 16 clients. When connections were kept open (the previous
  measurement) the two were within a few percent. An attacker that opens connections costs the
  witness about 0.9 ms each and itself about as much.
* **`--batch-verify` makes no difference to SPEND.** Batch verification applies to death and
  equivocation proofs only (table below); the figures per row are within each other's spread.
* **Committee size does not change a witness's SPEND cost** (below).

### Committee size

Rust and Python witnesses, plain HTTP, 16 clients, one core, one connection per request; median
[min to max] of 5 runs on the loaded machine described above.

| Committee size | Rust votes/s | Python votes/s |
|---:|---:|---:|
| 4 | 1 609 [1 340 to 1 632] | 493 [442 to 511] |
| 7 | 2 096 [2 015 to 2 113] | 582 [433 to 609] |
| 16 | 2 068 [1 442 to 2 162] | 528 [253 to 585] |
| 31 | 1 389 [1 210 to 1 718] | 506 [443 to 545] |

A witness serves its own votes; it does not talk to its peers on SPEND. The differences are
inside the noise. Committee size changes what the wallet pays (next sections), not what a
witness pays.

### End-to-end payment latency (Python wallet, localhost)

| Witnesses | `pay` p50, median [min to max] |
|---|---:|
| 4 x Python | 33.1 ms [30.5 to 42.7] (3 runs) |
| 4 x Rust | 23.2 ms [19.1 to 25.0] (3 runs) |
| 4 x Rust (cost suite) | 21.2 ms [16.8 to 25.7] (2 runs) |
| 7 x Rust | 29.1 ms (2 runs) |
| 16 x Rust | 83.0 ms (2 runs) |
| 31 x Rust | 292 ms (2 runs) |

The wallet contacts witnesses sequentially and verifies every vote, so latency grows with the
committee. These are wallet-side Python costs; a parallel client would pay about one round
trip. The seal-only part (the witness round trips) was 6.0 ms p50 at 4 Rust witnesses.

### Releasing a pledge (the certificate's three round trips)

A wallet releases an expired pledge (SPEC §5.8) by asking every member and standby member, one
request at a time: STATUS, then UNHELD (the bare certificate), RECEIPT (storage receipts) and
EXPIRE (the final certificate). So a release is 4 requests per member, 3 of the rounds being the
certificate's. Four members, plus four standby members in the committee rows; Python wallet,
loopback, one connection per request; median of 5 runs of 20 releases, load average 25 to 29.
Columns are milliseconds spent waiting in each round; the total also covers the wallet's own
checks; nothing is written to disk (the wallet here is in memory).

| Members | Requests | STATUS | UNHELD | RECEIPT | EXPIRE | Release p50 [range over runs] |
|---|---:|---:|---:|---:|---:|---:|
| 4 x Rust | 16 | 8 | 13 | 21 | 21 | 101 ms [74 to 114] |
| 4 + 4 x Rust | 32 | 19 | 28 | 53 | 47 | 218 ms [152 to 244] |
| 4 x Python | 16 | 17 | 26 | 45 | 44 | 216 ms [183 to 234] |
| 4 + 4 x Python | 32 | 31 | 44 | 91 | 83 | 356 ms [283 to 418] |

The requests are sequential, so the cost is linear in members plus standby members; a release is
rare (only an abandoned payment needs one) and no round trip was removed.

### Size of a hand-over

`bench/bench_handover.py`; the table, the limit (about 114 000 unsettled sigils at four members)
and what the reference does about it are in [design/HANDOVER_SIZE.md](design/HANDOVER_SIZE.md).

Four members, Rust / Python adopter, one run each on a shared 4-vCPU sandbox (load 3 to 13). Pages of 8 MiB
(WIRE.md "Hand-over in pages").

| sigils | one request: ADOPT s | one request: peak RSS | pages: ADOPT s | pages: peak RSS |
|---:|---:|---:|---:|---:|
| 100 000 | 11 / 33 | 1.8 / 1.3 GB | 19 / 39 | 1.2 / 0.9 GB |
| 300 000 | over 256 MiB, refused | — | 65 / 123 | 3.4 / 2.6 GB |

### Seal and death-proof verification

Mean per verification, microseconds; rustc 1.97.0 on `ed25519-dalek` 3.0.0.

| n (quorum) | Python `verify_seal` | Rust seal, single (default) | Rust seal, batch | Rust death proof, single | Rust death proof, batch |
|---|---:|---:|---:|---:|---:|
| 4 (3) | 352 | 112 | 82 | 123 | 88 |
| 7 (5) | 538 | 207 | 131 | 216 | 133 |
| 10 (7) | 726 | 292 | 168 | 280 | 162 |
| 31 (21) | 2 269 | 886 | 521 | 948 | 554 |
| 100 (67) | 8 004 | 3 184 | 1 719 | 3 128 | 1 662 |

Single verification is the default and is what a witness does for seals it checks; `--batch-verify`
opts death and equivocation proofs into the batch path and saves about 40% at realistic quorum
sizes. A failed batch is re-checked one signature at a time.

### Holder-side dossier verification (Python reference), by history and committee size

Cold verification of a received coin by a fresh `Verifier`. Median of the repetitions
(range in brackets for the deepest rows); one seal per hop.

| Committee n | Depth 1 | Depth 10 | Depth 100 | Depth 1000 | Dossier at depth 1000 |
|---:|---:|---:|---:|---:|---:|
| 4 | 0.6 ms | 5.8 ms | 71 ms [65 to 82] | 698 ms [671 to 707] | 2.4 MB |
| 7 | 0.9 ms | 9.3 ms | 102 ms [98 to 110] | 1 005 ms [990 to 1 015] | 3.1 MB |
| 16 | 2.3 ms | 20.8 ms | 207 ms [194 to 218] | not run (about 2.1 s by linearity) | 5.3 MB (extrapolated) |
| 31 | 3.6 ms | 36.5 ms | 336 ms [328 to 340] | not run (about 3.4 s by linearity) | 8.9 MB (extrapolated) |

* Verification is **linear in depth** (0.70 ms per hop at n = 4, 3.3 ms per hop at n = 31) and
  roughly linear in committee size, because every hop carries q vote signatures plus the
  owner's.
* **Wallet memory.** The extra memory while verifying is small: the tracemalloc peak is 5.6 KB
  at depth 1 and 321 KB at depth 1000 (n = 4), 15 KB and 127 KB at depth 1 and 100 for n = 31.
  Process RSS goes from 34 MB to 50 MB (n = 4) and 58 MB (n = 7) at depth 1000, which is
  mostly the parsed dossier. Memory is not the limit; time and bytes are.
* **Witness-side cost is independent of depth**: the SPEND request is 750 B at every depth and
  committee size.
* A holder that already verified the history pays only for what is new: one more hop costs
  2.1 ms warm at n = 4.
* Depths 16 and 31 at 1000 were left out of the default run because they take minutes to
  build and the linearity is established at n = 4 and 7. An earlier run under heavier load
  measured 1.97 s and 4.13 s there, which agrees with the extrapolation to within the load.

### Stamp primitives

`sigil-bench micro --stamp-key` and `bench/bench_costs.py stampmicro`, 2048-bit blind
RSA-FDH, microseconds. Signing is plain `pow(m, d, n)` without CRT.

| | Rust | Python |
|---|---:|---:|
| Sign a blinded value (witness side, per stamp sold) | 4 612 (3 250 in an earlier, less loaded trial) | 23 216 (19 500 earlier) |
| Verify a valid stamp | 175 (124 earlier) | 151 |
| Verify a forged stamp | 171 | 151 |
| Redeem a replayed serial (set lookup only) | n/a | 0.12 |
| Blind / unblind (buyer) | n/a | 166 / 276 |
| Full-domain hash | 1.6 | 3.2 |

A stamp is 566 bytes of JSON (32 hex serial plus 512 hex signature). **Selling a stamp costs
the witness 13x (Rust) to 18x (Python) the CPU of honouring one**; see section 14 of
PAID_STAMPS.md for what that means for price and capacity.

### The reject path: what an attacker's request costs the witness

Plain HTTP unless noted, 16 clients, one core, fresh store, recorded bodies, one connection per
request, 5 runs on the loaded machine described above (load average 29 to 32). CPU is the witness's
microseconds per request. "Core ceiling" is 10^6 / CPU, the rate one core would absorb if the load
generator could keep up. The status codes were checked on every run.

| Request class | Reply | Rust CPU | Rust core ceiling | Rust measured req/s [min to max] | Python CPU | Python measured req/s |
|---|---|---:|---:|---:|---:|---:|
| valid spend with valid stamp | 200 | 524 µs | 1 900/s | 980 [957 to 1 170] | 1 440 µs | 371 |
| replayed stamp | 403 | 68 µs | 14 700/s | 3 617 [3 365 to 4 368] | 340 µs | 1 377 |
| no stamp | 403 | 68 µs | 14 700/s | 3 722 [3 322 to 4 683] | 320 µs | 1 317 |
| forged stamp | 403 | 184 µs | 5 400/s | 2 253 [1 738 to 2 728] | 500 µs | 1 041 |
| valid stamp, wrong home ("burn") | 403 | 336 µs | 3 000/s | 1 475 [938 to 1 670] | 820 µs | 661 |
| not JSON | 400 | 40 µs | 25 000/s | 4 033 [3 175 to 5 115] | 280 µs | 1 558 |
| over the rate limit | 429 | 40 µs | 25 000/s | 4 189 [3 741 to 5 759] | 260 µs | 1 603 |

* Over TLS every class costs the Rust witness a handshake: 892 µs (replay), 920 µs (no stamp),
  1064 µs (forged), 1288 µs (burn), 832 µs (garbage), 908 µs (429), 1464 µs (valid), at
  262 to 300 requests per second. Python over TLS: 880 to 1000 µs for the reject
  classes but burn (1360 µs), and 1960 µs for a valid spend.
* A valid stamped spend stores about 3.2 KB (Rust) or 4.3 KB (Python) permanently. A "burn"
  stores 100 B (the redeemed serial) and costs the attacker a whole stamp.
* The rejected classes with no stamp never reach a signature check. Over plain HTTP the replay and
  no-stamp paths cost the witness about a seventh of a valid spend.
* Request and reply bytes per class are in the JSON (`bytes_in_per_request`,
  `bytes_out_per_request`): a rejected request is about 200 B in and 840 B out over plain
  HTTP.
* [PAID_STAMPS.md](design/PAID_STAMPS.md) section 14 takes its CPU figures from the earlier,
  less loaded run in `bench/results.json` (kept-alive connections for most rows); they were not
  recomputed from this one.

### Stamp desk

`bench/bench_costs.py desk`, desk and buyer in one process against a real witness over HTTP;
4 home witnesses; price 5; `median` over 20 quotes and 5 orders. "Rust witness" and "Python
witness" name the stamp witness the desk sells for.

| Operation | Rust witness | Python witness |
|---|---:|---:|
| Quote (new), desk time | 3.4 ms | 2.3 ms |
| Quote, replay of the same request | 0.04 ms | 0.04 ms |
| Starter allowance (3 stamps), desk time | 21.6 ms | 81.4 ms |
| Order of 1 stamp: desk CPU / wall | 3.2 ms / 13.1 ms | 4.0 ms / 47.5 ms |
| Order of 8: desk CPU / wall | 8.9 ms / 74.5 ms | 9.7 ms / 278 ms |
| Order of 64: desk CPU / wall | 47.0 ms / 493 ms | 56.2 ms / 2 380 ms |
| of which the witness's signatures, order of 64 | 483 ms (7.5 ms per stamp) | 2 372 ms (37 ms per stamp) |
| of which payment verification, wallet save | 0.7 ms, 2.9 ms | 0.7 ms, 4.6 ms |
| Buyer, order of 64: pay / blind / unblind and verify | 6.1 / 19.0 / 44.0 ms | 7.5 / 14.7 / 53.6 ms |
| Buyer, order of 1: pay / blind / unblind and verify | 5.1 / 0.2 / 0.5 ms | 7.6 / 0.2 / 0.5 ms |
| Order of 64: request / reply bytes | 69.8 KB / 33.1 KB | 69.8 KB / 33.1 KB |
| Order of 1: request / reply bytes | 9.95 KB / 0.62 KB | 9.95 KB / 0.62 KB |
| Stamp as delivered / quote reply bytes | 566 B / 661 B | 566 B / 661 B |

* **The desk's own CPU is small; the witness's signatures dominate wall time.** The desk sends
  one HTTP `sell_stamp` per stamp, in sequence. An order of 64 costs the desk 47 ms of CPU and
  the witness 483 ms, so one desk against one Rust witness delivers about 130 stamps/s, one
  against a Python witness about 27 stamps/s. A single-stamp order is CPU-bound on the desk at
  about 300 orders/s if the witness's signature (7 ms) were overlapped; it was not measured
  concurrently.
* The payment the desk verifies is cheap when the buyer's coin has little history: 0.7 ms
  verification, 24 STATUS calls to the home for deep confirmation of a fresh chain.
* **A payment with deep history is expensive for the desk** (columns are the
  Rust-witness desk; the Python-witness run is within 10%):

| Payer's coin history (hops) | Transitions in the payment | Payment size | Accepted order: desk CPU / wall | `verify_parcel` | STATUS calls | Wrong-amount refusal: desk CPU | Second refusal, same history |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 19 | 50 KB | 6.6 ms / 26.6 ms | 0.7 ms | 24 | 2.0 ms | 0.83 ms |
| 10 | 24 | 64 KB | 9.6 ms / 37.6 ms | 0.7 ms | 40 | 4.5 ms | 0.81 ms |
| 100 | 31 | 80 KB | 18.7 ms / 40.7 ms | 12.1 ms | 64 | 7.8 ms | 6.6 ms |
| 1 000 | 122 | 301 KB | 121 ms / 174 ms | 77.5 ms | 424 | 62.5 ms | 57.7 ms |

  The desk's limits (2 000 transitions, 16 MiB) are not reached by these. **A payment with
  the wrong amount costs the desk the whole verification before it is refused** (62 ms
  at depth 1 000), and a repeated submission of the same history costs about the same, so the
  verification cache does not bound it at depth. The price of building that history is borne
  by the attacker, one real hop per transition, so the amplification is about 1:1 per hop, not
  a multiple; the rate limit (20 requests/s per client) is what bounds the desk's CPU.
* **Quote cost grows with the number of open quotes**, because every quote saves the whole
  wallet (with an fsync) plus a SQLite row. Median of the last 20 quotes with N open:

| Open quotes | Rust witness | Python witness | Wallet file |
|---:|---:|---:|---:|
| 1 | 4.3 ms | 3.4 ms | 0.9 KB |
| 100 | 2.5 ms | 2.8 ms | 28 KB |
| 500 | 6.4 ms | 2.8 ms | 137 KB |
| 1 000 | 4.6 ms | 3.8 ms | 273 KB |
| 2 000 | 11.5 ms | 7.0 ms | 545 KB |

  The wallet file grows by about 272 B per open quote and the cap is 10 000 open quotes
  (`MAX_OPEN_TOTAL`), so at the cap the file is about 2.7 MB and a quote takes tens of
  milliseconds (extrapolated, not measured: the largest run was 2 000). The per-client cap of
  8 stops one address from getting there; many addresses (an IPv6 /48 has 65 536 /64s) can.
  See section 14.5 of PAID_STAMPS.md.

### Storage: growth per payment and cold start

| | Rust (redb) | Python (SQLite) |
|---|---:|---:|
| Growth per stamped input (record, plus the redeemed serial) | 3 158 B | 4 252 B |
| Growth per input, no stamps | not run separately | 2 144 B |
| Desk store | n/a | wallet file 62 KB and database 504 KB after 15 delivered orders (365 stamps sold) |

The Python store grows by 2.1 KB more per input when a stamp serial is stored with it, for a
36-byte payload; the cause (page packing of the stamp rows) was not investigated. The redb
slope is over 1 000, 6 000 and 21 000 inputs; redb grows its file in steps.

Cold start: a store filled with N realistic records, the witness restarted, time until it
answers `/v0/info` and the resident memory after it loaded (median of the runs):

| Records | Rust ready | Rust RSS | Rust store | Python ready | Python RSS | Python store |
|---:|---:|---:|---:|---:|---:|---:|
| 1 000 | 36 ms | 23 MB | 4.8 MB | 154 ms | 44 MB | 2.2 MB |
| 10 000 | 385 ms | 165 MB | 34 MB | 554 ms | 109 MB | 21 MB |
| 100 000 | 3.5 s | 1.58 GB | 543 MB | 6.5 s | 757 MB | 215 MB |

Start-up time is linear in records. **The Rust witness holds every record in memory: about
16 KB of RSS per record at 100 000 records** (1.58 GB), twice the Python figure. An operator
sizing memory for 10^6 records should expect on the order of 16 GB for the Rust witness; that
is an extrapolation. An earlier trial measured the 100 000-record Rust store at 299 MB on disk
against 543 MB here for the same fill; I did not find why (redb file growth steps are the
suspect).

### Auditor: cost of one claim check

`Auditor.sign` on a bond claim whose dossier has 2 transitions: **1.7 ms of CPU, 1.9 ms wall**,
8 STATUS calls per claim (counted, not waited for, in this in-process run) and a 6.3 KB
claim request. On a network, add 8 sequential round trips (or fewer in parallel). The CPU cost
is negligible; the claim's time is detection and round trips.

### State growth under load: settlement, checkpoints and delta dossiers (soak, 600 s) -- STALE

> **Stale, kept for its origin.** This soak was run on an earlier tree (before TLS, the dalek 3 upgrade and the store-init changes) and was **not re-run** for this revision: it takes 10 minutes of a quiet machine and the sandbox had none. Treat the figures as a record of what the settlement and delta-dossier change did at that commit, not as current numbers.


`SIGIL_SOAK_SECONDS=600 SIGIL_REQUIRE_RUST=1 python -m unittest tests.integration.test_soak`
(seed 1; `vega` rotates every 60 s, `heir` is taken over at 300 s; SPEC §5.7, §6.1,
docs/COMPACTION.md). *Before* is the first 600 s of the 1,800 s run on the previous code
(same seed and configuration).

| | before | after |
|---|---:|---:|
| rotation time, v1 … v9 | 0.85, 1.21, 1.40, 1.22, 2.29, 2.00, 1.69, 2.51, 2.47 s (rising) | 3.29¹, 0.57, 0.56, 0.48, 0.69, 0.63, 0.50, 0.70, 0.67 s (flat) |
| handover at v9 (all snapshots + checkpoint set) | not recorded; ≈ 4 × 1.2–3 KB per consumed sigil² | **99.8 KB** (708 sigils checkpointed, ≈ 140 B each) |
| new members' stores after rotation v9 | 24.7 MB (2 Rust + 2 Python) | 3.8 MB (redb's minimum file size dominates) |
| new members' stores, 4 Python members (v8) | 11.7 MB | 1.3 MB |
| long-lived Rust witness: store / RSS per sealed input | 10.5 KB / 18.3 KB | 5.5 KB / 10.0 KB³ |
| long-lived Python witness: store / RSS per sealed input | 4.2 KB / 5.9 KB | 4.7 KB / 6.1 KB⁴ |
| Rust restart: RSS after reload / before | 1.89× | 1.66× |
| dossier bytes per hop: mean / median / p95 | 1.35 MB / 1.15 MB / 3.26 MB | **193 KB / 10 KB / 110 KB** (a full dossier in the same run: 3.5 MB / 3.3 MB / 8.4 MB) |
| transitions per hop: mean | 407 | 47 (full: 868) |
| hop to a fresh holder: mean | 1.42 MB | 3.50 MB (no history to leave out) |
| payment latency, p50 (pay / cross) | 48 / 57 ms | 32 / 37 ms (seal 15 → 20 ms, the SETTLE round included) |

¹ The first rotation of the run also starts the new processes on a cold page cache.
² Each freezing member hands over a bind entry (0.7–2.6 KB, the header is repeated in every
input's entry) and a vote entry (0.5 KB) per consumed sigil; the 45-minute run reached 70 MB.
³ Mostly the Rust JSON objects becoming sorted vectors instead of B-trees (a B-tree node costs
about 600 bytes however few members it holds). Long-lived witnesses never rotate, so they keep
full records; rotating to the same keys would compact them.
⁴ Settled records keep their log until a checkpoint covers them; `settled` adds a few bytes.

* The soak's throughput is about half the earlier run's (2,607 operations in 600 s instead of
  5,356) because it now also builds the *full* dossier of every hop, to report what the delta
  saved; that is measurement, outside the timed operations, whose latencies went down.
* Delta dossiers cut a hop to the history the payee does not hold; a fresh holder still gets the
  coin's whole history (docs/COMPACTION.md §5).
* Every completed transition costs one SETTLE per witness of each input's home, in which the
  witness checks *q* signatures per input.


## Not measured

* Anything on target hardware, a real network or a real disk with a volatile cache. Network
  round trips here are about 0.1 ms.
* A quiet machine. See the box at the top.
* Concurrent desk orders, and a desk against several witnesses at once. The desk is measured
  one order at a time. The multi-desk payment (one payment output per desk inside one
  transition) is implemented but was merged after these measurements: the buyer's figures
  here are for one desk, where it is the same single payment; with several desks it changes
  the buyer's payment figure (one `pay` for all desks instead of one per desk) and the size of
  the desk's payment dossier, not any witness figure (PAID_STAMPS 14.6).
* Quote cost at 10 000 open quotes (the run stops at 2 000).
* Committee-16 and -31 dossier verification at depth 1 000 (extrapolated).
* The Rust witness at 10^6 records.
* Recursion / compaction proofs (not implemented).

## Caveats

* **One machine, localhost, loopback.** A real payment adds a round trip to every witness;
  the reference wallet does them sequentially.
* **The disk is virtual**; `fdatasync` here is 0.1 ms p50 with a 0.4 to 1.9 ms p99.
* **Python numbers include interpreter overhead.** The reference was not written for speed.
* **The in-memory store exists only for benchmarks** (`--unsafe-memory-store`); a witness
  without durable state can equivocate after a restart. The flag is refused on a non-loopback
  host and next to an existing store file, and `witnessd` has none.
* **The classic suite uses short runs** (hundreds to thousands of requests). CPU per request
  is the reliable column; requests per second move with the neighbours.

## The Rust witness

`rust/sigil-witness`:

* is a library plus the `sigil-witness` binary;
* uses the same files and flags as `python -m sigil.witnessd`;
* `run` takes `--key`, `--registry`, `--constellation`, `--store`, `--host`, `--port`,
  `--stamps`, `--admin-token FILE`, `--tls-cert`/`--tls-key` and the admin listener flags;
  a store is created once by `init-store` (with `--adopt` for a witness that joins by rotation);
* also provides `keygen` and `genesis`;
* reads key files `{"seed", "pk"}` and charter registries `{cid: [charter…]}` written by the
  Python daemon, and the reverse works too.

**Implemented**

* SPEC §5.1 SPEND, including the owner-signed `expires`:
  * `unlock_message = {sigil, tid, expires}`;
  * `expires` must be an integer;
  * a sigil is never *newly* bound once the clock is past `expires`; re-voting an existing
    binding is allowed.
* §5.2 RELEASE, with home-bound death proofs of both kinds (§3.9).
* §5.3 STATUS.
* The complete lock language (§3.5): sig, multi, after/before (witness clock), hash,
  equivocation, all/any and never, with the same well-formedness rules and node budget.
* Charter chain verification.
* Durable state with group commit.
* §5.4 rotation: FREEZE binds to one successor (its hash is the persisted `frozen` value, the
  same successor is re-signed, any other refused) and hands over the log plus the witness's
  own votes; ADOPT is the reference's fixed rule (a lone live binding is inherited only without
  a sibling at its generation, otherwise CONTESTED with `candidates`; a re-used key abstains
  where it already voted); RELEASE of a CONTESTED record removes the candidates a proof kills.
  A new member is initialised with `init-store --adopt` (the harness does it) and waits for `/v0/adopt`.
* §3.10 stamps: blind RSA-FDH selling (`/v0/sell_stamp`), one redemption per serial on SPEND,
  redeemed serials in the store, the key in `<store>.stamps.json` (the reference's file and
  format, created by `init-store --stamps`, or by `run --init-stamps` on an existing store).
* Gossip storage (WIRE.md "Gossip"): chains extend the witness's registry, fork evidence and
  equivocation proofs are kept with the reference's admission rules and caps.

**Endpoints**: every call of WIRE.md, with the same semantics: `/v0/info`, `/v0/charters`,
`/v0/spend`, `/v0/release`, `/v0/status`, `/v0/sell_stamp`, `/v0/proofs`, `/v0/gossip`, and the
operator calls `/v0/freeze` and `/v0/adopt`. SPEND, RELEASE, gossip, FREEZE and ADOPT run on the
blocking thread pool, never on the async workers.

**Store**: the store kinds of `sigil/store.py` (`pk`, `member`, `frozen`, `record`, `stamp`);
records carry `candidates`, and stores written before rotation was ported load unchanged.

**Byte compatibility** is checked by golden vectors generated from the Python reference
(`rust/sigil-witness/tests/gen_vectors.py` → `vectors.json`, checked in and compared in CI):

* 2 592 canonical-JSON cases, including random IEEE-754 floats, astral characters,
  control characters and big integers, each with its BLAKE2b digest;
* Ed25519 keys and signatures from Python seeds;
* sigils, body hashes and transition ids;
* 36 lock cases evaluated at four clock values, including the 64-proof cap;
* seals, equivocation proofs and death proofs;
* a 33-step scripted run of a reference witness that the Rust witness replays. Every vote
  must match byte for byte, and every rejection must have the same kind and message;
* a 68-step rotation script on three witnesses: FREEZE (wrong predecessor, the same successor
  twice, a second successor), ADOPT by a new key (with junk evidence) and by a re-used key
  (own-vote abstention), full records after ADOPT, RELEASE of CONTESTED records, and both
  rotation regressions of `tests/test_conformance.py`;
* stamps: full-domain hashes, blind signatures, 12 verification cases, and a 16-step script of
  a stamp-selling witness (sale, redemption, double redemption, forged and missing stamps);
* a 22-step gossip script: chains, a fork, proofs, forks and every per-message cap.

`bench/interop.py` then starts Rust witness processes from Python-generated files and drives
them with `sigil.server.RemoteNetwork` and `sigil.wallet.Wallet`. It covers:

* issue and pay across constellations;
* deep confirmation;
* a constellation of 2 Rust and 2 Python witnesses whose seals mix votes from both;
* an atomic swap across two constellations;
* a double-spend conflict;
* RELEASE of a dead swap, then a respend at generation 1;
* authorisation expiry and time locks;
* SIGKILL and restart on the same store, after which the witness returns the same vote byte
  for byte and refuses the conflicting spend;
* the error kinds for malformed requests;
* rotation with `RemoteNetwork.rotate` from 4 Rust witnesses to 2 Rust and 2 Python ones (one a
  re-used key): bindings inherited, frozen witnesses refuse, payments continue and deep
  confirmation works under the new version, restarts keep both sides' state, and the rotation
  calls are refused without the admin token;
* the two rotation regressions of `RotationRegressionTests`, one on Rust witnesses and one on
  mixed Rust+Python constellations in both versions;
* stamps on a constellation of 3 Rust and 1 Python witnesses: sale, single redemption, the key
  and redeemed serials across a SIGKILL, and wallet payments with stamps;
* gossip: an equivocation proof, a rotation and a fork told to single witnesses reach every Rust
  and Python witness and the wallet through `gossip_round`, and junk and oversized messages
  are refused.

### Compatibility notes (deliberate differences)

Both witnesses take and refuse the same spellings of every value (docs/WIRE.md
"Canonical forms"). Where they differ, the rule is that **the Rust witness may refuse what
the reference accepts, never the reverse** (with one exception, batch verification, below).
Refusing only makes a witness abstain, which the protocol tolerates.

* **Batch verification** (death proofs, equivocation proofs):
  * `verify_batch` checks the same cofactorless equation as single verification, with random
    coefficients derived from the inputs.
  * A signature whose `R` or key has a small-order component can pass the batch while
    failing single verification (OpenSSL in Python, dalek single in Rust).
  * Crafting such a signature needs a valid signature on the same message, or the signer's
    own key, so it attests the same fact. Accepting it does not affect safety (Lemma 2 counts
    Byzantine votes as votes), but such an edge-case proof could be accepted by Rust and
    refused by Python.
  * Single verification, the default, gives exact parity; `--batch-verify` opts into the
    faster path and this exception.
* **Concurrency.**
  * Calls are served concurrently.
  * Signature checks run outside the state lock.
  * A SPEND signs its vote before taking the lock, because the vote's contents are already
    fixed. A vote that is not needed is discarded and never sent.
  * The record update is serialised and made durable (group commit) before any reply that
    depends on it.
* **Store format** is redb, not the reference's SQLite log, so stores are not interchangeable
  between implementations. Keys, registries, stamp keys and the wire are.
* **Gossip order within one message**: the reference admits a message's charter chains in the
  order the JSON lists them, Rust in key order. This only matters when the store reaches its
  10 000-constellation cap within one message.
