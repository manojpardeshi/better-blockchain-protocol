# Audit hand-off package: Sigil v1 candidate

This is the index an external cryptography and protocol auditor starts from. It
says what the candidate is, what is in and out of scope, where each component
lives, what evidence exists for each security claim and **what that evidence
does not establish**, every defect found so far, where the project itself thinks
residual risk is highest, how to re-run every check, and which checks have never
been run.

It is **not an audit**, not a readiness claim, and not evidence that any release
gate is met (section 9). Statements below were checked against the tree; where a
number comes from a document and was not re-measured, it is marked as such.

## 1. Candidate identification

| Item | Value |
|---|---|
| Candidate commit | **Recorded at tagging time.** The release coordinator writes the tag and full commit hash into the audit agreement and into [RELEASE_GATES.md](RELEASE_GATES.md); this file deliberately contains no hash. Reviewers must work from that tag, not from a branch. |
| Version strings | Python package `sigil-protocol` 0.1.0 (`pyproject.toml`); Rust workspace 0.1.0 (`rust/Cargo.toml`). Wire protocol "v0 (draft)" ([WIRE.md](WIRE.md)); specification "v0 (draft)" ([SPEC.md](SPEC.md)). No v1 specification has been frozen (gate B4). |
| Change history | [CHANGELOG.md](../CHANGELOG.md), section "Unreleased". |
| Size (for scoping) | `sigil/*.py` about 10,900 lines; `rust/sigil-witness/src/*.rs` about 7,400 lines; 78 Python test and harness modules under `tests/` and `tests/redteam/`, plus `tests/integration/` and `tests/integration/chaos/`; 29 TLA+ modules and 164 TLC configurations under `formal/`. |

### Toolchain and dependency versions

Versions come from the files named; nothing here was installed or built to
produce this table.

| Component | Version | Source |
|---|---|---|
| Python, supported | 3.10 or newer | `pyproject.toml` `requires-python`; ruff `target-version = "py310"` |
| Python in CI | 3.10, 3.12 and 3.13 (unit tests and demo); 3.12 for lint, audit, integration, chaos, Rust interop | `.github/workflows/test.yml` |
| Python runtime dependency | `cryptography >= 41` (Ed25519, ChaCha20-Poly1305, scrypt for wallet keys; OpenSSL underneath). **Not pinned in CI** (`pip install cryptography` takes the latest). 50.0.1 on OpenSSL 3.0.13 is what the published benchmarks and this machine used. | `pyproject.toml`; [BENCHMARKS.md](BENCHMARKS.md) "Machine" |
| Rust minimum supported | 1.89 | `rust/Cargo.toml` `rust-version` |
| Rust in CI | `stable` toolchain (floating); nightly for cargo-fuzz; Kani 0.68.0 | `.github/workflows/*.yml` |
| Rust, benchmarked | rustc 1.97.0 | BENCHMARKS.md "Machine" |
| Ed25519, Rust | `ed25519-dalek` 3.0.0 on `curve25519-dalek` 5.1.0, feature `batch` | `rust/Cargo.lock` |
| Hashing, Rust | `blake2b_simd` 1.0.5 (Python: `hashlib.blake2b`) | `rust/Cargo.lock` |
| Stamp (RSA) arithmetic, Rust | `num-bigint-dig` 0.8.6 | `rust/Cargo.lock` |
| TLS, Rust | `rustls` 0.23.49 with the `ring` 0.17.14 provider, `tokio-rustls` 0.26.6, `rustls-webpki` 0.103.17, `rustls-native-certs` 0.8.5 | `rust/Cargo.lock` |
| TLS, Python | the standard library `ssl` module (system OpenSSL) | `sigil/server.py` |
| Store, Rust / Python | `redb` 2.6.4 / SQLite (WAL, `synchronous=FULL`) | `rust/Cargo.lock`; `sigil/store.py` |
| HTTP, Rust | `axum` 0.7.9, `hyper` 1.12.0, `tokio` 1.54.1 | `rust/Cargo.lock` |
| Formal tools | tla2tools (TLC) 1.7.4, SHA-256 pinned; tlapm 1.6.0-pre, SHA-256 `99db29f1...` (a rolling build, pinned by hash); Java 21 (Temurin) in CI | `formal/check.sh`; `.github/workflows/test.yml` |
| Fuzz and bounded proofs | cargo-fuzz 0.13.2 (libFuzzer); Kani 0.68.0 with CBMC 6.11.0 | [VERIFY_RUST.md](VERIFY_RUST.md) section 2, 4 and the tool table; `nightly-verify.yml` |
| Dependency audit | `pip-audit` on `pyproject.toml` dependencies and `cargo audit --deny yanked` on `rust/Cargo.lock` and on the proofs and fuzz lockfiles, both in CI job `audit` (a yanked crate version fails it) | `.github/workflows/test.yml` |

`ed25519-dalek` 2 to 3 removed RUSTSEC-2026-0620 and the `cargo audit --ignore`
for it (CHANGELOG). Rust verification is by single signature by default; batch
verification is opt-in (`--batch-verify`; `--no-batch-verify` is a hidden no-op).

## 2. Scope

The scope is [V1_SCOPE.md](V1_SCOPE.md). In short:

**In scope.** Single-payer payments and their holder-side verification, issue and
mint, membership rotation, constellation succession, stamps sold through the
stamp desk, witness bonds (publication, verification, auditor, claim, exposure
estimate), the Python reference and the Rust witness (mixed constellations
allowed), the wire protocol including TLS and the separate operator listener,
the wallet (keys, encryption, lock, backup, restore, pending-payment recovery),
and the one-time `init-store` procedure. Documents in scope: SPEC, WIRE,
COMPACTION, the two designs under `docs/design/`, the threat model and the
verification documents.

**Out of scope, excluded by the v1 scope document** (V1_SCOPE section 2):
swaps between separate processes or parties (`sigil/swap.py` is kept, warns, and
is experimental), shared-state arbiter objects, recursive proofs, issuer
redemption, sharding a witness, global ordering and smart contracts.

**Also outside what this package covers:** the economics of any real
deployment (stamp price, bond size, auditor selection), legal and custody
questions, the operators' own infrastructure, certificate issuance, post-quantum
migration (a plan only: [AI_THREAT_MODEL.md](AI_THREAT_MODEL.md) section 6), and
`research/` (prototype recursive proofs and probes; not product code).

## 3. Architecture map

Spec sections are in [SPEC.md](SPEC.md) unless stated. "Tests" lists the main
files; it is not exhaustive. Integration tests need the Rust binary and are not
part of `python3 -m unittest discover` (section 7).

| Component | Source | Spec | Main tests |
|---|---|---|---|
| Canonical encoding, hashing, signatures | `sigil/encoding.py`, `sigil/crypto.py`, `sigil/model.py`; Rust `src/json.rs`, `crypto.rs`, `model.rs` | §2, §3.1 to §3.6 | `tests/test_payments.py`, golden vectors `rust/sigil-witness/tests/vectors.json` (`canonical`, `keys`, `ed25519_edge`) via `tests/vectors.rs` |
| Locks | `sigil/locks.py`; Rust `src/locks.rs` | §3.5 | `tests/test_security.py`; vectors `locks`; fuzz target `locks_eval`; `proofs/tests/locks_exhaustive.rs` |
| Witness state machine (SPEND, RELEASE, STATUS) | `sigil/witness.py`; Rust `src/witness.rs` | §5.1 to §5.3, §8 | `tests/test_conformance.py` (against the proved model), `tests/test_durability.py`, `tests/redteam/`; Rust `cargo test`; vectors `witness` |
| Durable store | `sigil/store.py`; Rust `src/store.rs` | §5 ("durable before you answer") | `tests/test_crash_sweep.py` (`tests/crash_sweep.py`), `tests/integration/test_crash_burst.py`, `tests/integration/test_store_compat.py`, `tests/test_durability_platform.py`; Python `sigil/durability.py`; Rust `tests/durability.rs`, `legacy_store.rs`, `crash_sweep.rs`, `crash_sweep_init.rs` |
| Store initialisation, lost-store refusal | `sigil/witnessd.py` (`init-store`, `run`, `standby`); Rust `src/main.rs` | [WIRE.md](WIRE.md) "First start is explicit"; [OPERATOR_TESTNET.md](OPERATOR_TESTNET.md) "Lost store" | `tests/integration/test_store_init.py`; Rust `tests/init_store.rs`; `testnet/drills.py` (`lost_store_quarantine`) |
| Proofs: seals, equivocation, death | `sigil/proofs.py`; Rust `src/proofs.rs` | §3.6, §3.8, §3.9 | `tests/test_conformance.py`, `tests/redteam/test_redteam.py`; vectors `proofs`; fuzz target `proofs_verify`; `proofs/tests/bugs.rs` |
| Holder-side validation and limits | `sigil/validate.py` | §4, §6 | `tests/test_fuzz_validate.py`, `tests/test_validator_limits.py`, `tests/test_deep_confirmation.py`, `tests/redteam/test_redteam.py` (BUG-1) |
| Wallet: pledges, payments, receive, recovery | `sigil/wallet.py`, `sigil/wallet_store.py` | §4, §6.4 | `tests/test_wallet_conformance.py`, `test_wallet_findings.py`, `test_wallet_fixes.py`, `test_wallet_pledges.py`, `test_wallet_crash.py`, `tests/integration/test_wallet_kill.py`, `tests/integration/chaos/` |
| Wallet keys, lock, backup, restore (CLI) | `sigil/wallet_store.py`, `sigil/cli.py` | none (README "Wallet safety") | `tests/test_wallet_encryption.py`, `test_wallet_lock.py`, `test_wallet_backup.py`, `tests/wallet_cli_case.py`, `tests/redteam/test_wallet_redteam.py` (WAL-1, 5, 6) |
| Charters, rotation (FREEZE, ADOPT) | `sigil/charter.py`, `sigil/network.py`, `sigil/server.py` (`RemoteNetwork.rotate`); Rust `src/charter.rs`, `witness.rs` | §3.7, §5.4 | `tests/test_conformance.py` (`RotationRegressionTests`, `RotationOpenBugTests`), `test_recovery_rotation.py`, `test_rotation_wire.py`, `test_adopt_evidence.py`, `tests/integration/test_rotation.py`; vectors `rotation`, `rotation_top` |
| Succession (standby, mirror acks, fence) | `sigil/succession.py`; Rust `src/succession.rs` | §5.5 | `tests/test_succession_conformance.py`, `test_succession.py`, `test_succession_wire.py`, `tests/integration/test_succession.py`; vectors `succession` (111 steps) |
| Settlement and checkpoints (compaction) | `sigil/witness.py`, `sigil/succession.py`, `sigil/charter.py`; [COMPACTION.md](COMPACTION.md) | §3.12, §5.7, §6.1 | `tests/test_compaction.py`; vectors `compaction`; SETTLE cases in `tests/integration/test_wire_compat.py` |
| Gossip | `sigil/gossip.py`; Rust `src/gossip.rs` | §3.7, §3.8; WIRE "Gossip" | `tests/test_gossip.py`, `tests/integration/test_gossip.py`; vectors `gossip` |
| Stamps (blind RSA-FDH) | `sigil/stamps.py`; Rust `src/stamps.rs` | §3.10, §5.6 | `tests/test_stamps.py`, `test_stamp_orders.py`, `test_sell_stamp_gate.py`; vectors `stamps`; `tests/integration/test_stamp_key_restart.py` |
| Stamp desk (paid stamps) | `sigil/desk.py` (state machine, `desk.db`), `sigil/deskd.py` (daemon), `sigil/stampdesk_client.py` (buyer, `cli buy-stamps`: one payment for all the desks of a constellation); [design/PAID_STAMPS.md](design/PAID_STAMPS.md); the launcher starts a desk per stamped witness (`testnet/launcher.py`, `testnet.up --stamps`) | WIRE "Stamps are sold through a desk", "Stamp desk" | `tests/test_desk.py`, `test_desk_wire.py`, `test_stampdesk_client.py`, `test_stamp_multidesk.py`, `tests/redteam/test_desk_redteam.py`; `tests/integration/test_deskd.py`, `test_desk_crash.py`, `test_stamp_desk.py`; drill `paid_stamps` |
| Bonds: lock, publication, verification | `sigil/locks.py` (`bond`), `sigil/bonds.py`; `GET /v0/bonds` in `sigil/server.py` and Rust `src/server.rs`; `witnessd bonds-sign`; [design/BONDS.md](design/BONDS.md) | SPEC §9; WIRE "Bonds" | `tests/test_bonds.py`, `test_bonds_wire.py`, `test_bonds_cli.py`, `tests/redteam/test_bonds_redteam.py`; Rust `tests/bonds.rs` |
| Auditor and claim | `sigil/auditor.py`; `cli claim-bond`, `cli gossip` | WIRE "Auditors" | `tests/test_bonds.py`, `tests/integration/test_bond_claim.py` (in-process witnesses behind real HTTP), `tests/integration/test_bond_claim_daemons.py` (all real processes: Rust and Python daemons, an equivocating witness process, three auditor processes with the secure defaults, CLI wallets with encrypted keys; section 8), `testnet.drills` drill `bond` |
| Exposure estimate and wallet cap | `sigil/exposure.py`; `Wallet.receive` (cap check); `cli exposure` | V1_SCOPE §5.2 | `tests/test_bonds_cli.py`; `tests/test_economics.py` |
| Transport: HTTP, TLS, admin listener, admission control | `sigil/server.py`, `sigil/ratelimit.py`; Rust `src/server.rs`, `ratelimit.rs`, `probe_url.rs` | §5.6; WIRE "Transport security", "Admission control" | `tests/test_tls.py` (`tests/tls_pki.py`), `test_wire.py`, `test_limits.py`, `test_client_robustness.py`, `test_byzantine_replies.py`; `tests/integration/test_tls_interop.py`, `test_listener_redteam.py`, `test_admission*.py`; Rust `tests/tls.rs`, `listener_paths.rs`, `limits.rs`, `standby_args.rs` |
| Offline receipt verifier | `sigil/verify_payment.py` | §6 | `tests/test_verify_payment.py` |
| Operator tooling | `testnet/` (`launcher`, `preflight`, `drills`), `deploy/`, `Dockerfile*`, `docker-compose.yml` | [OPERATOR_TESTNET.md](OPERATOR_TESTNET.md) | `tests/test_testnet*.py`, `tests/integration/test_daemon_ops.py` |
| Swaps (excluded) | `sigil/swap.py` | n/a | `tests/test_swap_experimental.py`, `tests/integration/test_swap.py` |
| Agent spending policy (ancillary) | `sigil/agent_policy.py` | AI_THREAT_MODEL §5 | `tests/test_agent_policy.py` |

The Python package is the reference. The Rust witness is a second
implementation of the **witness, standby and daemon only**; there is no Rust
wallet, desk, auditor or validator. A disagreement between the two on a witness
input is a finding in one of them.

## 4. Security claims and their evidence

Each claim is followed by its evidence and by **what that evidence does not
establish**. The sources are [VERIFICATION.md](VERIFICATION.md) sections 1 to 5,
[VERIFY_RUST.md](VERIFY_RUST.md), [AI_THREAT_MODEL.md](AI_THREAT_MODEL.md) and the
test files named. Counts of proof obligations, states and runs are quoted from
those documents; reproduce them with the commands in section 7.

### 4.1 Formal proofs (TLAPS, no size bounds, abstract models)

| Claim | Evidence | Does **not** establish |
|---|---|---|
| **C1.** For any number of witnesses, sigils, transitions, generations and constellations, no sigil is an input of two complete transitions; at most one tid is sealed per (sigil, generation); a transition with a valid death proof is never complete; an honest witness never signs two tids at one (sigil, generation). | `formal/SigilProofs.tla`, theorems `SpecSafety`, `SpecOneSealPerGen`, `SpecDeathProofsSound`, `SpecHonestNoEquiv`; 842 obligations checked by tlapm with `--strict` (VERIFICATION §1). CI job `formal`. | That any code implements the model. Holder validation (conservation, well-formedness), owner-signed expiry, stamps, wall-clock time, the network and rotation are abstracted away. Cryptography is idealised: Ed25519, BLAKE2b and canonical encoding are opaque identifiers, so a signature forgery, hash collision or encoding ambiguity is outside the theorem. It holds only with at most `f` Byzantine members in every home. Nothing about liveness. |
| **C2.** The same four theorems under charter rotation (FREEZE and ADOPT), any number of versions, keys re-used across versions. | `formal/SigilRotProofs.tla`; 3,772 obligations (VERIFICATION §1b). CI job `rotation-proof` (`SIGIL_ROT_PROOF=1 formal/check.sh`). | The proved ADOPT rule is the rule in `sigil/witness.py` and the Rust witness **by review and conformance tests**, not by proof of the code. One home with a fixed charter chain is assumed. Holder validation, expiry, time, the network and wallets are not modelled. The operator is assumed to hand adopters the snapshots of the keys that signed. The Python and Rust code stores less evidence than the modelled specification (VERIFICATION §1c, "Code that stores less than the model"); the argument that this still refines the model is written, not machine-checked. |
| **C3.** The same four theorems under rotation and constellation succession, plus one successor per honest key. | `formal/SigilSuccProofs.tla`; 4,526 obligations (VERIFICATION §1c; tlapm build note in §1b). CI job `succession-proof`. | As C2. The timing machinery (heartbeats, dead-man period) is liveness only and is argued and tested, not proved: SPEC §5.5 L1 to L3 (no premature takeover, committee gates progress, recovery after death) are not established. A committee that loses its quorum stops its home for ever (V1_SCOPE §3.2). Static corruption only. |

### 4.2 Bounded model checking (TLC)

| Claim | Evidence | Does **not** establish |
|---|---|---|
| **C4.** Safety, expiry, deep confirmation, compaction and the wallet state machine on small instances, each with mutation configurations that must fail. | `formal/MC_*.cfg` through `formal/check.sh`; VERIFICATION §2 lists instances and state counts; 111 configurations named `*mutant*` or `*witness*` are expected to produce a violation (counted from file names). | Anything beyond the stated instance sizes. `MC_ckpt_ks`, `MC_ckpt_sib`, `MC_rot_sibling_top`, `MC_proofs`, `MC_wallet_big` and `MC_rotp_cex` are opt-in and not run by default (`SIGIL_TLC_EXTRA`); two did not finish within their budget. **Compaction** (SPEC §5.7) is covered by TLC and a paper refinement argument only (VERIFICATION §2): "nothing is proved for succession" with checkpoints, and the registry-staleness assumption of SPEC §5.7 is outside the model. The wallet model has one parcel and at most 4 transitions, no rotation, a single global clock. Expiry skew arithmetic is modelled only in `SigilExpiry.tla`. |

### 4.3 Conformance, golden vectors and cross-implementation parity

| Claim | Evidence | Does **not** establish |
|---|---|---|
| **C4a.** The wallet's guard before it authorises a second transition (SPEC §4 rules 3a and 3b: `Wallet._bound_elsewhere`) never signs over a sealed transition and never over a live one an answering honest member holds, for any n and f, and a pledge it released is never sealed. | `formal/SigilWalletProofs.tla`; 354 obligations (VERIFICATION §1d), including the late-bind action of SPEC §5.1 step 4a. CI job `wallet-proof`. TLC instances `MC_walletp*.cfg` (non-vacuity, ADOPT, four guard mutants and two late-bind mutants refuted). Small-instance model `SigilWallet.tla` (`MC_wallet_guard*`, `MC_wallet_evid*`, incl. `MC_wallet_guard_silent_mutant`); tests `tests/test_status_evidence.py`, `tests/test_byzantine_late_vote.py`, `tests/test_charter_evidence.py`. | The proof is of the guard as a predicate on the members' state, **under the stated assumptions** (an answering honest member reports what it holds; its evidence is never invalid and absent only for a sealed transition; at most f members silent): that the code meets them is argued and tested, not proved. The charter's `evidence: true` is the charter authority's claim that every member serves evidence; a wrong claim lets a live honest binding be set aside (split votes, then a death proof is needed, never two seals). The rest of the wallet (pledges, abort, crash recovery) is model-checked only on small instances. `f` reports plus one silent member still refuses the coin: inherent (the silent member may hold the binding). |
| **C4b.** A payment sealed with exactly a quorum, one vote of it from a member later convicted of equivocation, is no longer undeliverable for good: a member that never bound the transition binds it on an expired authorisation when the request carries a valid seal of exactly that `(sigil, gen, tid)` from its own version (SPEC §5.1 step 4a), and this cannot seal a second transition or let a released pledge be bound. | Safety rests on Lemmas 1 and 2, which do not use expiry (the models `Sigil.tla`, `SigilProofs.tla`, `SigilRotProofs.tla`, `SigilSuccProofs.tla` let any honest witness bind at any time, so the late bind is one of their steps). Rule 3's pledge release: `formal/SigilWalletProofs.tla` (354 obligations, `LateBind` action, every n and f, with ADOPT); TLC `formal/SigilLate.tla` (`MC_late*`: Sigil invariants, `ReleasedFree`, `ReleasedNotSealed`; mutants: one Byzantine vote, no evidence, another transition's seal; probes: the stuck state is reachable, repaired with the rule and never without it), `SigilExpiry.tla` with drifting clocks (`MC_expiry_late_mutant`), `SigilWallet.tla`. Code: `tests/test_late_bind.py` (23, red team: second transition, released or dead transition, other generation, sigil, home, version, short, duplicated, Byzantine-only, oversized and malformed seals, refusal changes nothing and costs one verification), `rust/sigil-witness/tests/late_bind.rs` (8), golden vectors (21 steps, byte parity), `tests/integration/test_late_bind_daemons.py` (a mixed home, either implementation the member that was away), Rust proofs crate (`sealed` ops in the refinement search, mutants `late-bind-no-evidence` and `late-bind-seal-ignored` killed). | Argued for the interplay with rotation and succession only through the unbounded proofs' abstraction (expiry is not in their models) and the count argument of SPEC §5.1 4a step 3; not machine-checked with a rotation in TLC beyond `MC_walletp_rot`. **Unrepairable still:** a seal fewer than q non-convicted members can carry (the owner signed a later generation or another transition at an unbound member, against §4 rules 1 and 2), members that never come back (eventual delivery is assumed), a `before` time lock that passed, an exhausted stamp pool at a stamped home. Against a home of older witnesses the request is ignored and nothing is better or worse than before (a rotation still repairs it). The Kani harness for SPEND takes the late bind as a free boolean (`sealed`), so it proves the step is a TLA+ `Spend` or a stutter; that the Rust code checks the seal as specified is by test, vectors and the refinement search only. |
| **C5.** The real Python witness, wallet, standby and network refine the abstract models under randomised adversarial schedules. | `tests/test_conformance.py`, `tests/test_wallet_conformance.py`, `tests/test_succession_conformance.py`; mutated "amnesiac" or non-mirroring implementations are caught (VERIFICATION §3, §3b, §1c). | Coverage of any schedule not drawn. The check is a step-by-step oracle, not a proof; the default runs are short (seconds). Server, persistence and the Rust code are not covered by these tests. The wallet harness does not attack with crafted headers, poisoned dossiers or rogue constellations, and does not exercise W1 to W5 (tested directly instead). |
| **C6.** The Rust witness and standby accept and reject exactly what the Python reference does, byte for byte, on the golden vectors and over HTTP. | `rust/sigil-witness/tests/vectors.json` generated by `gen_vectors.py` and compared in CI with `cmp`; 70 `ed25519_edge` signature vectors (non-canonical S, small-order and mixed-order keys and R, bad lengths) checked for single and batch verification; `tests/integration/test_wire_compat.py` (Python and Rust twins answering about 470 wire cases identically); `bench/interop.py` (mixed constellations). | Parity on inputs outside the vectors. Ed25519 acceptance differs between implementations in the edge cases that matter (Python uses OpenSSL through `cryptography`; Rust uses `ed25519-dalek` `verify`): the 70 vectors pin the known ones, they are not a proof of equivalence. **Batch verification (opt-in) is a known divergence**: a signature with a small-order component can pass the batch and fail single verification (BENCHMARKS "Compatibility notes"); by default it is off. Vectors and the CHANGELOG state that verdicts did not change at the dalek 3 upgrade, but the benchmark and Kani runs below predate it. Python-only components (wallet, validator, desk, auditor) have no second implementation to compare against. |
| **C7.** Rust code relates to the model by bounded proof and exhaustive search. | `rust/sigil-witness/proofs/`: Kani on a transcription of the record logic and on pure parts of the shipped functions, breadth-first refinement search, exhaustive lock, parser, `votes_of_seal` and STATUS enumeration (VERIFY_RUST §1 to §3). 54 of the 64 Kani harnesses complete and run nightly. | The record-logic proofs are about a **transcription** (`model_rust.rs`), not the shipped `witness.rs`; it models only SPEND and RELEASE of a bound or unbound record, so nothing mechanised links the Rust ADOPT, FREEZE, stamps or gossip to the model (VERIFY_RUST §7: golden vectors, including `rotation` scenario M, and the TLA+ models only), and the differential driver and fuzz targets do not generate them. On the **shipped** functions the harnesses cover bounded inputs of pure parts: the contested RELEASE and lone-survivor rules and the choice of outcome, what checked log entries mean, the late-bind field comparison, STATUS selection (small shapes) and its evidence, the time leaves and node step of the lock evaluator. **`verify_seal` is proved by composition** (VERIFY_RUST §2.1) over abstract values; reading the `Json`, `Registry` and membership lookups, the `HashMap` grouping and Ed25519 are outside, and bounds are up to 4 entries or 3 votes. **The JSON parser is proved step by step** (§2.2: one step from any state, inputs of ≤ 6 bytes); the induction over steps is stated, not machine-checked, and building the `Json` is outside. **Not** mechanised: the checks of each log entry (`proves_dead`, signatures), whole locks through `evaluate`. The 10 harnesses that do not complete (`votes_of_seal` over `Json`, 8; the parser as one function, 2) are not run by the workflow (§2.3). `tests/refinement_bfs.rs`: the 150-op variant (521 states, 78,150 transitions) passes in CI, the 171-op variant (6,067 states) runs nightly; the nightly workflow was executed on GitHub once, at 60 s per fuzz target (section 8). |

### 4.4 Fuzzing

| Claim | Evidence | Does **not** establish |
|---|---|---|
| **C8.** Malicious dossiers only ever produce `InvalidDossier`; Rust parsers, locks and proofs do not panic, and batch and single verification agree. | Python: `tests/test_fuzz_validate.py`, `tests/test_validator_limits.py`, `tests/redteam/`. Rust: eight cargo-fuzz targets (`json_roundtrip`, `locks_eval`, `proofs_verify`, `witness_http_body`, `witness_ops`, and, for the router, store-open and bonds-file surface, `server_router`, `store_open`, `bonds_body`); VERIFY_RUST §0 records a manual campaign of 40 minutes per target, 65.0 million executions and one crash (bug 1, fixed), and §4.1 a re-run of all eight on the current tree (10 minutes each, 30.3 million executions, no crash); regression inputs in `fuzz/regressions`; a differential run against the reference (4,000 episodes) in VERIFY_RUST §5. | Absence of crashes beyond the corpus and time run. The 40-minute campaign predates the dalek upgrade, the TLS listener, the operator listener and the desk and bond endpoints; the 10-minute re-run (§4.1) covers the router gates, the bonds file read and the store-open path, not the standby router, the TLS handshake or bodies near the size limits. The nightly workflow (`nightly-verify.yml`, 120 s per target on the schedule) was executed on GitHub on commits da45fad and 3be1757 (60 s per target) and passed; scheduled runs after that are not part of this evidence. No fuzz target exists for the Python desk, auditor, bonds parser, wallet archive reader or TLS paths (they have red-team tests instead). |

### 4.5 Crash consistency and chaos

| Claim | Evidence | Does **not** establish |
|---|---|---|
| **C9.** A witness restarted on its store loses no vote it answered, never has a partial multi-row update visible, and ends in exactly the state before or after the interrupted operation; a stamp is never redeemed twice across a crash and a crash never burns it without serving the request. | Python store: `os._exit` before and after each write statement of SPEND, RELEASE, FREEZE, SETTLE, ADOPT and stamp redemption (96 crash points, also in the DELETE-journal fallback), a torn-WAL truncation test, nine mutants caught (`tests/test_crash_sweep.py`, VERIFICATION §4d). Rust store: failpoints at every store write and commit, three crash models (kill 1,078 points; power-loss emulation dropping unsynced writes 1,027 points; a random torn subset 2,054 points), `init-store` and `keygen` crashed at every step, eight plus two mutants caught, release binary checked free of failpoints (`rust/sigil-witness/tests/crash_sweep*.rs`). Both daemons: SIGKILL bursts against real processes (`tests/integration/test_crash_burst.py`). SQLite journal mode and `synchronous` are read back at open and refused if weaker than WAL+FULL (or DELETE+EXTRA). | That a commit reached the disk of a real machine: the power-loss models emulate redb's storage contract, not a drive or filesystem that lies about fsync; SQLite is not run on a lossy file layer. Stamps are at most once, not exactly once: a stamp whose reply is lost or whose request was refused is gone (WIRE). macOS flushing (`F_FULLFSYNC`, `PRAGMA fullfsync`) is mocked only, never run on a Mac. Multi-witness behaviour is not swept. |
| **C10.** Under injected faults (drops, delays, duplicates, partitions, SIGKILL, clock skew, full disks, Byzantine witnesses and standby members within `f`) the safety invariants hold: no sigil consumed twice, one sealed tid per (sigil, generation), no honest equivocation, no vote lost by a restart. | `tests/integration/chaos/` (`run.py`, `invariants.py`); about 2.1 hours of seeded runs, 1,660 SIGKILLs and 705,000 proxied requests with no safety violation (figures from VERIFICATION §4c, not re-measured here); mutated witnesses and faults beyond `f` are caught. Workflow `chaos.yml` runs nightly. On product head `5d8a8c6` (harness changes only since): 410 plain runs (184 on seed 3; 71 on the harness of that head, 339 on later harness commits, the last 177 on `664c1c4`), 10,957 SIGKILLs, 611 pledge releases, and 41 `--stamps`, 40 `--tls`, 40 `--bonds`, 30 `--evidence` (charter-declared rule 3b), 30 `--refunds` runs: 0 safety violations, 0 `uncertain` S6 entries, 0 anomalies. The old S6 rate of 1 in 130 would have left 410 runs without a hit with probability 4.2% (95% upper bound after 0 in 410: about 1 in 137); the original S6 hit was on older code and its cause is not found, and the unreproduced `STAMPS-paid-order-lost`, `bond-unclaimed` and seed-3 `final-payment-failed` remain unexplained (VERIFICATION §4c, "Chaos round 3"). | Behaviour on a real network, real disks, independent operators or independent clocks (gate A3 says a local chaos run cannot substitute). The recorded figures predate this candidate: **a chaos run on the candidate commit must be attached by the release coordinator** (the nightly workflow is the intended source; it has not been run against this tree by this package's authors). Liveness is observed, not asserted. |

### 4.6 Red team

| Claim | Evidence | Does **not** establish |
|---|---|---|
| **C11.** The first review (7 findings) and the second pass over the stamp desk, bonds, listeners, wallet and limits (15 findings) and the third pass over transport clients, directories, the desk buyer and proxies (6 items) are fixed, each with a regression test that failed without the fix. | AI_THREAT_MODEL §3, §3.1 and §3.2 (which adds a Python/Rust TLS parity table, a dossier cost benchmark and a mutation check of the §3.1 fixes, `tests/test_mutants.py`); `tests/redteam/` and the files named there; a randomised explorer ran about 360,000 witness-level steps and 4,466 wallet-level operations with no violation inside the fault bound and a double spend at `f + 1` as expected (§4 of that document, at an earlier commit). | It is an **internal** review by the authors' tooling: not independent, and not a substitute for gate B3. It reached the places it looked. §3.1 lists what was **not reached**: no desk-side expiry grace; behind a reverse proxy all clients share one starter allowance unless `--trusted-proxy` is set (§3.2); the scrypt cost floor is accepted as is; a claim with `claimer_bps` of 10000 is unsignable; the bonds `dossier` is unsigned (bounded since DOS-1); `deep_confirm` under the desk's wallet lock is heavy for a long history; super-linear dossier shapes were probed but not exhaustively; **§3.2 reached TLS name verification, directory `ca` and `admin` handling and mixed-scheme directories; it did not cover SHA-1/MD5 certificates, revocation, an unsigned desk advert over plain http, or a quote that does not bind the blinded values.** |

### 4.7 Claims about the newer, less-tested features

These have tests but **no formal model**; TLS, stamps and bonds have opt-in chaos modes (§8, VERIFICATION §4c), the rest of the list has no chaos coverage. They are listed
because they are the least exercised parts of the candidate.

| Claim | Evidence | Does **not** establish |
|---|---|---|
| **C12.** Wallet keys are encrypted at rest (scrypt n=2^17, r=8, p=1, then ChaCha20-Poly1305, authenticated envelope); a swapped or stale `keys.json` is refused; backups verify digests and refuse unsafe archive members; one writer at a time per wallet directory (`flock`). | `sigil/wallet_store.py`; `tests/test_wallet_encryption.py`, `test_wallet_lock.py`, `test_wallet_backup.py`; WAL-1, WAL-5, WAL-6 regressions. | Protection of a decrypted seed in process memory, swap or core dumps. Passphrase strength (the KDF cost is fixed, the floor accepted). Resistance to a malicious archive author beyond the entry checks (the digests detect corruption only). Restoring an old backup can make the wallet sign a conflicting transition: this is documented, not prevented. Wallet code is Python only, with no independent implementation. |
| **C13.** Both daemons serve TLS (1.2 minimum), refuse a non-loopback listener without it unless `--insecure-http`, and can serve operator calls on a separate listener; clients verify certificate chain and host name with no skip option. | `sigil/server.py`, Rust `src/server.rs`; `tests/test_tls.py`, `tests/integration/test_tls_interop.py` (Python and Rust interoperate), `test_listener_redteam.py`; TLS-1 fixed. | The edge cases listed under C11 (IP SANs, wildcard, NUL). Certificate renewal (read once at start). Anything about client certificate authentication (not offered). Behaviour behind a terminating proxy. |
| **C14.** Stamps are obtainable only by paying a Sigil asset or from a bounded starter allowance; a purchase survives a kill at any point and never charges twice; a stolen desk token cannot freeze or rotate a witness. | `sigil/desk.py` (states `quoted`, `paying`, `paid`, `delivered`, each written to `desk.db` before the next), `sigil/stampdesk_client.py`; `tests/test_desk*.py`, `tests/test_stamp_multidesk.py` (one payment for n desks and its partial failures, the buyer killed after each step), `tests/integration/test_desk_crash.py` (crash matrix), the `paid_stamps` drill (real desk processes, one desk killed mid-purchase), DESK-1 to DESK-10 regressions and the mutants of `tests/mutants.py` (an output paying two orders, a replay signing other values, a buyer paying before recording its intent). The desk advertisement is signed by the witness key (`sigil/advert.py`, `tests/test_desk_advert.py`, PAID_STAMPS 15.1) and believed only for the constellation whose stamps are bought (`tests/test_desk_constellation.py`), a payment commits to its orders' blinded values (`tests/test_desk_commit.py`, 15.5) and a paid, undelivered purchase is refunded once and never with its stamps (`tests/test_desk_refund.py`, crash-swept, 15.2). The design's one-payment-for-all-desks purchase (PAID_STAMPS C9) is implemented; it was a deviation until this change. | Any formal model of the purchase state machine, or of the many-desks-one-payment states (PAID_STAMPS section 9 lists each decision, tested one by one). Economic soundness (price, starter allowance, abuse by many addresses). A dead or dishonest desk keeps the money: the refund needs a live desk (PAID_STAMPS 15.4), and a payer cannot prove non-delivery to a third party (15.3). A replayed signed advertisement is good for 300 s; an unsigned one from an older witness is taken over https, loopback or by flag; a payment without the order-commitment memo (an older buyer) can still be front-run on plain http. The desk is a single process with a wallet that holds the payments received. |
| **C15.** A bond is a parcel whose lock pays out only on an equivocation proof plus `k` independent auditor signatures; a holder can verify a published bond, and a third party can collect it. | `locks.bond`; `sigil/bonds.py`, `sigil/auditor.py`; `tests/test_bonds*.py`, `tests/integration/test_bond_claim.py`, `tests/integration/test_bond_claim_daemons.py` (the whole path with separate daemon, auditor and CLI processes, Rust and Python peers, a withheld claim past its expiry, forged proofs, wrong payouts, a second claim), the `bond` drill, BOND-1, BOND-3, BOND-4 regressions. | That any real bond exists, is collectible, or has independent auditors. The processes are local, on loopback, with no TLS and one operator for all of them: the drill shows the code path works, not that independent auditors will sign. The accused witness is a purpose-built process (the chaos suite's), not a faulty production daemon. The double spender is library code. Bonds cover equivocation only: not halts, censorship, charter forks, or key compromise (BONDS §7); a bond within 90 days of its unbond time is claimable only for an equivocation attested earlier (BONDS §11). Bonds cover equivocation only: not halts, censorship, charter forks, or key compromise (BONDS §7). The exposure figure is a holder-side estimate, not network enforcement. |

### 4.8 What nothing here establishes (VERIFICATION §5, restated)

* Liveness, availability, censorship resistance and recovery in bounded time.
* Correctness of the code itself: "bug-free" is not claimed for any component.
* BLAKE2b, Ed25519, RSA-FDH and the canonical encoding as primitives.
* The server, networking and concurrency (`server.py`, `gossip.py`, `witnessd.py`) by any formal method.
* Swaps between two processes (excluded; fair exchange is unsolved: VERIFICATION §5).
* The protocol under a post-quantum adversary. Ed25519 forgery would let an attacker spend any parcel and forge any vote (V1_SCOPE §3.3).
* That `<= f` Byzantine witnesses per home is a realistic assumption for any named operator set (V1_SCOPE §3.4: independence cannot be checked by code).

## 5. Findings history

Every item is fixed unless the status says otherwise. Sources are cited so each
can be re-read with its reproduction.

### 5.1 Threat-model review ([AI_THREAT_MODEL.md](AI_THREAT_MODEL.md) section 3)

| ID | Severity | Summary | Status |
|---|---|---|---|
| BUG-1 | Critical | A warm verifier cache skipped re-hashing a cached transition: a payer reusing a public ancestor tid with a forged body could mint from nothing. | fixed (cached ids re-checked); `Finding1Conservation` |
| BUG-6 | High | A proof-only bond could be claimed by the equivocator first. | fixed (`locks.bond`: proof plus k-of-n auditors); `Finding6BondSelfClaim` |
| BUG-5 | Medium-High | A counter-party could bind one swap input and vanish; no death proof existed. | fixed (kill switches); swaps are excluded from v1 anyway |
| BUG-4 | Medium | `deep_threshold` applied per parcel, evaded by splitting. | fixed per payment total per asset; per-counter-party windows **not done** |
| BUG-2 | Medium | A lying STATUS induced an honest owner to bind twice; the coin was CONTESTED after rotation. | fixed (settled by seal) |
| BUG-7 | Medium | ADOPT multiplied evidence logs by the number of signers (8 to 8,192 entries after six rotations). | fixed |
| BUG-3 | Low | A malformed non-dict `unlock` raised instead of `Rejected` in-process. | fixed |
| (unnumbered) | | Dossier merge poisoning, a default trust policy accepting a payer's rogue home, a lock `any(sig(payee), sig(payer))` accepted as payment. | fixed by the wallet work (also W1 to W3b below) |
| Resource pass | | Unbounded SPEND size, 14,000-witness charter in one gossip message, no connection caps, no rate limit by default. | fixed (admission control, caps; AI_THREAT_MODEL §2.6) |

### 5.2 Second red-team pass (AI_THREAT_MODEL section 3.1): 15 findings, all fixed

| ID | Severity | Where | Summary |
|---|---|---|---|
| DESK-8 | High | `stampdesk_client.py` | A coin with history in a constellation the desk does not trust was paid, then refused. |
| BOND-4 | High | `auditor.py` | An auditor signed one transition per bond for ever; a withheld claim blocked slashing until unbond. |
| BOND-3 | Medium-High | `bonds.py` | A bond homed at a clone constellation over the same witness keys verified as independent. |
| WAL-5 | Medium-High | `wallet_store.py` | A replaced `keys.json` was loaded silently. |
| DESK-9 | Medium | `stampdesk_client.py` | A quote with seconds left was paid, then refused as expired (`PAY_MARGIN` 60 s). |
| BOND-1 | Medium | `wallet.py` | Junk votes evicted the first of two conflicting votes from the 100,000-entry index. |
| DESK-3 | Medium | `desk.py` | Each purchase taught the desk up to 64 stranger constellations. |
| DESK-4 | Medium | `desk.py` | Unpaid quotes left keys in the desk wallet for ever. |
| DESK-6 | Medium | `desk.py` | 16 MiB bodies read before the purchase was known to exist (64 MiB budget added). |
| TLS-1 | Medium | Rust `server.rs` | `/v0/%73ettled` passed the public listener's operator-method gate. |
| DESK-1 | Low-Medium | `desk.py` | Concurrent quotes exceeded the open-quote cap (21 against 4). |
| DESK-5 | Low-Medium | `desk.py` | The desk's own bounds differed from the validator's. |
| WAL-1 | Low-Medium | `cli.py` | A sparse tar member in `restore` caused an uncaught `MemoryError`. |
| DOS-1 | Low-Medium | `cli.py` | `claim-bond --bond` parsed a stranger's dossier with no limits. |
| WAL-6 | Low | `cli.py` | A non-UTF-8 passphrase file leaked a byte and its position. |

### 5.2a Third red-team pass (AI_THREAT_MODEL section 3.2): 5 findings fixed, 1 feature added

| ID | Severity | Where | Summary |
|---|---|---|---|
| DESK-10 | Medium | `stampdesk_client.py` | A paid order was resumed against whatever desk the witness advertised, whoever signed the quote. |
| TLS-2 | Medium | `server.py` | Python clients accepted a CN-only certificate with no SAN; Rust did not. |
| NET-1 | Low-Medium | `server.py`, `probe_url.rs` | Ambiguous member URLs (user info, backslash, whitespace, zone id, empty port) accepted. |
| NET-2 | Low-Medium | `server.py` | Directory `admin` map: https member with http admin URL, unmatched or duplicate entries. |
| NET-3 | Low | `server.py` | An unusable directory `ca` was accepted at load. |
| PROXY-1 | Low-Medium | both daemons, desk | `--trusted-proxy CIDR` with `X-Forwarded-For`, so clients behind a proxy are not one bucket. |

### 5.3 Formal-verification findings (VERIFICATION section 4)

| ID | Summary | Status |
|---|---|---|
| Bug 1 | ADOPT re-opened a consumed generation after an owner equivocated (double spend across rotation). Found by TLC (`MC_rot_mutant`). | fixed (contested records); `RotationRegressionTests` |
| Bug 2 | FREEZE signed any number of successor charters (charter fork). | fixed (binds one successor) |
| Bug 3 | ADOPT inherited a lone binding below a sealed higher generation (double spend). Found by the unbounded proof. | fixed (SPEC §5.4; vector `rotation_top`) |
| Bug 4 | The same rule framed an honest re-used key (manufactured equivocation proof). | fixed |
| Succession review | The mirror-ack gate failed open when a witness's registry lacked its own charter version. Found by reviewing code against the proved rules. | fixed (Python and Rust); charter chains now persisted in the store |
| Compaction review | Three SETTLE flaws (forgeable certificate overwriting a record; rewinding a binding; freezing an honest input with a forged foreign seal). | fixed; `MC_ckpt_settle*_mutant` configurations |
| Release certificates | Three safety defects in the drop rule of SPEC §5.8: any certificate dropped (two seals of one coin); a member certified what it had once held (a dead sealed transition, then two spends); a certificate of a later version let a late adopter of a superseded version drop its binding and seal a transition that had a death proof. | fixed (final form and veto; history rule; version condition). Proved: veto, history rule, version condition as separate theorems. Their composition into one seal per coin is argued and checked on small instances only |
| Proof-found draft error | Four frame steps quantified evidence over the version set (nine obligations failed). | a defect in the proof text, fixed |

### 5.4 Wallet findings W1 to W10 (VERIFICATION section 4b), all fixed

| ID | Severity | Summary |
|---|---|---|
| W1, W1b | critical | Trust policy not persisted; default trust was every constellation in the registry, which gossip fills with anyone's genesis chains (counterfeit by planting a one-witness constellation). |
| W2 | critical | CLI wallets were created with no trust policy. |
| W3 | high | A received dossier overwrote the wallet's own transitions and seals. |
| W3b | high | A parcel was accepted if its lock merely mentioned one of our keys (payer claws back). |
| W4 | high | `authorise` did not check header generation: two tids signed for one (sigil, generation). |
| W5 | high | No check that `header.body = H(body)` (swap: signed one body, shown another). |
| W6 | high | A failed seal or crash mid-seal dropped the header; the input froze for ever. |
| W7 | medium | No save point between `authorise` and the first request (library path). |
| W8 | medium | `abort` required a quorum of releases; a betrayed input could freeze for ever. |
| W9 | medium | A legitimately released pledge plus one Byzantine bind made the sigil CONTESTED after rotation. |
| W10 | low | Two parcels paid to one address were both credited. |

Also noted there and not closed by a code change: STATUS answers are
unauthenticated, so rule-3 releases and deep confirmation are only as strong as
the transport.

### 5.5 Integration and chaos findings (VERIFICATION section 4c)

Nineteen rows in the first table and eight in the
second round, none a safety violation of the witness protocol, all fixed with
regression tests. Notable: the CLI could not spend in a home with a committee;
a spent payment was re-credited while its home was mostly down; a malformed
STATUS or junk reply from one Byzantine witness crashed honest wallets and
standby probes; a pledge released under SPEC §4 rule 3 came back after a
succession; a failed succession attempt fenced a minority and halted a live
home; one Byzantine snapshot with a non-portable value made every Rust adopter
refuse a handover; `sigil pay` killed between sealing and writing its file lost
the payment. The full tables are in VERIFICATION §4c.

### 5.6 Rust witness findings (VERIFY_RUST section 6), all fixed

| ID | Severity | Summary |
|---|---|---|
| Rust 1 | Low-Medium | Remote panic in the JSON parser on `\u` followed by non-ASCII bytes. |
| Rust 2 | Low | `quorum(0) = 0`: an empty charter accepted unsigned seals (fixed in both implementations). |
| Rust 3 | High (availability) | One deep but accepted SPEND made the store unloadable, so the witness never restarted. |
| Rust 4 | Medium (DoS) | Equivocation-lock evaluation cost `#nodes x #proofs` signature checks (both implementations; capped at 64 proofs). |
| Rust 5 | Low | Floats on an exact decimal tie were encoded differently from Python, so hashes differed. |
| Rust 6 | Low (latent) | A `frozen` entry stored as a successor hash loaded as not frozen. |

None let an honest Rust witness sign two tids at one (sigil, generation)
(VERIFY_RUST §6).

## 6. Where residual risk is highest (project's own ranking)

This is where the project would direct audit effort first. It is derived from
the documents and the code, not from an outside review; the order reflects
(consequence if wrong) times (how little independent evidence exists).

1. **Cross-implementation signature and encoding parity.** The Python reference
   (OpenSSL via `cryptography`) and the Rust witness (`ed25519-dalek` 3
   `verify`, non-strict) must accept the same signatures, and both must hash the
   same canonical bytes. A divergence lets a mixed constellation split on one
   vote or one proof, and `HonestNoEquiv` and the proofs assume one meaning of
   "valid". Evidence is 70 edge vectors and the golden vectors; the batch path
   diverges by design and is off by default. Review `sigil/encoding.py`,
   `sigil/crypto.py`, Rust `json.rs` and `crypto.rs`, and the rule "Rust may
   refuse what Python accepts, never the reverse" (BENCHMARKS "Compatibility
   notes"). The dalek upgrade is recent and Kani and the fuzz campaign have not
   been re-run on it.
2. **Rotation and succession code against the proved models.** The three
   TLAPS proofs are the project's strongest evidence, and they hold for the
   models. The distance between model and code is where four real bugs were
   found (Bugs 1 to 4) and one more by review (the fail-open mirror gate). The
   code deliberately stores less evidence than the model, and compaction rests
   on a paper argument. Review `Witness.adopt`, `Witness.freeze`,
   `classify_evidence`, `Standby`, `_install` in `sigil/network.py` and
   `sigil/server.py`, and the refinement arguments in VERIFICATION §1c and §2.
3. **The stamp desk payment state machine.** New, Python only, handles money
   and blind signatures, and has no formal model. A purchase moves
   `quoted`, `paying`, `paid`, `delivered` with crashes between steps; a
   mistake loses a buyer's payment or sells stamps for free. Fifteen
   red-team findings touched the desk and bonds. Review `sigil/desk.py`
   (`_take_payment`, `_forget_stale_quotes`, the quote and purchase locks),
   `deskd.py`, and the buyer's `Buyer.run` and `_pay_group` in `stampdesk_client.py` (one transition per asset with one output per desk; the intent and pledge are saved before the seal; a payment's history is kept until every desk it paid has delivered). The blind
   RSA signing path (`sigil/stamps.py`, Rust `stamps.rs` on `num-bigint-dig`)
   takes an attacker-chosen blinded value under the stamp private exponent.
   VERIFY_RUST §7 records that signing is not constant time (Python `pow`,
   Rust `num-bigint-dig` `modpow`) and argues that only the client's own
   blinded value is involved; no independent review of that argument exists.
4. **Bond claim and auditor logic.** Now run end to end against real
   processes on one machine (`tests/integration/test_bond_claim_daemons.py`, the
   `bond` drill), but never with independent operators, TLS or real value. The
   auditor signs
   money-moving transitions on its own state (`auditor.db`); BOND-4 changed
   that state machine (signed rows now carry `expires`, a second claim is
   signed after `expires + 120 s`). Review `sigil/auditor.py` `_sign`,
   `sigil/bonds.py` `verify_bond`, `locks.bond`, and the safety argument in
   AI_THREAT_MODEL §3.1 BOND-4 (clock lag larger than the skew only costs
   liveness). Also review `Auditor._attested_time` and the horizon rule built on
   it (BONDS §11): the unbond horizon is judged at the earliest vote time that
   `f + 1` members other than the accused attest, never at a time in the
   accused's own votes.
5. **Wallet key handling and backup.** Wallet keys are the money. New since the
   last review: encrypted `keys.json`, the lock, backup and restore, and the
   keys-swap check. Review `sigil/wallet_store.py` (envelope, atomic replace,
   `key_ids`), `cli.py` (`_read_archive`, `cmd_restore`, passphrase sources),
   and the documented restore hazard (an old backup makes the wallet forget
   pledges). Memory handling of decrypted seeds is not assessed.
6. **Store initialisation and the lost-store procedure.** The protection against
   an amnesiac witness is now a refusal to start from a missing, empty or
   foreign store, plus the rule "never run `init-store` on a lost store". The
   refusal cannot tell a stale backup from the current store, and an operator
   running `init-store` on the lost path defeats it (the local drill records
   this as a finding). Review `witnessd.py` and Rust `main.rs` (`init-store`,
   the `init` marker, legacy stores counting as initialised when they hold a
   joined identity), and [OPERATOR_TESTNET.md](OPERATOR_TESTNET.md) "Lost
   store". More than `n - q` lost stores has no protocol recovery.
7. **TLS name verification and listener separation.** Red-teamed in
   AI_THREAT_MODEL §3.2 with throwaway CAs (57 hostile-certificate cases run
   against every Python client and the Rust prober, one shared table; the two
   differences it used to list (IDN and trailing-dot hosts) are resolved by one rule in both stacks, WIRE.md "Client verification"; the Python context sets the 3.13-only strict and no-partial-chain defaults explicitly, so verdicts do not depend on the interpreter); CN-only acceptance in the
   Python clients was found and fixed). Not covered: SHA-1 and MD5 certificates,
   revocation. The operator listener split is a
   gate on method names; review `gate_operator_calls` and `plain_method_path`
   in `server.rs` and the Python equivalent. Python TLS is OpenSSL through
   `ssl`; Rust is `rustls` with `ring`: two independent implementations of
   chain and host-name checking sit behind one wire description.
8. **Liveness, unproved.** No proof or bound says the protocol makes progress.
   Known permanent stops: a committee that loses its quorum, a home with more
   than `n - q` unreachable members, and an owner who equivocated leaving a
   sigil contested (Bug 1 fix, "cost is liveness"). Dead-man timing (SPEC §5.5
   L1 to L3) is argued and tested, not proved.
9. **Economic parameters, measured only in a sandbox.** Stamp price, starter
   allowance, bond size, auditor count and independence, and the 0.5 haircut in
   the exposure rule are proposals. [ECONOMICS.md](ECONOMICS.md) is a worksheet.
   The costs behind them were measured once, on a shared 4-vCPU sandbox that was
   90% busy ([BENCHMARKS.md](BENCHMARKS.md), `bench/results.json`): a stamp
   costs a witness about 1.2e-5 dollars to sell and honour, nearly all of it
   storage; a Rust core absorbs 28 000 to 50 000 unpaid rejects a second and
   sells 217 stamps a second; the starter allowance and the 20-requests-a-second
   limit were judged against those figures without a change
   ([design/PAID_STAMPS.md](design/PAID_STAMPS.md) section 14), and a worked bond
   scenario shows a $25 000 bond per witness deterring the assumed flow only at
   31 witnesses ([design/BONDS.md](design/BONDS.md) section 12). The dollar
   figures rest on assumed prices of compute, disk and the asset, and on an
   assumed detection time; the stamp cost probe has not been run on target
   hardware. Bonds cover equivocation
   only. A corrupt quorum's cheapest double spend needs `2q - n` witnesses and
   nothing in the code prices that against the value at a home.
10. **Deep confirmation is optional.** Long-range forgery by retired keys is
    only detected when `deep_threshold` is set or the ancestry crosses a
    succeeded version; STATUS replies are unauthenticated. Review
    `Wallet.deep_confirm` and the defaults in V1_SCOPE §5.3.

## 7. How to reproduce every check

Run from the repository root at the tagged commit. Times are the documents'
estimates, not measured here.

### Python unit suite, lint, dependency audit

```sh
pip install cryptography
python3 -m unittest discover                 # CI: 3.10, 3.12, 3.13 (the integration suite is excluded)
python examples/demo.py                      # CI runs it too
pip install ruff && ruff check .             # rule set in pyproject.toml
pip install pip-audit
pip-audit -r <(python -c 'import tomllib;print("\n".join(tomllib.load(open("pyproject.toml","rb"))["project"]["dependencies"]))')
```

### Rust

```sh
cargo build --release --locked --manifest-path rust/Cargo.toml
cargo test  --release --locked --manifest-path rust/Cargo.toml
cargo test  --release --locked --manifest-path rust/sigil-witness/proofs/Cargo.toml --test bugs
cargo test  --release --locked --manifest-path rust/Cargo.toml -p sigil-witness --test crash_sweep --test crash_sweep_init   # crash sweeps, about 5 min (SIGIL_CRASH_FULL=1: all targets)
cargo clippy --locked --manifest-path rust/Cargo.toml -- -D warnings
cargo install cargo-audit --locked && cargo audit --deny yanked --file rust/Cargo.lock   # and rust/sigil-witness/{proofs,fuzz}/Cargo.lock
PYTHONPATH=. python rust/sigil-witness/tests/gen_vectors.py | cmp - rust/sigil-witness/tests/vectors.json   # golden vectors
python3 bench/interop.py                                                                                      # Python wallet against Rust processes
```

### Formal models

```sh
formal/check.sh                         # base TLAPS proof, all default TLC configs and mutants (about 8 min)
SIGIL_ROT_PROOF=1 formal/check.sh       # + rotation proof and its TLC instances (tens of minutes)
SIGIL_SUCC_PROOF=1 formal/check.sh      # + succession proof (about 20 min)
SIGIL_WALLET_PROOF=1 formal/check.sh    # + wallet-guard proof (about 10 min)
SIGIL_LATE_PROOF=1 formal/check.sh      # + late bind under rotation and release certificates (about 20 min)
SIGIL_CERT_CHECK=1 formal/check.sh      # + further release-certificate instances, TLC only (CI job certificate-check)
SIGIL_TLC_EXTRA=MC_proofs.cfg formal/check.sh           # opt-in instances; also MC_wallet_big.cfg
SIGIL_SKIP_TLAPS=1 formal/check.sh MC_wallet.cfg MC_wallet_gen_mutant.cfg   # one TLC pair
python -m unittest tests.test_conformance tests.test_succession_conformance tests.test_wallet_conformance
SIGIL_CONFORMANCE_SEEDS=120 SIGIL_CONFORMANCE_STEPS=150 python -m unittest tests.test_conformance.ConformanceTests
SIGIL_SUCC_SEEDS=60 SIGIL_SUCC_STEPS=80 python -m unittest tests.test_succession_conformance
SIGIL_WALLET_SEEDS=80 SIGIL_WALLET_STEPS=80 python -m unittest tests.test_wallet_conformance
```

Needs Java 11 or newer (CI: 21); the proofs run on Linux x86_64 only, and
`formal/check.sh` fails closed if the pinned tlapm build is replaced upstream
(VERIFICATION §6 explains the re-pin policy).

### Integration, soak, chaos, crash

```sh
cargo build --release --locked --manifest-path rust/Cargo.toml
SIGIL_REQUIRE_RUST=1 SIGIL_SOAK_SECONDS=180 python -m unittest discover -v -s tests/integration -t .   # all of the CI integration job (its three parts split this: tests/ci_parts.py)
SIGIL_SOAK_SECONDS=1800 python -m unittest tests.integration.test_soak                               # long soak
python -m tests.integration.chaos.run --seeds 1-10 --minutes 60 --out chaos-stats.json               # chaos.yml's long run
python -m tests.integration.chaos.run --seeds 1-70                                                   # a longer run
for i in $(seq 1 40); do python -m tests.integration.chaos.run --seeds 3 --out s3-$i.json; done      # the S6 soak (one file per run, resumable)
python -m tests.integration.chaos.run --seeds 1-5 --tls --out chaos-tls.json                          # opt-in modes: HTTPS everywhere, rogue certificate
python -m tests.integration.chaos.run --seeds 1-5 --stamps --out chaos-stamps.json                    #   stamp desks, purchases under kills
python -m tests.integration.chaos.run --seeds 1-5 --bonds --out chaos-bonds.json                      #   bonded witnesses, auditors, an equivocator, claims
python -m tests.integration.chaos.run --seeds 1-3 --tls --stamps --bonds --out chaos-all.json         #   all three together
python -m tests.integration.chaos.run --seeds 1-5 --evidence --out chaos-evidence.json                    #   charters declare evidence:true, a fabricating Byzantine member
python -m tests.integration.chaos.run --seeds 1-5 --refunds --out chaos-refunds.json                      #   --stamps plus desk refunds under kills
python -m unittest tests.integration.chaos.test_chaos.TlsMode tests.integration.chaos.test_chaos.StampsMode tests.integration.chaos.test_chaos.BondsMode   # the modes' smoke and mutation tests
python3 -m unittest tests.test_crash_sweep tests.test_durability_platform tests.test_validator_limits                               # crash sweep, validator limits
SIGIL_CHAOS_RUST_MUTANTS=1 python -m unittest tests.integration.test_crash_burst                     # Rust mutants (VERIFICATION §4d)
```

Environment knobs are listed in `tests/integration/__init__.py`.

### Red team, fuzz, Kani

```sh
python3 -m unittest tests.redteam.test_redteam tests.redteam.test_desk_redteam \
    tests.redteam.test_bonds_redteam tests.redteam.test_wallet_redteam \
    tests.redteam.test_transport_redteam tests.redteam.test_desk_client_redteam \
    tests.test_tls_names tests.test_trusted_proxy tests.test_mutants              # fast regressions
python3 -m tests.redteam.runner                                                   # long explorer run (SIGIL_REDTEAM_* knobs)
cd rust/sigil-witness
cargo run --release --manifest-path proofs/Cargo.toml --bin gen_seeds -- fuzz/corpus
fuzz/run.sh 120                                                                   # nightly toolchain, cargo-fuzz; eight targets, as nightly-verify.yml
cd proofs && ./kani.sh --completing                                               # the completing harnesses, as nightly-verify.yml runs
SIGIL_BFS_NO_LATER=1 cargo test --release --test refinement_bfs                   # exhaustive search, the variant CI runs (the nightly job drops the variable)
```

### Drills and operator checks

```sh
python -m testnet.drills --out drills.json            # payment, same-store restart, lost quorum, wallet backup/restore, lost store
python -m testnet.drills --out drills.json --two      # plus a cross-constellation payment
python -m testnet.preflight --registry registry.json --directory directory.json --require-tls --report-json preflight.json
SIGIL_COMPOSE_SMOKE=1 python3 -m unittest -v tests.integration.test_daemon_ops.DockerComposeTests   # needs Docker
python3 research/stamp_cost_probe.py --count 100 --stamp-bits 2048                # one input to gate B2
python3 research/economics.py scenario.json
```

The paid-stamps drill is `python -m testnet.drills --out FILE --only paid_stamps` (a testnet started with `testnet.up --stamps`: a desk process per stamped witness; starter allowance, one payment for four desks, a desk killed mid-purchase and resumed).
The bond claim drill is `python -m testnet.drills --out FILE --only bond` (its
commands are listed in [OPERATOR_TESTNET.md](OPERATOR_TESTNET.md) "Witness bonds" and a test
keeps the two equal); `tests/integration/test_bond_claim_daemons.py` runs the same flow with Rust and Python
daemons. Benchmarks: BENCHMARKS.md "How
to reproduce". CONTRIBUTING.md lists the day-to-day subset.

## 8. Known unexecuted items

Each of these is a statement that the project has **not** done something. Do
not infer that it works.

* **Images, compose files and systemd units are executed only by the `containers` CI job.**
  That job (`.github/workflows/test.yml`; scripts in `deploy/tests/`, summary in deploy/README
  "What is tested") builds `Dockerfile` and `Dockerfile.rust`, runs the four-witness compose
  lifecycle (payment, SIGKILL, down and up, a deleted data volume is refused and not re-created),
  the Rust image with TLS and an admin listener, `deploy/compose/docker-compose.witness.yml`, and
  the Rust systemd unit on a hosted runner (`init-store`, start, restart, SIGKILL, lost store). Until
  that job has passed on the candidate commit, treat all of it as unexecuted. Even then the
  Python unit is verified statically only, and nothing was run on an operator's own host, kernel,
  certificate authority or monitoring: the hardening options may still break a daemon there.
* **`nightly-verify.yml` was executed on GitHub once, on a pull request.** On commits
  da45fad and 3be1757 both jobs passed: the fuzz job ran all eight targets for 60 s each
  with no crash, and the Kani job ran the five harnesses that then completed, all successful
  (VERIFY_RUST §2 and §4.1 record the same commands run by hand). That pull-request trigger
  has been removed; the workflow now runs on the schedule (120 s per target) and on
  `workflow_dispatch`, and the 60 s run is the only GitHub evidence attached to this
  version. It runs `./kani.sh --completing`, 54 harnesses today, so all but those five, and
  the `bfs` job, were added since; this package has no record of them running on GitHub (they were
  run locally, VERIFY_RUST §2 and §3.1). The 10 harnesses that do not complete (`votes_of_seal` over
  `Json`, the parser as one function) are not run by it.
* **The bond claim has been run against real processes, on one machine only.**
  `tests/integration/test_bond_claim_daemons.py` and the `bond` drill run it
  with `witnessd` and `sigil-witness` daemons (a bond home of its own), an
  equivocating witness process, three `sigil.auditor` processes with the
  secure defaults and CLI wallets with encrypted keys. Not done: independent
  auditors or operators, TLS or non-loopback addressing, a faulty production
  daemon as the equivocator (the process is the chaos suite's), a double spender
  other than library code, equivocation seen by victims who never compare
  notes (detection needs one wallet to see both votes: BONDS §5.1), and a drill
  by the external parties gate B2 asks for.
* **Chaos coverage of TLS, paid stamps and bonds is local and opt-in.** The fault-injection harness
  has three opt-in modes (`--tls`, `--stamps`, `--bonds`, combinable; VERIFICATION §4c): the whole cluster over
  HTTPS under a throwaway CA with separate operator listeners and a witness answering with an untrusted
  certificate; stamp desks (real `sigil.deskd` processes) and buyers killed and restarted mid-purchase; bonded
  witnesses, three auditor processes, an equivocator and claimers killed mid-claim. Each invariant has a
  mutation test showing it fires. What this does not establish: the faults are injected by proxies and
  signals on one machine, not by a network, an operator or a certificate authority; the equivocator and the
  double spender are the harness's; a claim blocked by an earlier unfinished one (BOND-4) is released by moving
  only the auditors' and claimers' clocks (the real wait is 12 minutes); liveness after the faults stop is
  observed with bounded waits, not asserted. Reproduce: see "Integration, soak, chaos, crash" below. The runs
  recorded for this candidate are in CHANGELOG ("Added", chaos modes) and are not a substitute for the
  nightly run on the candidate commit.
* **Stamp cost and economics have not been measured on target hardware.**
  `research/stamp_cost_probe.py` and `rust_stamp_cost_probe.py` exist and are
  unit-tested; no pilot-hardware numbers exist. The published benchmarks
  measure votes without stamps, were taken before the dalek upgrade, and use
  batch verification for the Rust "batch" columns.
* **The paid-stamps flow has been run against real processes on one machine only** (`testnet.up --stamps`,
  the `paid_stamps` drill, `tests/integration/test_stamp_desk.py`): loopback, no TLS, one operator for
  witnesses, desks and the treasury, Python desks. Not done: independent desk operators, a desk behind a
  reverse proxy with `--trusted-proxy` in the drill (that path has its own test, `tests/integration/test_trusted_proxy.py`),
  pricing measured anywhere but in the noisy sandbox described next. A refund from a live desk exists (PAID_STAMPS 15.2); a dishonest or dead desk cannot be made to refund (15.4).
* **Stamp cost and economics have been measured only in a noisy sandbox, not on
  target hardware.** `research/stamp_cost_probe.py` and
  `rust_stamp_cost_probe.py` exist and are unit-tested; no pilot-hardware
  numbers exist. BENCHMARKS.md was rewritten against the current tree (TLS, the
  dalek 3 upgrade, single verification by default, stamps, the desk, the reject
  path, dossier memory, store growth and cold start; `python3 bench/run_all.py`).
  It states that the machine was shared and loaded (load average 10 to 16, all
  four CPUs 93% busy), so its throughput figures are lower bounds; its CPU per
  request is stable to about 10%. One thing is not reproducible: the 600 s
  soak table (kept, marked stale). The memory-store HTTP row, briefly dropped
  because `--unsafe-memory-store` witnesses had stopped joining a constellation,
  is measured again.
* **A chaos run, a full integration run and the formal run on the candidate
  commit** have to be produced by the release coordinator. The chaos and suite figures for head 473b4ed
  are in the next bullet (and VERIFICATION §4c, "Final-head verification"); the formal run is not part of it.
* **Final-head chaos soak and suites (commit 473b4ed plus one harness fix; one machine, 4 cores, runs one at a
  time, no suite in parallel).** 120 plain runs (seed 3 seventy times, seeds 1 to 50 once each, so seed 3 71
  times; 3,298 SIGKILLs, 5,856 operations): **0 violations, 0 anomalies, 0 `S-` kinds**, in particular no
  `S6-release-despite-prior-vote`. Statistical reading: that invariant fired once in about 130 plain runs before
  the fail-closed `unpledge_if_unbound`, and its original path is unproven. With 0 hits in 120 runs, a base rate of
  1 in 130 would still give 0 hits about 40% of the time (0.992^120), so this is **weak evidence the rate fell,
  not proof**; it would take about 400 clean runs to be 95% sure a 1-in-130 rate is gone. The deterministic
  coverage is `tests/test_pledge_release_currency.py`. Liveness entries (not violations): `known:swap-unfinishable`
  in 27 of the 120 runs (all of the documented class; no payment lost); `status-sweep-failed`
  (`Rejected('witness not active')` from a successor-committee member that never activated, in 2 seed-3 runs where the succession did not complete) was a **harness bug**, now fixed (the operator client lacked the verified local chain, so a give-up left the successor members unretired; a restart racing the retirement could revive one; VERIFICATION §4c); `pledge-unsettled` once at `--tls` seed 4 after a failed succession was also a harness bug (the harness abandoned a successor some standby members had signed, which SPEC §5.5 says must be completed; the wallet's fail-closed release was correct). Both reproduced deterministically in `test_chaos.FailedSuccession`; plain seed 3 20 runs and `--tls` seeds 3 and 4 three runs each afterwards: none recurred; state and operator guidance for a halted home are in SPEC §5.5; one `uncertain` entry `S6-vote-order-uncertain` in one run (five records, one release): the vote was first observed
  after the owner's renewed authorisation and the wallet's own STATUS sweep showed no vote at any of the five
  members, and the clock has one-second resolution, so the order is consistent with a legitimate later vote but
  is not proven from the log. **Follow-up (head after bc3c622):** the harness now orders S6 by event sequence and
  attributes each vote to the authorisation that created it, keeps the whole run directory on any safety entry, and
  a read of every path that drops or loses a pledge found one hole (a renewal during the release sweep was deleted with
  the old pledge), fixed fail-closed with a test that fails before. 400 further plain runs (200 of seed 3, 121 distinct
  seeds, 800 pledge releases, each ordered; 103 on bc3c622, 297 on d332b2a whose `sigil/` differs only in two error
  messages and the stamp desk; none on the later payer seal top-up): 0 violations, 0 uncertain. (1 - 1/130)^400 =
  0.046, so a rate of 1 in 130 is rejected at about 95%; the soak bounds the rate, it does not prove the original hit
  gone, and that hit's path stays unproven. Run 43 (`payment-undelivered`, deep confirmation refused on a contested record
  after a succession) is the documented "only the aborter holds the proof" property (inferred, wallets not kept);
  run 170's seal short of a quorum had a convicted member (correct refusal). VERIFICATION §4c has the detail. Modes: `--tls` seeds 1 to 5, `--stamps` 1 to 5, `--bonds` 1 to 5 and `--tls
  --stamps --bonds` 1 to 10: 0 violations and 0 anomalies in 25 runs. `--bonds` 1 to 5 were all clean (the 19
  `payment-undelivered` once seen on seed 1 did not recur, so no control was needed), and `STAMPS-paid-order-lost`
  did not recur. One non-`known` liveness entry was open when that run ended (`pledge-unsettled` at `--tls` seed 4, above: since found to be a harness bug and fixed) besides **`bond-unclaimed`, seed 9 of
  `--tls --stamps --bonds`** (2 of 2 runs): root cause found, a harness gap, not a product defect. Seed 9 draws
  `skew="none"`, so no clock shim was built, so the mode could not move the auditors' clocks past the unfinished
  claims (`warps` 0) after three claimers got one auditor each to sign three different claims (a three-way split,
  BOND-4 by design: 12 minutes). Fixed in the harness (the shim is built whenever `bonds` is on; no skew is applied
  unless the run draws one) with `BondsMode.test_bonds_without_clock_faults_can_still_warp_past_a_blocking_claim`
  (fails without the fix); the rerun of seed 9 with the fix was clean but did not need a warp, so the warp path
  itself is not re-exercised by it. Suites on 473b4ed: `python3 -m unittest discover` 917 tests OK (851 s);
  `python3 -m unittest discover -s tests/integration -t .` 200 tests OK, 3 skipped (2,183 s);
  `python3 -m unittest tests.integration.chaos.test_chaos` 50 tests OK, 1 skipped (1,116 s). Not done: runs on a
  second machine or with other CPU counts, more than 120 plain runs, a root cause for `pledge-unsettled` and
  `status-sweep-failed`.
* **Chaos open items re-examined (VERIFICATION §4c, "Chaos open items re-examined").** On this code: 186 plain runs
  (92 of seed 3), 64 `--stamps`, 63 `--tls`, 52 `--bonds` (72 / 27 / 27 / 16 of them on the merged integration head);
  **0 S-class violations, 0 S6 `uncertain`, 0 anomalies in the plain runs** (322 pledge releases, 5,338 SIGKILLs). That is
  fewer than the 300 aimed at: 0 hits in 186 rejects a rate of 1 in 62 at 95% but **not** the old 1 in 130 (it would show
  0 hits 24% of the time); the original S6 hit is **still not reproduced and its cause not found**. Proven this round
  (deterministic tests): the residual "seal lacks a quorum of valid votes" (a seal of exactly a quorum of votes counting a
  later-convicted member, a member that never bound, authorisation expired) now has its own class
  `known:seal-short-by-conviction` with a strict detector (it fires in about 3% of plain runs, so it is a real, documented
  liveness weakness, not a rarity; **closed since by the late bind of SPEC §5.1 step 4a, row C4b**); run 43's deep-confirmation refusal is correct and heals only by the aborter's proof.
  Harness defects found and fixed: a desk armed with a crash point that stayed dead through the settle (a possible, not proven,
  cause of `STAMPS-paid-order-lost`), a stamps pool starved by recovery re-seals, `S3-inflation` counting a swap one party never
  finalised, a refused final payment repeated until the wallet had no funds, a port race at process start. Still unexplained:
  `bond-unclaimed` (not reproduced in 52 runs), one `final-payment-failed` at plain seed 3, the original `STAMPS-paid-order-lost`.
* **`STAMPS-paid-order-lost`: one hit, not reproduced, root cause NOT found (open).** One `--tls --stamps --bonds`
  run (seed 1, code before the final head; the product code of the stamp desk, client and wallet is unchanged
  since) ended with a CLI buyer's paid order unfinished after the faults stopped and every order was resumed. Work
  done: the buyer's and the desk's durable state at every step and a verdict per crash point is in
  `docs/design/PAID_STAMPS.md` section 9.1; `tests/test_stamp_crash_sweep.py` kills the real `sigil.cli buy-stamps`
  at every event of a whole run (each atomic wallet write, each desk request before and after the desk answered,
  each witness seal request before and after), kills each desk at each crash point (new: `after_sign`) and before each
  of its writes, loses each request once, binds a payment at only some witnesses, moves the clock past quote and
  pledge, and walks 300 random fault sequences, requiring after a `--resume` that no paid order is unfinished, the
  buyer was charged once and each desk's income equals the stamps it holds: **no failure, no product defect found**,
  with two mutants showing the sweep fails for a buyer that forgets its payment and a desk that forgets a paid
  order. The harness ledger was audited (it cannot report an unsealed payment as lost without also failing the
  charge check; the final resume runs for about 200 s, and a clean settle took about 3 s; no false positive found);
  it gained a lock against one more CLI run starting just after healing, a check that a CLI buyer holds what its
  finished orders delivered, and a violation that names where the order stopped. Chaos on this head: `--tls --stamps
  --bonds` seed 1 twelve times, `--stamps` seeds 1 to 10, and `--tls --stamps --bonds` seeds 2 to 7 at twice the fault
  rate: 0 violations in 28 runs (1,980 CLI buyer runs, 1,173 SIGKILLed, 763 at the moment an order was `paid` and 269
  when one was `quoted`; 672 desk SIGKILLs). At the original rate (1 hit in 19 runs) 28 clean runs would be expected
  about 20% of the time, so this is **not evidence the cause is gone**. Not done: the cause; runs on a second machine;
  sweeps that put real TLS and Rust witnesses under the same single-point faults. The same twelve combined runs showed
  `payment-undelivered` (28 entries, one run, `InvalidDossier: seal lacks a quorum of valid votes`, workload wallets at
  the bonded constellation, not a stamps payment): the one seen before on `--bonds` seed 1, reproduced. Diagnosed
  afterwards (VERIFICATION §4c): one three-input transition was sealed by the Byzantine member and two honest ones while
  the third honest member restarted; with the harness's 4 s pledge life it could never bind, and once the payee knew
  the equivocation proof the seal had two counted votes of three for ever, on a home the harness never rotates (the
  documented residual below). Mitigated (`Wallet.top_up_seals`; on a home with a successor committee only since it sends
  mirror acks, without which the witness refuses), then closed by the late bind (C4b).
* **One faulty member freezing a coin through a late vote or a fabricated report (chaos `--bonds` seed 1 `final-payment-failed`): resolved for evidence-required homes, partly resolved by default.**
  A member that votes a released transition late (it ignores authorisation expiry) made `Wallet._bound_elsewhere` refuse the
  coin on that single report, for good (`tests/test_byzantine_late_vote.py`). SPEC §4 rule 3a sets a report aside for a
  transition the wallet itself released, under the charter current at the release, when the reporting members plus the
  silent ones number at most *f*. Rule 3b (STATUS evidence, `tests/test_status_evidence.py`, chaos `StatusEvidence` on real
  daemons) closes the other half: witnesses return the owner authorisation behind a binding or vote, the wallet checks it, drops a
  report whose evidence does not verify and keeps it (`Wallet.false_reports`), and for a home declared evidence-required
  (`cli evidence --require`) sets an evidence-less report aside under the same count. The argument is SPEC §4 rule 3b; the wallet
  model has it (`MC_wallet_evid*`, mutants and the residual; the TLAPS proofs are untouched, the wallet model has none).
  **Still open:** (1) at the default posture a faulty member that claims "unavailable" (no evidence) for an invented transition
  blocks the coin as before, because an honest member of an older build has no evidence either; (2) an evidence-required home
  with an honest member not yet upgraded can have that member's live binding set aside, so the wallet may sign a second
  transition while the first may still seal (no second seal, but possibly neither completes until a death proof); (3) the
  evidence read is capped (4 authorisations per reply, the first 64 `bind` entries of a log), so a record padded beyond that
  returns none for the surplus; (4) a report of a released transition after a rotation or succession, or while *f* members
  report and one is silent, still blocks; (5) the standby members' STATUS (rule 3's release check) carries no evidence. Nothing
  here changes a seal rule: at most one transition per `(sigil, generation)` can be sealed whatever the wallet signs (SPEC §8
  Lemma 1).
* **Disk exhaustion (found by chaos, fixed; no longer open).** A local 56-minute chaos run
  recorded no safety violation, but seed 1 often ended with `final-payment-failed`: two Python
  members of the five-witness constellation held no vote for the last payments. Root cause: their
  stores sat on the harness's 2 MiB tmpfs, and SQLite's write-ahead log, which only shrinks at a
  checkpoint (after 1000 pages, 4 MiB by default), filled the volume after about 40 payments; a
  checkpoint has to grow the database file, so no write could ever succeed again and the witness
  refused every vote (HTTP 500, nothing stored, so safe) even after the injected filler was
  removed. It was not a harness timing error, not a wallet release bug and not specific to the
  fault: the same witness on any volume smaller than its log would stop for good. Fix: the Python
  store checkpoints every 128 pages and rolls back whatever fails (a failed COMMIT previously left
  the connection inside a transaction); the harness volumes are now 8 MiB and a store that outgrew
  its volume is reported. The Rust witness (redb) was tested too: it aborts on a failed commit and
  serves again after a restart on the same store, and its file grows only with data. Evidence:
  `tests/test_store_full.py` (a full disk injected before and after every write statement of
  SPEND, RELEASE, FREEZE, SETTLE and ADOPT, same open store, no restart; it fails on the previous
  store code), `tests/integration/test_disk_full.py` (both daemons on a real tmpfs), ten
  consecutive seed-1 chaos runs with no `final-payment-failed`, violation or anomaly (only the
  known `swap-unfinishable` entries in two of them). Residual: a store that legitimately outgrows
  its volume still needs more space, and a Rust witness is down until restarted.
* **Payments that stayed refused after an interrupted rotation or succession (seed 3): fixed.**
  Before: about one seed-3 run in seven ended with `payment-undelivered` (the payee's `receive`
  refused hundreds of times), `final-payment-failed` or `pledge-unsettled`, with no safety
  violation; it also happened on the base commit and is not related to disks. Three causes, each
  pinned by a deterministic test: (1) a seal with exactly a quorum, one vote of it from a member
  later convicted of equivocation, loses its quorum (SPEC §3.6), and the payee refused for good;
  the payee now asks the home's current members to vote the binding they hold again
  (`Wallet.reinforce_seals`, `tests/test_seal_reinforcement.py`); (2) after a dead-man
  succession whose release was never mirrored, the record was CONTESTED and deep confirmation
  failed for good, because the payer dropped the death proof when it spent; the payer now keeps
  it (bounded) and shows it again (`Wallet.represent_releases`, `tests/test_represent_releases.py`);
  (3) once the proof had killed the old candidate, the one remaining unsealed candidate was
  still contested and never sealed; a witness now binds to the lone survivor under the ADOPT
  rule (Python and Rust, SPEC §5.2; golden vectors extended). Residual (**closed since: a member binds on the evidence of the short seal, SPEC §5.1 step 4a, C4b**): a home that never
  rotated whose missing honest member is past its authorisation expiry stays refused until a
  rotation (OPERATOR_TESTNET, "A payment the payee keeps refusing"; it was seen in chaos on the bonded constellation,
  which the harness never rotates, and the payer now asks the members that missed a seal to vote again while their
  authorisation is live, `Wallet.top_up_seals`, which narrows the window without closing it); the rotation and succession TLA+ models and proofs now contain the lone-survivor rule
  (VERIFICATION §1b, §1c; the rebuilt tlapm caveat there applies). A fourth, rare finding of the same
  runs (one in about 130), `S6-release-despite-prior-vote`, is **pre-existing** and was only
  partly closed by the charter refresh; the wallet now fails closed on a failed refresh, a
  retired (frozen or fenced) member, a succession and a contested record
  (`tests/test_pledge_release_currency.py`, VERIFICATION §4c). Which path the original
  run took is unproven. The red team of seal reinforcement found a payee-side hole: a seal for
  another transition was accepted under the key of a never-sealed one (fixed, Python,
  `tests/test_seal_redteam.py`).
* **Durability on real hardware and on macOS.** The crash sweeps (VERIFICATION §4d) show the stores are
  used correctly under an emulated storage contract. Not done: a real power cut, a drive or filesystem
  that acknowledges an fsync it did not perform, SQLite on a lossy file layer, network filesystems.
  On Darwin `fsync` does not flush the drive; the code uses `F_FULLFSYNC` (Python files, directories,
  `PRAGMA fullfsync`; redb through std's `File::sync_data`, which std implements as `fcntl(F_FULLFSYNC)`: read in the
  std and redb 2.6.4 sources, not run). Tests: the mocked-platform ones, and a `macos` CI job (`.github/workflows/test.yml`) that runs the
  unmocked primitives and the store tests of both languages on `macos-latest`; **that job has never run: its first result will only be known from CI.** Linux
  is the only supported platform for production witnesses (OPERATOR_TESTNET, Supported platforms).
  Desk and auditor SQLite stores use the same journal-mode check.
* **No outside operator has run a witness**, no independent client has verified
  a payment, and no real asset exists. Every drill so far is local and on
  loopback or a test PKI.
* **Weak-hash (SHA-1, MD5) certificates, revocation and OCSP** were not tested
  (section 4.6; the other TLS name-verification cases were, in AI_THREAT_MODEL
  §3.2), and neither was the **Python wallet's memory handling of decrypted
  keys**. The Rust half of the §3.2 mutation check is a manual procedure, and
  `--trusted-proxy` is only as safe as the operator's proxy configuration.

## 9. What this package is not

* It is **not an audit** and not a substitute for one. The in-repo review is by
  the project's own tooling.
* It certifies **no release gate**. [RELEASE_GATES.md](RELEASE_GATES.md) gates
  **A2, A3 and A4** need independent operators and their attestations; **B1**
  needs three or more outside-run constellations operating over time; **B2**
  needs measured costs, real bonds and independent auditors who will sign a
  rehearsed claim; **B3** is the independent audit this package supports and its
  retest; **B4** needs qualified counsel and the owner's go or no-go. Gate A1
  is repository-verifiable but needs a recorded run on the tagged commit.
* It does not claim the protocol is economically secure, legally deployable,
  quantum-safe, or live under partition.
* Findings from an auditor should be filed privately, as
  [SECURITY.md](../SECURITY.md) describes, and fixed with a regression test
  that fails without the fix ([CONTRIBUTING.md](../CONTRIBUTING.md)).

## 10. Reading order

1. [V1_SCOPE.md](V1_SCOPE.md), then [SPEC.md](SPEC.md) and [WIRE.md](WIRE.md).
2. [AI_THREAT_MODEL.md](AI_THREAT_MODEL.md) sections 1 and 3, then the sections
   of section 2 for the components in section 6 of this file.
3. [VERIFICATION.md](VERIFICATION.md) sections 1 to 5, then
   [VERIFY_RUST.md](VERIFY_RUST.md) and [formal/README.md](../formal/README.md).
4. The designs: [design/PAID_STAMPS.md](design/PAID_STAMPS.md),
   [design/BONDS.md](design/BONDS.md), [COMPACTION.md](COMPACTION.md).
5. [OPERATOR_TESTNET.md](OPERATOR_TESTNET.md), [deploy/README.md](../deploy/README.md),
   [ECONOMICS.md](ECONOMICS.md), [BENCHMARKS.md](BENCHMARKS.md).
