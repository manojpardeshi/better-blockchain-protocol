# Sigil Roadmap

Priority: **prove it first**. Every phase ends with something testable, and the riskiest unknowns are tackled first. The production witness will be written in **Rust**. The Python package stays as the readable reference implementation.

Status legend: ⬜ not started · 🟨 in progress · ✅ done

v1 scope and the designs for the open Phase 4 stamp and bond items: [V1_SCOPE.md](V1_SCOPE.md), [design/PAID_STAMPS.md](design/PAID_STAMPS.md), [design/BONDS.md](design/BONDS.md) (both are implemented as v1 candidates: the stamp desk and the bond publication, verification, auditor and claim code; neither has been measured on target hardware or drilled with outside parties). The auditor's index is [AUDIT_PACKAGE.md](AUDIT_PACKAGE.md).

## Phase 0: Harden v0
| | Item | Why |
|---|---|---|
| ✅ | [#2] Durable witness storage (write-ahead log; fsync before every vote, release or freeze) | A witness that crashes and forgets a vote can equivocate. This is the top safety gap for real deployment |
| ✅ | [#3] Safe pledge release in wallets after a failed seal | Today a seal rejected before binding leaves the coin unusable |
| ✅ | [#4] Model checker: membership rotation and multiple constellations | Extend the adversarial search beyond one charter and one constellation |
| ✅ | [#5] Fuzz the holder-side validator | Malicious dossiers must only ever produce `InvalidDossier` |
| ✅ | [#6] TLA+ specification of the witness protocol, checked with TLC | Machine-checked safety theorem, with a mutation check to show the model catches bugs |
| ✅ | [#7] Deep confirmation (SPEC §9) implemented in the wallet | Detects long-range forgery by retired witnesses |

## Phase 1: Real network (#8)
| | Item |
|---|---|
| ✅ | Wire protocol v0: JSON over HTTP (`docs/WIRE.md`); binary encoding over HTTP/2 or QUIC moves to Phase 2 |
| ✅ | Witness server daemon with a durable store (`python -m sigil.witnessd`) |
| ✅ | Wallet CLI: keys, receive, pay, balance, dossier export and import (`python -m sigil.cli`) |
| ✅ | Gossip for charters and equivocation proofs (`sigil/gossip.py`) |
| ✅ | Multi-process local testnet and a SIGKILL crash/restart harness (`testnet/`); Docker Compose build, payment, crash/restart and volume recovery exercised by an opt-in smoke test |

## Phase 2: Performance, Rust (#9)
| | Item |
|---|---|
| ✅ | Rust witness: opt-in Ed25519 batch verification (`--batch-verify`; single verification is the default) and an embedded key-value store (`rust/sigil-witness`), with rotation (FREEZE/ADOPT/CONTESTED release over `/v0/freeze` and `/v0/adopt`), blind stamps and gossip storage; it can replace the Python witness, including in mixed Rust+Python constellations (`bench/interop.py`) |
| ⬜ | Sharding a witness's sigil space across machines |
| ✅ | Published benchmarks: votes/s per core, payment latency, dossier verification cost (`docs/BENCHMARKS.md`) |

## Phase 3: Dossier growth and privacy, research in parallel (#10)
| | Item |
|---|---|
| 🟨 | Recursive succinct proofs of ancestry validity: design and measurements in `docs/research/RECURSIVE_PROOFS.md`, toy Plonky2 recursive proof and RISC-V cycle counts in `research/`; full zkVM guest not yet built |
| 🟨 | Holder privacy: ancestry hidden behind proofs (designed in the same doc) |

## Phase 4: Missing features (#11)
| | Item |
|---|---|
| ✅ | Constellation succession (dead-man takeover): successor committees, mirror before vote, fenced standby members (SPEC §5.5), Python and Rust, TLAPS-proved safety (`formal/SigilSuccProofs.tla`) |
| ⬜ | Arbiter objects for shared state (AMMs, auctions) |
| ⬜ | Issuer redemption: re-mint coins with short histories |
| 🟨 | Stamp pricing and bond sizing: the [operator worksheet](ECONOMICS.md) makes assumptions explicit. **Implemented:** paid stamp issuance (the stamp desk, `sigil/desk.py`, `sigil/deskd.py`, `cli buy-stamps`) with the operator-only `sell_stamp`; bond publication, verification, the auditor service, `claim-bond` and an exposure estimate with an optional wallet cap (`sigil/bonds.py`, `sigil/auditor.py`, `sigil/exposure.py`). **Still open:** stamp costs measured on target hardware (a loaded sandbox is measured in [BENCHMARKS.md](BENCHMARKS.md)), a chosen price and starter allowance, real bonds with independent auditors, a bond claim drilled with independent operators and auditors (it has run against separate daemon processes on one machine), and network-side enforcement of exposure (a wallet cap protects only the holder that sets it) |

## Phase 5: Public testnet and audit (#12)
Track the evidence needed for the no-value external pilot and any later
real-value v1 in the [release-gate register](RELEASE_GATES.md).

| | Item |
|---|---|
| 🟨 | [Operator testnet runbook](OPERATOR_TESTNET.md): document isolation, transport, state recovery and fault drills. **Implemented locally:** TLS and a separate operator listener in both daemons, `init-store` with refusal to start from a missing or foreign store, encrypted wallet keys with lock and backup, `testnet.preflight --require-tls`, `testnet.drills`, and hardened `deploy/` templates (images, compose files and the Rust systemd unit are executed by the `containers` CI job, never on an operator's own host). Independently operated deployment and validation remain open |
| ⬜ | Three or more independent constellations run by outside operators |
| 🟨 | Cryptography and protocol audit, then a v1 spec freeze: the hand-off index for auditors exists ([AUDIT_PACKAGE.md](AUDIT_PACKAGE.md)); no audit has been done and no spec is frozen |
