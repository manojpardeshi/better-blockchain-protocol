# Project Analysis: Sigil

## Executive summary

Sigil is a research prototype for a **chainless value-transfer protocol**. It deliberately avoids blocks, miners, a global ledger, a transaction ordering mechanism, and a native token. Rather than asking a whole network to agree on every transaction, it treats double-spending as a conflict local to one unit of value.

Each unit of value is a **parcel**. A group of witnesses, called a **constellation**, attests that its opaque single-use identifier (a **sigil**) was consumed once. A quorum of witness votes forms a **seal**. The recipient receives a portable proof history, called a **dossier**, and validates ownership, asset conservation, seals, and trusted witness groups locally.

The intended result is deterministic finality once a valid witness quorum seal is obtained, without a blockchain-wide ordering bottleneck. Completion in one round trip depends on witness availability and the protocol's trust assumptions.

## How a payment works

1. The recipient creates a fresh, one-time address and chooses the constellation that will be the parcel's home.
2. The payer's wallet constructs a transition, signs the spend conditions for its input parcels, and asks the home witnesses to vote.
3. Witnesses see only the sigil, transition header, lock, and authorization. They do not receive the asset, amount, or recipient information.
4. A quorum of matching votes becomes a seal.
5. The payer sends the recipient the relevant dossier; the recipient independently validates the complete history before accepting the parcel.

This shifts responsibility that a blockchain normally places on the network into the wallet and recipient-side verifier.

## Architecture

The Python package is the readable reference implementation:

- `sigil/model.py`, `encoding.py`, and `crypto.py` define canonical protocol objects, hashes, and signatures.
- `sigil/wallet.py` creates, authorizes, seals, receives, retries, and recovers payments.
- `sigil/witness.py` implements the per-sigil vote-once state machine.
- `sigil/validate.py` validates dossiers, locks, seals, trust policies, and asset conservation.
- `sigil/store.py` provides durable SQLite-backed witness state.
- `sigil/server.py` and `sigil/witnessd.py` provide the v0 JSON-over-HTTP daemon and remote client.
- `sigil/swap.py` supports multi-party and cross-constellation atomic swaps.
- `sigil/charter.py` and `sigil/succession.py` handle witness membership rotation and successor committees.
- `sigil/stamps.py`, `sigil/ratelimit.py`, and `sigil/gossip.py` cover blind fee stamps, admission control, and evidence propagation.
- `sigil/desk.py`, `sigil/deskd.py`, and `sigil/stampdesk_client.py` implement the stamp desk, the only way a witness sells stamps to the public, and the buyer behind `cli buy-stamps`.
- `sigil/bonds.py`, `sigil/auditor.py`, and `sigil/exposure.py` implement witness bonds: a signed bonds document, bond verification, the auditor service that countersigns a claim, and a holder-side exposure estimate.
- `sigil/wallet_store.py` and `sigil/cli.py` hold the file-based wallet: encrypted keys, a per-directory lock, backup and restore, and pending-payment recovery.

There is also a Rust workspace with a wire-compatible witness and standby implementation (witness side only), benchmarks, and proof-related tooling. Both daemons serve TLS, can put operator calls on a separate listener, and start only from a store created by the one-time `init-store`. The repository includes a file-based CLI, a local multi-process testnet with operator drills, deployment templates under `deploy/`, and a Docker Compose setup for a four-witness test constellation. The hand-off index for an outside auditor is `docs/AUDIT_PACKAGE.md`.

## Important protocol properties

- No global ordering: independent parcels can be processed in parallel.
- Holder-side validation: the receiver checks that the history is valid and value is conserved.
- Privacy by limited witness visibility: witnesses do not receive the transaction body.
- Deterministic finality: a valid witness quorum seal is final for that input.
- Fault tolerance: a constellation of `n` witnesses targets tolerance for `floor((n-1)/3)` Byzantine faults and requires a quorum of `n - f`.
- Recovery: failed multi-party transfers can be released with a death proof; wallets persist pledges before sending authorizations to avoid crash-induced equivocation.
- Membership continuity: rotation and successor committees preserve relevant evidence when a witness group changes or becomes unavailable.

## Current maturity

This is a substantial research implementation that has a v1 candidate scope, not a production payment network. It has unusually strong verification material for a prototype:

- TLA+/TLAPS proofs of the core safety theorem, also under rotation and succession, on abstract models with idealised cryptography (`formal/`), plus bounded TLC models with mutation checks
- Python conformance tests of the real witness, wallet and standby against those models, fuzzing, and golden vectors that pin the Rust witness to the Python reference, including 70 Ed25519 edge-case signature vectors
- Crash-consistency tests of the stores (every write point in Python, SIGKILL bursts against both daemons) and a fault-injecting chaos harness over real processes
- Three internal red-team passes (the second found 15 issues in the stamp desk, bonds, listeners, wallet and limits; the third five more in the transport clients, directories, the desk buyer and proxies, plus one feature, `--trusted-proxy`); every finding is fixed with a regression test

What changed since the first analysis: encrypted wallet keys with a lock and backup; TLS and a separate operator listener in both daemons; paid stamps through a stamp desk; witness bonds with an auditor service and claim path; validator limits; `init-store`, so a daemon refuses a missing or foreign store; single Ed25519 verification by default in Rust after an `ed25519-dalek` 3 upgrade; CI lint, dependency audit and nightly fuzz and Kani workflows. The workflow that runs the fuzz targets and Kani ran once on GitHub (a pull request, 60 s per fuzz target, both jobs passed), and both were re-run by hand on the dalek 3 build.

Passing tests and abstract proofs do not establish production readiness. The test suite is run with `python3 -m unittest discover` (the integration suite needs the Rust binary and is run separately); this document does not quote a test count.

## Main risks and open work

- It is an unaudited research prototype. No outside party has reviewed the code; the internal red-team passes are not independent.
- Nothing has been run by outside operators. The images, compose files and Rust systemd unit are exercised only by the `containers` CI job (docs/AUDIT_PACKAGE.md section 8), and every drill so far is local.
- The newest code has the least evidence: the stamp desk purchase state machine, the bond auditor and claim path (drilled against separate daemon processes on one machine only), wallet key handling, and the TLS name-verification edge cases. None has a formal model.
- Cross-implementation parity (OpenSSL in Python, `ed25519-dalek` in Rust) rests on golden vectors, not proof; batch verification is opt-in because it can disagree with single verification.
- The proofs cover safety on abstract models. Liveness is unproved: a committee or home that loses its quorum stops, and succession timing is argued and tested only. The code is tied to the models by tests, and compaction rests on a written argument plus bounded model checking.
- Stamp price, starter allowance, bond size and auditor independence are proposals: the costs behind them are measured only in a noisy sandbox (docs/BENCHMARKS.md), not on target hardware. Bonds cover equivocation only, and exposure limits are a holder-side estimate, not network enforcement.
- Dossiers grow with history; recursive succinct proofs are research. A coin with more un-held hops than the validator limit cannot be received.
- Losing a wallet's dossier or keys loses the value, and restoring an old backup can make a wallet sign a conflicting transition. Passphrases cannot be recovered. A witness started on a lost store could equivocate; the daemons now refuse, but an operator running `init-store` on the lost path defeats the check.
- Swaps between separate processes, shared-state applications, issuer redemption and sharding are excluded from the v1 scope.
- Ed25519 is not post-quantum; there is a migration plan but no implementation.

## Recommended next steps

1. Freeze a candidate commit and run, on it, the full set of checks in `docs/AUDIT_PACKAGE.md` section 7 (unit, integration, chaos, the formal runs, the drills). Produce the items its section 8 lists as unexecuted or unattached for that commit: the `containers` job result, a chaos run, a full integration run and the formal run, and the drills on an operator's own host.
2. Commission the cryptography and protocol audit, starting with the areas ranked in `docs/AUDIT_PACKAGE.md` section 6 (signature and encoding parity, rotation and succession code against the proved models, the stamp desk, bonds and the auditor, wallet keys, store initialisation, TLS name verification).
3. Run a protected testnet with independent operators and an independent client (gates A2 to A4), with TLS, the admin listener, backups and a lost-store drill, before any value is involved.
4. Measure stamp cost on target hardware and set price, starter allowance and bond sizing with the economics worksheet before any economic security claim (gate B2). Continue dossier-growth and privacy research in parallel; build shared-state features only for a concrete application.

## Bottom line

Sigil is best understood as an attempt to make digital cash-like transfers work through portable proofs and per-coin witness quorums instead of a universally ordered blockchain. The repository is thoughtfully designed and extensively tested for a research prototype. Its next milestones are an audit of a frozen candidate and a protected, independently operated testnet that can expose implementation and availability failures before any real-value deployment.
