# Changelog

All notable changes to this project are documented in this file. The format is based on
[Keep a Changelog](https://keepachangelog.com/en/1.1.0/).

## [Unreleased]

### Added
- Fuzz targets `server_router` (the real router with the admin/public listener gate, the admin and
  stamp tokens and percent-encoded paths), `store_open` (the store-open and record-restore path on
  arbitrary rows) and `bonds_body` (the `GET /v0/bonds` file read), and `rust/sigil-witness/proofs/kani.sh`.
- Lint (ruff, clippy), dependency audit (pip-audit, cargo-audit) and nightly fuzz and Kani
  workflows.
- `SECURITY.md`, `CONTRIBUTING.md` and this changelog.
- `docs/AUDIT_PACKAGE.md`: the hand-off index for an outside auditor (scope, architecture map, evidence and its limits, findings history, residual-risk ranking, reproduction commands, unexecuted items). Status documents (README, ROADMAP, PROJECT_ANALYSIS, V1_SCOPE, BENCHMARKS) updated to the current code; no code changed.
- Witness bonds (docs/design/BONDS.md): `GET /v0/bonds` and `--bonds` in both daemons, `witnessd
  bonds-sign`, `sigil/bonds.py`, the auditor service, and the CLI commands `bonds`, `gossip`,
  `claim-bond` and `exposure`. Wallets now collect equivocation proofs from the votes they see.

### Fixed
- The nightly fuzz and Kani workflow was written without being run. Its commands were run on the
  current tree (eight cargo-fuzz targets, no crash; the five completing Kani harnesses with Kani
  0.68.0, all successful, the dalek 3 and TLS dependencies compile unchanged) and the workflow
  corrected: pinned cargo-fuzz and Kani, caching, `fuzz/run.sh` and the new `proofs/kani.sh` exit
  non-zero on a crash, timeout, out-of-memory or failed harness, crash and Kani logs are uploaded,
  60 s per target on a pull request, and a temporary `pull_request` trigger (to be removed after
  its first green run). `docs/VERIFY_RUST.md` records the measured Kani results (the harness
  `quorum_of_empty_charter_is_one` was misnamed in the table; the `votes_of_seal`, lock and parser
  harnesses still do not complete) and the fuzz results.
- Red-team pass (docs/AI_THREAT_MODEL.md section 3.1): the desk caps concurrent quotes, no longer
  learns stranger charters, prunes unpaid quote keys, bounds in-flight purchase bytes and uses the
  validator limits; the buyer refuses to pay a quote about to expire or a history the desk does
  not trust; bonds reject a home that shares operators with the witness's constellation; the vote
  index only holds relevant votes; the Rust daemon answers 404 to a POST path containing `%`;
  the wallet detects a swapped or stale `keys.json`, bounds `restore` archives, and the CLI
  applies the policy limits to bond files.

### Changed
- The Rust witness and standby verify each signature on its own by default, so they accept
  exactly the signatures the Python reference accepts. `--batch-verify` opts into Ed25519
  batch verification; `--no-batch-verify` is accepted and does nothing.
- **A witness or standby never starts from a store it did not initialise (both daemons).** `run` and
  `standby` refuse a missing, empty, deleted or foreign store (another key, constellation or role)
  before opening a listener; a witness that restarted with no memory of its votes could equivocate.
  A store is created only by the new one-time `init-store` subcommand (`--adopt` for a witness joining
  by rotation, `--standby [--wait]` for a successor-committee member, `--stamps` to create the stamp
  key), which writes the join and finally an `init` marker `{role, pk, constellation, join}`; it is
  idempotent, so a crash during it is retried by running it again. Stores written before the marker
  count as initialised when they hold a joined identity. `--require-existing-store` is now a no-op
  (the default), and `--adopt` and `--wait` on `run`/`standby` are no-ops (`init-store` records them).
  Launchers, the compose files, the systemd units and the test harnesses call `init-store` once; the
  lost-store drill now asserts the refusal and records the explicit-re-init finding. See
  docs/OPERATOR_TESTNET.md "Lost store".
- Bond auditor, BOND-4: it no longer refuses every other claim of a bond for ever after signing one. `auditor.db` keeps the signed `expires` with the transition (older stores migrate in place and their rows keep blocking), and a different claim is signed once `now > expires + 120` s (`Auditor(max_skew=)`); the same claim may be signed again with a new expiry. A claim withheld by an equivocator can no longer block slashing until unbond.
- The bond auditor is secure by default: it signs only for a bond with at least 90 days before its
  unbond time, at least 3 auditors with k >= 2 and a deep-confirmed ancestry (the holder's defaults),
  and refuses to start weaker unless `--allow-short-horizon`, `--allow-few-auditors` or
  `--no-deep-confirm` (`Auditor(allow_short_horizon=, allow_few_auditors=, allow_shallow=)`) is given.
  It used to verify with no horizon, one auditor, k = 1 and no deep confirmation.
- Rust witness: `ed25519-dalek` 2 to 3 (`curve25519-dalek` 4.1.3 to 5.1.0), which removes
  RUSTSEC-2026-0620; the `cargo audit --ignore` for it is gone. The minimum Rust version rises
  from 1.75 to 1.89 (required by the new crates' dependencies). Verification verdicts are unchanged
  and are pinned by new `ed25519_edge` golden vectors (non-canonical S, small-order and
  mixed-order keys and R, bad lengths) checked against the reference for single and batch
  verification.
- Removed unused imports and variables flagged by the linter.
- `TrustPolicy.convict` and gossip admit an equivocation proof only for a charter the holder
  knows that lists the witness (`verify_equivocation(proof, registry)`); a lock still checks
  signatures only.
- `Wallet.authorise` takes an optional `expires`.

## [0.1.0]

- Initial research prototype: Python reference implementation, Rust witness, TLA+ models.
