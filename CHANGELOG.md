# Changelog

All notable changes to this project are documented in this file. The format is based on
[Keep a Changelog](https://keepachangelog.com/en/1.1.0/).

## [Unreleased]

### Added
- Lint (ruff, clippy), dependency audit (pip-audit, cargo-audit) and nightly fuzz and Kani
  workflows.
- `SECURITY.md`, `CONTRIBUTING.md` and this changelog.
- Witness bonds (docs/design/BONDS.md): `GET /v0/bonds` and `--bonds` in both daemons, `witnessd
  bonds-sign`, `sigil/bonds.py`, the auditor service, and the CLI commands `bonds`, `gossip`,
  `claim-bond` and `exposure`. Wallets now collect equivocation proofs from the votes they see.

### Changed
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
- The bond auditor is secure by default: it signs only for a bond with at least 90 days before its
  unbond time, at least 3 auditors with k >= 2 and a deep-confirmed ancestry (the holder's defaults),
  and refuses to start weaker unless `--allow-short-horizon`, `--allow-few-auditors` or
  `--no-deep-confirm` (`Auditor(allow_short_horizon=, allow_few_auditors=, allow_shallow=)`) is given.
  It used to verify with no horizon, one auditor, k = 1 and no deep confirmation.
- Removed unused imports and variables flagged by the linter.
- `TrustPolicy.convict` and gossip admit an equivocation proof only for a charter the holder
  knows that lists the witness (`verify_equivocation(proof, registry)`); a lock still checks
  signatures only.
- `Wallet.authorise` takes an optional `expires`.

## [0.1.0]

- Initial research prototype: Python reference implementation, Rust witness, TLA+ models.
