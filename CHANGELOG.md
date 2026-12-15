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

### Fixed
- Red-team pass (docs/AI_THREAT_MODEL.md section 3.1): the desk caps concurrent quotes, no longer
  learns stranger charters, prunes unpaid quote keys, bounds in-flight purchase bytes and uses the
  validator limits; the buyer refuses to pay a quote about to expire or a history the desk does
  not trust; bonds reject a home that shares operators with the witness's constellation; the vote
  index only holds relevant votes; the Rust daemon answers 404 to a POST path containing `%`;
  the wallet detects a swapped or stale `keys.json`, bounds `restore` archives, and the CLI
  applies the policy limits to bond files.

### Changed
- Removed unused imports and variables flagged by the linter.
- `TrustPolicy.convict` and gossip admit an equivocation proof only for a charter the holder
  knows that lists the witness (`verify_equivocation(proof, registry)`); a lock still checks
  signatures only.
- `Wallet.authorise` takes an optional `expires`.

## [0.1.0]

- Initial research prototype: Python reference implementation, Rust witness, TLA+ models.
