# Sigil v1 scope (draft)

Status: **draft scope, not a readiness claim.** Sigil is a research prototype
that has not been audited and has never run with outside operators. This
document says what a real-value v1 would *support*, what it would *refuse*, and
which assumptions and limits a deployment must enforce. It does not certify
that any gate in [RELEASE_GATES.md](RELEASE_GATES.md) is met; section 7 maps the
gates to repository work and to what stays external.

Statements about current behaviour were first checked against the code at commit
`0c43c44` and have been brought up to date with the stamp desk, bonds, TLS,
wallet-safety and `init-store` work (function names are given so they can be
re-checked; the candidate's commit is recorded at tagging time,
[AUDIT_PACKAGE.md](AUDIT_PACKAGE.md)). Items marked
**Proposal** are recommendations for the v1 owner; they are not enforced by the
network and the numbers are starting points that need measurement. Items marked **OPEN
QUESTION** are places where a decision made so far does not match the code.

Companion designs (both implemented; neither measured nor drilled with outside
parties): [PAID_STAMPS.md](design/PAID_STAMPS.md), [BONDS.md](design/BONDS.md).

## 1. Supported flows

| Flow | How it is done today | Where in code |
|---|---|---|
| Single-payer payment | One wallet signs one transition; every input is a `sig(pk)` parcel it holds; outputs go to a payee's one-time address and to its own change address. The payee chooses the output's home, so a payment can re-home value. Inputs are chosen by asset only, so they may sit in different homes (each is sealed by its own home). | `Wallet.payment_outputs`, `Wallet.select` (no home filter), `cli.cmd_pay`, `cli.cmd_receive` |
| Payment recovery | A pending or completed CLI payment can be retried or exported again from the saved wallet. | `cli.cmd_recover_payment`, `cli.cmd_pending` |
| Holder-side verification | The payee verifies the dossier, checks that the address was one it issued, and asks the home's witnesses whether the sigil is unspent (fails closed unless a quorum answered and at most f report it bound). Optional deep confirmation. | `Wallet.receive`, `Verifier`, `Wallet.deep_confirm` |
| Issue | Creates an asset whose id is the hash of its genesis; optional predeclared mint right (`--mint-cap`). | `cli.cmd_issue`, `Wallet.issue` |
| Mint | Spends part of the issuer's `mint:<asset>` right; the declared cap bounds supply. | `cli.cmd_mint`, `Wallet.mint`, `validate.check_transfer_values` ("mint right cannot grow") |
| Membership rotation | Operator-driven: members freeze for the next charter, new members ADOPT the union of evidence. Safety proved on an abstract model, code linked by conformance tests. | `RemoteNetwork.rotate`, `Witness.freeze/adopt`, docs/WIRE.md, docs/OPERATOR_TESTNET.md drills |
| Constellation succession | Charter names a successor committee; dead-man takeover; mirror-before-vote. | `sigil/succession.py`, `RemoteNetwork.succeed`, SPEC §5.5 |
| Stamps | A home may require one blind stamp per SPEND per witness. v1 pays for them through the stamp desk ([PAID_STAMPS.md](design/PAID_STAMPS.md)). | `Witness.spend`, `sigil/desk.py`, `sigil/deskd.py`, `sigil/stampdesk_client.py`, `cli.cmd_buy_stamps` |
| Bonds | A witness's bond is a parcel with `locks.bond`; v1 adds publication, verification and claiming ([BONDS.md](design/BONDS.md)). | `locks.bond`, `tests/test_security.py::test_equivocation_slashes_a_bond` |

Both witness implementations (Python reference, Rust `sigil-witness`) are in
scope and may be mixed in one constellation (`bench/interop.py`).

## 2. Excluded features, and what a user sees

"Unsupported" means: no supported entry point, no tests that promise it works
across processes, and the operator and wallet documentation must say so. None of
these is silently emulated.

| Excluded | What a user sees if they try | Why excluded |
|---|---|---|
| **Swaps between separate processes or parties** (multi-party transitions) | The CLI has no swap command. The library `swap.atomic_swap` takes both wallets in one Python process, so it cannot be used with a counter-party. A hand-built multi-party transition is accepted by witnesses (they cannot tell) but the wallet gives no protocol for exchanging unlocks, and a counter-party that stalls can hold the other party's sealed input indefinitely: VERIFICATION §5 records that no death proof ever exists in that case. `cli.cmd_receive` still completes a swap transition we authorised if handed the finished file; that path is for recovery of in-process swaps and is not a supported flow. | docs/VERIFICATION.md §5 ("Swaps between two processes"), WHITEPAPER §10 items 7-8 |
| **Shared-state arbiter objects** (AMMs, auctions, DAO treasuries) | No code exists. A parcel locked to several parties can be built by hand with `locks`, but there are no conventions or tools, and interactions with one object serialise. | ROADMAP Phase 4 not started; WHITEPAPER §10 item 3 |
| **Recursive proofs** | Dossiers carry the full ancestry (delta dossiers leave out what the payee already holds). They grow linearly: about 2.4 KB and 0.7 ms Python verification per hop at n = 4 (docs/BENCHMARKS.md). The validator limits in section 5 turn "too long" into a clear refusal. | Research only (`docs/research/RECURSIVE_PROOFS.md`) |
| **Issuer redemption** | No command re-mints against old coins. README states that an issuer could take back old coins, mint replacements within the cap and keep spending the old ones, so exchanging coins for replacements is a custody matter, not a protocol one. A v1 asset's history therefore never shortens. | ROADMAP Phase 4 not started |
| **Sharding a witness** | One witness process owns the whole sigil space of its member key; `server.py`'s `WitnessServer` serialises calls with one lock and the Rust witness has one store. Capacity is per process. | ROADMAP Phase 2 item not started |
| Anything needing global ordering, smart-contract execution, or non-sig custody that holders cannot verify with `locks` | Not representable. | By design |

**OPEN QUESTION 1 (exclusion vs. code).** `swap.py` and `cli.cmd_receive`'s
"swap we authorised" branch exist and are tested in-process
(`tests/integration/test_swap.py`). Excluding the feature does not remove the
code. Recommendation: keep the code, mark it `experimental` in `docs/WIRE.md`
and the CLI help, and add an explicit sentence to the `receive` help; do not
delete it because the model checkers and conformance tests cover the pledge and
abort paths it shares with ordinary payments. **Done in the library:** `swap.py`'s
docstring says "EXPERIMENTAL, NOT SUPPORTED IN v1" and `atomic_swap` emits
`swap.ExperimentalSwapWarning` (a `UserWarning`) on every call; the swap tests
filter it explicitly (`tests/swapwarn.py`) and `tests/test_swap_experimental.py`
checks it is emitted. `docs/WIRE.md` and the CLI help are still to do.

## 3. Trust and failure assumptions

### 3.1 Quorum sizes

`charter.faults(n) = (n-1)//3`, `charter.quorum(n) = n - faults(n)`.
A seal needs `quorum(n)` distinct, valid, non-convicted votes of one charter
version (`proofs.verify_seal`).

| n | f tolerated | quorum q | unreachable members tolerated for liveness (n - q) |
|---:|---:|---:|---:|
| 1-3 | 0 | n | 0 |
| 4 | 1 | 3 | 1 |
| 7 | 2 | 5 | 2 |
| 10 | 3 | 7 | 3 |
| 13 | 4 | 9 | 4 |

* **Safety** (no double consumption) holds while at most f members of every
  relevant charter version are Byzantine. Beyond f, a double-spend becomes
  possible (an owner colluding with a corrupt quorum); witnesses still cannot
  steal, because holders re-check the owner's unlock (`Verifier._check_spend`).
* **Liveness** needs q reachable honest members. With fewer, no new seal for
  that home forms: payments from parcels homed there stop. Nothing is lost
  while the members' stores are intact; the parcels become spendable again when
  enough members return.
* A constellation of n < 4 has f = 0. It is allowed by the code and is **not**
  fault tolerant. Proposal: v1 deployments use n >= 4 (n >= 7 for value above
  the small-payment tier of section 5).
* **Lost store.** A member that loses its store must never be restarted with
  the same key (it could sign a conflicting vote). Both daemons refuse by
  default to start from a missing, empty or foreign store: a store is created
  only by the one-time `init-store`, which an operator must never run on a lost
  store. The runbook's response is to
  quarantine the key and rotate while a quorum of the current members is still
  available. If more than n - q members lose state, the protocol offers no
  recovery (OPERATOR_TESTNET "Agree on recovery before startup").

### 3.2 What halts

| Event | Effect | Recovery |
|---|---|---|
| Fewer than q members reachable | No new seals at that home. Reads (STATUS) still answer from the reachable ones; a wallet's `receive` refuses to confirm "unspent" without a quorum of answers. | Members return. Wallet pledges expire (`pledge_ttl`, default 600 s plus `max_skew`) and are released only if every current member answers STATUS with no binding (`unpledge_if_unbound`). |
| Fewer than q members of the current version alive when a rotation is needed | FREEZE needs the authority's quorum (`charter.verify_chain` requires `quorum(len(authority))` signatures of the previous version's authority). No rotation is possible. | None in protocol. If the version has a successor committee, the committee can take over after the dead-man period (SPEC §5.5). |
| Version has a successor committee and the committee loses its quorum | Every vote needs mirror acks from a committee quorum (`Witness.spend` raises "needs mirror acks"), so the home **stops voting** and cannot rotate or be succeeded. SPEC §5.5 L1: this is permanent. | Prevention only: rotate onto a new committee while the old one is healthy (SPEC §9 "Committees"). |
| Partition longer than `dead_man` between a live version and its committee | The committee may retire the live version. Safe, but needless; old seals stay valid; holders deep-confirm history sealed by a succeeded version (`Wallet.deep_after_succession`, default on). | Operators re-establish a new version. |
| Witness crash and restart on the same store | Store is replayed; nothing is forgotten (SQLite WAL, `synchronous=FULL`; Rust store group commit before reply). Evidence and its limits: VERIFICATION §4d (crash injection at every write point, SIGKILL bursts against the real binaries; a power-loss test is not possible without a block device). | Restart. |
| Loss of the wallet directory | Money is lost: see section 6. | None. |
| A witness's stamp key sidecar is lost | The daemon refuses to start (`witnessd.build_witness`; Rust `main.rs`), because a new key would invalidate every stamp sold. | Restore the sidecar. |

### 3.3 Cryptographic assumptions

* **Ed25519** (votes, owner unlocks, charter signatures, mirror acks,
  heartbeats) is assumed unforgeable. It is **not** post-quantum. A capable
  quantum adversary could forge owner unlocks and witness votes and so steal
  and double-spend. There is no migration implemented; the plan is in
  AI_THREAT_MODEL §6 and it leaves open how to authenticate existing histories.
  A v1 deployment must state this in its user-facing terms.
* BLAKE2b-256 for ids, domain-separated; RSA-FDH (>= 2048 bits) for stamps.
* Witness clocks are trusted for time locks only to the extent that a quorum
  contains an honest member (WHITEPAPER §10 item 6).
* The formal results are about the abstract protocol under idealised
  cryptography; the Python and Rust code are tied to them by conformance tests,
  not proved (VERIFICATION §5).

### 3.4 Who is trusted for what

* Holders trust the constellations in their policy (default: the wallet's home
  plus the constellations in its directory, `Wallet.__init__`; never what gossip
  merely taught the registry).
* A holder is exposed to a corrupt quorum of any home it accepts parcels in:
  double-spend loss up to the value it holds there. Bonds (section 5.2) and
  holder-side caps reduce but cannot remove this.
* Operators of one constellation must be independent (distinct keys, hosts,
  stores, admin credentials); the code cannot check this.

## 4. Stamp requirements for v1

**Proposal.** Every home that accepts value from outside its operators runs
witnesses with `--stamps` and the stamp desk of [PAID_STAMPS.md](design/PAID_STAMPS.md),
**plus** the per-client rate limit (on by default off loopback). `sell_stamp` is
operator-only (admin token or the scoped `--stamp-token`) and the desk is how
stamps are sold (implemented; PAID_STAMPS.md), so a `--stamps` home without a
running desk sells nothing to the public, and a home whose operator hands the
stamp token to anyone limits nothing. The price, starter allowance and desk
sizing are not measured. Closed pilots may run without stamps.

Cost model for sizing: the reference wallet asks every witness of the home to
vote on every input (`request_seal`), so a one-input payment uses n stamps (one
per witness); a stamp is consumed even if the SPEND is then rejected
(`Witness.spend` redeems and persists the stamp first).

## 5. Operational limits to enforce

Section 5.1 is **enforced** in the code. 5.2 and 5.3 are **proposals**: each
states what the code does today, the proposed limit, and why. Numbers need measurement on target hardware
(`research/stamp_cost_probe.py`, `bench/bench_python.py dossier`).

### 5.1 Holder-side validator limits (enforced)

`validate.Verifier` enforces the limits below. They are fields of
`validate.Limits`, carried by the holder's `TrustPolicy` (`TrustPolicy(registry,
trusted, limits=Limits(...))`; there are no module-level knobs), checked while the
dossier is walked and **before** the signature work they bound, and a breach is
an `InvalidDossier("... exceeds <limit> ...")`. Nothing is stored. Lock size was
already bounded (`locks.MAX_DEPTH 8`, `MAX_NODES 64`, `MAX_KEYS 64`,
`MAX_EQUIVOCATIONS 64`).

| Limit (`Limits` field) | Default | Enforced where | Rationale |
|---|---:|---|---|
| `max_bytes`: payment file / dossier size on load | 16 MiB | `Dossier.from_json(data, limits)`; `verify_payment.main` (checks `stat` before reading) | About 6,500 hops at 2.4 KB per hop (BENCHMARKS, n = 4); `research/results/dossier_growth.md`: a 512-hop chain is 1.2 MB and a 64-leaf fan-in 1.6 MB, so honest dossiers are two orders of magnitude below it. The CLI `receive` and `claim-bond --bond` paths call it (see the note below the table). |
| `max_transitions`: transitions one verification walks that are **new to the verifier** | 2,000 | `Verifier._verify` | About 1.4 s cold verification in the Python reference (0.7 ms per hop at n = 4). History the verifier already holds is cached and not counted, so a long-lived coin is not refused for its age. The largest honest case measured (growth report, 618 transitions) is under a third of it. |
| `max_depth`: longest chain of such transitions | 2,000 | `Verifier._verify` | Same bound; the walk is iterative, so Python's recursion limit never applies. |
| `max_inputs`, `max_outputs` per transition | 256 each | `Verifier._verify`, `Verifier._check` | Each input costs one seal check (q signatures); the widest transition any wallet or benchmark builds has a handful. |
| `max_votes_per_seal` | 128 (`charter.MAX_WITNESSES`) | `Verifier._check_spend` | A seal cannot honestly carry more votes than its charter has members. |
| `max_signature_checks` per `verify_parcel` / `verify_transition` | 50,000 | `Verifier._charge`, charged as an upper bound before each seal and charter chain is verified | About 8 s Python worst case; charges `len(votes)` plus the lock's keys per input and every signature of a charter chain not yet known. |
| `max_charter_chains`, `max_charter_versions` per dossier | 64, 1,024 | `Verifier._add_charters` | The gossip caps (`gossip.MAX_CHARTERS`, `MAX_CHAIN`). |
| payment references per `verify_payment` file | 256 (`max_outputs`) | `verify_payment.verify_payment` | One reference per output of a payment. |

The refusal is a **usability** limit: a coin with more than ~2,000 un-held hops
cannot be received until recursive proofs or issuer redemption exist (both
excluded). A policy change (`TrustPolicy.trust`, a conviction) clears the verifier's
cache, after which a very old coin counts as new again.

The CLI applies the policy limits to files it reads from strangers: `cli.cmd_receive`
checks the payment file's size with `TrustPolicy.limits.check_size_of` before
reading it and parses with `Dossier.from_json(text, policy.limits)`, and the
`claim-bond --bond` file is read the same way (`cli._load_entry`, DOS-1).

### 5.2 Value exposure per constellation relative to bonds

A witness never sees amounts or assets (it sees sigils, headers and locks), so
it **cannot** enforce a value limit. Exposure can only be bounded by holders
and issuers from what they know (BONDS.md section 6 states the limitation
fully). Proposal for the v1 operating rule, enforced in wallets, issuer tooling
and the operator's published policy:

* For home C with n members, f = faults(n), q = quorum(n), the cheapest
  collusion that double-spends needs `2q - n` signing witnesses
  (docs/ECONOMICS.md). Let `B(C)` be the sum of the `2q - n` smallest
  **verified, unspent, collectible** bonds among C's members, each valued in
  one unit with a stress haircut.
* A holder accepts into C at most `0.5 * B(C)` of total value **in aggregate
  across everything it knows is exposed there** (haircut 0.5 for price moves,
  claim cost and time). With no verified bond, `B(C) = 0`, so the rule gives
  zero and the holder is in "unbacked" mode: it accepts only what it can afford
  to lose, which the holder sets itself. A wallet option
  `--max-home-exposure CID=AMOUNT` (ASSET-aware: per asset, in that asset's
  units) makes the refusal mechanical; BONDS.md task B8.
* An issuer should not mint or home more of its asset at C than the same
  figure, and publishes the cap it follows.

This is a local policy, not network enforcement; it protects only holders who
run it. See BONDS.md for what a bond does and does not cover. **Implemented:**
`cli bonds` verifies published bonds and prints the cover, `cli exposure`
compares holdings with the cover and takes `--max-home-exposure` and
`--wallet-cap`, and a wallet cap set that way is saved and checked by
`Wallet.receive` (`sigil/exposure.py`). The 0.5 haircut, the bond sizes and the
auditors are still proposals.

### 5.3 Other limits

| Limit | Today | Proposed for v1 |
|---|---|---|
| Request rate | 20 req/s per client, burst 100, non-loopback default (`ratelimit.py`, Rust `ratelimit.rs`) | Keep. Put a reverse proxy in front only with its own limits and `--rate-limit 0`. |
| Request body | 1 MiB; admin 256 MiB after token (`server.MAX_BODY`) | Keep. Admin paths must not be internet-reachable. |
| SPEND authorisation | 32 KiB, `MAX_GEN = 16` (a sigil is newly bound at most 16 times) | Keep. Wallets move a coin to a fresh address before generation 12 (`Wallet.REFRESH_GEN`). |
| Witnesses per charter | 128, charter 64 KiB | Proposal: v1 charters use 4-13 members. |
| Payment size per home | none | Section 5.2. Also SPEC §9 "Payment size": larger payments only into larger n with stronger bonds. |
| Stamp price and batch | none | PAID_STAMPS.md: `max_batch` 64 per purchase, starter allowance 3 stamps per client per 24 h per desk. |
| Deep confirmation | off unless `deep_threshold` set or the ancestry was sealed by a succeeded version | Proposal: set `deep_threshold` for every v1 wallet to the small-payment tier; always on for desks and exchanges. Cost: one STATUS round per consumed input in the ancestry. |
| Pledge lifetime | `pledge_ttl` 600 s, `max_skew` 120 s | Keep. NTP-synchronised witnesses and wallets are an operator duty. |
| Dossier delta | payer leaves out what payee holds (SPEC §6.1) | Keep; wallets prune only through `Wallet.prune`. |

## 6. Data-loss facts

* **The wallet directory is the money.** `keys.json` (seeds, encrypted with a
  passphrase by default: README "Wallet safety") and `dossier.json`
  (proofs that the parcels exist and are unspent-by-design) are both required.
  Losing either loses the funds; there is no ledger to rebuild from
  (`wallet_store.py` header, README). `state.json` holds holdings, pledges,
  pending transitions, issued addresses and **bought stamps**. Back up the whole
  directory before and after state-changing commands (`cli backup`); every
  state-changing command holds an exclusive lock on the directory, so a second
  one fails with `WalletBusy` (or waits with `--lock-timeout`).
* `Wallet.prune` drops history no longer needed; auto-prune after `pay` means an
  old dossier backup does not contain later history. Back up after each change.
* Pending payments (`pending`, `recover-payment`) live only in the wallet
  directory; if it is lost between pledge and handoff the payee gets nothing
  and the payer's inputs are consumed.
* **Witness stores are safety records.** A missing or stale store plus the old
  key can equivocate. Stamp key sidecar `<store>.stamps.json` must travel with
  the store; the daemon pins the public key in the store (format 3) and refuses
  to start without it. The stamp desk's wallet directory and `desk.db`
  (PAID_STAMPS.md) are money and delivery records and follow the same rule.
* Gossip state (proofs, forks) is in memory only and is relearned from peers
  (`GossipStore`; docs/WIRE.md "Gossip"). BONDS.md adds persistence for the
  wallet's own proofs, because a bond claim needs a proof that may exist
  nowhere else.
* Witness private keys, admin tokens and stamp keys are plain files (mode 0600);
  there is no HSM or encrypted-at-rest support for them. (Wallet keys, a desk's
  wallet included when given a passphrase, are encrypted; the witness, desk and
  auditor signing-key files are not.)

## 7. Release-gate map

Legend: **Repo** = work that can be done and checked in this repository;
**External** = evidence only outside parties can produce. A gate stays open until
its external evidence exists.

| Gate | Repo work that supports it | What stays external |
|---|---|---|
| **A1** reproducible build and local faults | Existing: `python3 -m unittest discover`, local testnet, `python -m testnet.drills`, SIGKILL harness and crash sweep (`tests/test_crash_sweep.py`, `tests/integration/test_crash_burst.py`), Compose smoke (opt-in), chaos workflow (`tests/integration/chaos`), lint and dependency audit in CI. The desk and bond tests (PAID_STAMPS.md section 11, BONDS.md section 9) are in the default and integration suites. Every command is listed in [AUDIT_PACKAGE.md](AUDIT_PACKAGE.md) section 7. | Running them on the pilot commit and retaining CI links and triage. The nightly fuzz and Kani workflow and the Docker image build have not been executed. |
| **A2** independent identity and protected endpoints | `testnet/preflight.py` (checks the exact directory; `--require-tls` also checks HTTPS, certificate verification and that an unauthenticated operator call is refused); TLS and the separate admin listener in both daemons; `sell_stamp` needs the admin or scoped stamp token; hardened templates in `deploy/` (checked statically only). | Distinct operators, hosts, keys and stores; real certificates; proof that the admin listener is unreachable from outside; operator attestations. |
| **A3** independent payments and fault recovery | Acceptance drills are written (`OPERATOR_TESTNET.md`), with a local rehearsal in `testnet/drills.py`; the paid-stamp purchase is rehearsed by `tests/integration/test_deskd.py` and `test_desk_crash.py`; the bond claim is rehearsed in `tests/integration/test_bond_claim.py` (in-process witnesses behind real HTTP; **not** separate daemon processes) and written as a manual drill. | Running drills with separate outside operators and an independent client; drill logs; a bond claim against real daemons and auditors. |
| **A4** operations and incident control | Runbook, preflight, key-quarantine text, desk backup note (wallet directory, `desk.db`), `init-store` and the refusal to start from a lost store, wallet backup and restore, and their local drills (`testnet.drills`). | Operators' monitoring, backups, on-call, restore drills on real hosts, key quarantine in practice. |
| **B1** bounded v1 scope and sustained independent operation | This document is the scope draft; the section 5.1 validator limits are enforced and tested (5.2 has a holder-side estimate and wallet cap, 5.3 remains proposals); exclusions are stated here and the swap library warns (`swap.ExperimentalSwapWarning`); `docs/WIRE.md` and the CLI help for swaps are still to do. | Three or more outside-run constellations operating over time; incident record; owner acceptance of residual risk. |
| **B2** measured economics and enforceable exposure | The stamp desk gives the paid-stamp gate (`paid_stamp_gate` in `research/economics.py` can then be true); bonds give publication, verification, the auditor service, `claim-bond` and an exposure estimator with a wallet cap; probes exist (`research/stamp_cost_probe.py`, `rust_stamp_cost_probe.py`) but were not run on target hardware. | Real cost measurements on production hardware, real bond assets and homes, independent auditors who actually sign claims, a rehearsed claim, and **enforcement** of exposure caps (a holder policy, not a network rule: BONDS section 6). |
| **B3** independent audit and remediation | [AUDIT_PACKAGE.md](AUDIT_PACKAGE.md) is the hand-off index; freeze a candidate commit (recorded at tagging); keep SPEC, threat model and the two designs consistent with code; fix findings. | The audit itself and independent retest. |
| **B4** legal and final release decision | None (documentation only). | Counsel, final spec freeze, go/no-go. |

## 8. Open questions

1. (Exclusions) Experimental swap code stays in tree: recommendation in
   section 2.
2. (Bootstrap) The owner's suggested option "homes that do not require stamps
   for payments to a desk address" is **not implementable**: a witness sees only
   `{sigil, header, home, lock, salt, unlock}`, never the destination, so it
   cannot tell a payment to a desk from any other. PAID_STAMPS.md section 7
   chooses a small rate-limited starter allowance instead.
3. (One desk per witness) Stamp keys are per witness (`Wallet.stamps` is keyed
   by witness pk), so a spend needs one stamp from each witness and one desk
   per witness. PAID_STAMPS.md keeps that and amortises the payment cost with a
   multi-output payment; a constellation-wide desk would need a shared stamp key
   across witnesses and is out of v1.
4. (Terms of a bond) The protocol has no notion of "witness term". BONDS.md
   uses a minimum remaining unbonding time as policy instead.
