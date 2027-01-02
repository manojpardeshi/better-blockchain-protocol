# Release-gate evidence register

Sigil is a research prototype. This register says what evidence to retain before
an **external pilot with no real value** and, separately, before a **real-value
v1**. It does not certify either release. Use the
[operator runbook](OPERATOR_TESTNET.md) for procedures, the
[roadmap](ROADMAP.md) for project status, and the
[economics worksheet](ECONOMICS.md) for the limits of cost and bond estimates.
The release coordinator records the exact commit, charter chain, daemon
versions, date, operators and disposition of every failed drill. A green local
test is evidence about that build, not proof of independent operation.

## Gate A: external, no-value pilot

| Gate and owner | Repository check or operator drill | Evidence to retain | Pass condition |
|---|---|---|---|
| **A1. Reproducible build and local faults** — maintainers | Run `python3 -m unittest discover -v`; run the [local testnet](../testnet/README.md) payment and same-store SIGKILL/restart walkthrough, or record it with `python -m testnet.drills --out drills.json` ([local drill script](OPERATOR_TESTNET.md#local-drill-script-gates-a1-and-a4-repo-verifiable-parts)). Where Docker is available, run `SIGIL_COMPOSE_SMOKE=1 python3 -m unittest -v tests.integration.test_daemon_ops.DockerComposeTests`. Review the [nightly/on-demand chaos workflow](../.github/workflows/chaos.yml), or run `python -m tests.integration.chaos.run --seeds 1-10 --out chaos-stats.json` after `cargo build --release --locked --manifest-path rust/Cargo.toml`. | CI run links, command output, chaos JSON, commit and tool versions, and triage for every failure. | Required checks pass on the pilot commit; any chaos violation or unexplained anomaly is investigated and resolved or explicitly blocks the pilot. These are **repo-verifiable** checks only. |
| **A2. Independent identity and protected endpoints** — each outside operator; coordinator verifies | Follow [bootstrap and isolation](OPERATOR_TESTNET.md#before-inviting-outside-operators). From a separate host run `python -m testnet.preflight --registry registry.json --directory directory.json --require-tls` against the exact client directory: it also fails on a non-HTTPS endpoint, a certificate that does not verify, and an unauthenticated operator call that the public endpoint does not refuse ([details](OPERATOR_TESTNET.md#preflight-with---require-tls-gate-a2)). Reachability of the admin listener from outside still needs a separate test. | Signed or otherwise agreed charter/public-key inventory, endpoint and host ownership record, redacted preflight output, TLS and admin-access results. Keep keys and tokens private. | Every member has its agreed distinct key, operator, host, store and admin credential; public wallet endpoints are HTTPS; registry and advertised identities match; unauthorized admin access is refused. Outside operators attest to their own controls. This **requires external evidence**. |
| **A3. Independent payments and fault recovery** — outside operators and independent client | Run the [acceptance drills](OPERATOR_TESTNET.md#testnet-acceptance-drills): separate wallet processes and operators, payment across at least two constellations, separately verified dossier, timeout/retry, same-store witness restart, lost-quorum partition, rotation and partial-rotation recovery. If succession is enabled, also drill mirror, probe and handover. | Dated drill log with charter/daemon versions, payment identifiers or redacted dossiers, observations, failed attempts, recovery actions and operator sign-off. | Payments and verification work across the deployed hosts; faults stop completion when quorum is unavailable; recovery follows the documented same-store or rotation procedure without reusing a lost store. Failures are fixed and rerun. A local chaos run **cannot substitute** for this gate. |
| **A4. Operations and incident control** — each outside operator; coordinator assembles | Exercise the runbook's wallet/key/registry backup, monitoring, disk-exhaustion and lost-store response (`python -m testnet.drills` rehearses wallet backup/restore and the [lost-store guard](OPERATOR_TESTNET.md#lost-store) locally). Verify the deployment's TLS boundary, private admin paths, rate controls, process supervision and restore procedure. | Redacted deployment configuration, restore and alert drill logs, owner/on-call contacts, incident and key-quarantine procedure. | Operators can detect, contain and recover from the rehearsed faults. A key with a missing or stale witness store is quarantined, never restarted against an empty or older store. Any quorum-loss case without a safe recovery path remains a stop condition. These controls are **external to the repo**. |

The pilot stays at no real value. Phase 5 of the
[roadmap](ROADMAP.md#phase-5-public-testnet-and-audit-12) remains open until
**three or more independent constellations are run by outside operators**;
passing a two-constellation pilot drill does not complete that milestone.

## Gate B: real-value v1 (after Gate A)

| Gate and owner | Repository check or operator drill | Evidence to retain | Pass condition |
|---|---|---|---|
| **B1. Bounded v1 scope and sustained independent operation** — protocol maintainers and operators | Write down supported assets, payment flows, limits, failure behavior, recovery and excluded features; repeat Gate A drills on the candidate release and collect an operating record from the outside-run constellations. | Versioned release scope, operational record, incidents and fixes, unresolved-risk decisions. | Scope and limits are explicit, three or more outside-run independent constellations have demonstrated the claimed behavior, and material incidents have been resolved and retested. The roadmap's arbiter and issuer-redemption work cannot be assumed complete. |
| **B2. Measured economics and enforceable exposure** — operators and issuer; independent reviewers check assumptions | On intended hardware run `python3 research/stamp_cost_probe.py --count 100 --stamp-bits 2048` as one input, measure omitted network/payment/fixed costs, then run `python3 research/economics.py scenario.json` with actual operator inputs. Follow [worksheet instructions and caveats](ECONOMICS.md#how-to-populate-it-with-evidence). | Raw measurements and workload, hardware and valuation date; scenario JSON; payment-gate proof; exposure monitoring/enforcement design and logs; bond IDs, locks, homes, auditors and claim rehearsal. | Stamp payment is enforced before sale, costs and effective revenue are supported by measurements, concurrent exposure is bounded and independently enforced, and any counted bond is demonstrably collectible under a documented claim path. A positive worksheet result alone does **not** pass this gate. |
| **B3. Independent audit and remediation** — external cryptography/protocol auditors; maintainers fix findings | Give auditors the frozen candidate commit, [specification](SPEC.md), [threat model](AI_THREAT_MODEL.md), source, tests and pilot incident record. Re-run affected tests and drills after each fix. | Agreed audit scope and severity rubric, report, finding tracker, fix commits, retest results and residual-risk decisions. | Independent auditors review cryptography and protocol, serious findings are resolved and independently retested, and the reviewed candidate is the one proposed for release. This **cannot be completed by repo CI or an LLM review**. |
| **B4. Legal and final release decision** — project owner and qualified counsel, with operator input | Review each intended asset, jurisdiction, custody/redemption promise and operator arrangement; freeze the v1 specification only after audit and gate evidence are reconciled. | Counsel's jurisdiction-specific advice, final specification and release commit, evidence index and explicit go/no-go record. | Counsel has addressed the intended deployment, the v1 specification matches the reviewed implementation and supported scope, and the project owner accepts the documented residual risks. This is an **external decision**, not a test result. |

## Evidence pointers (links only; no gate is marked passed)

These are where the repository's own evidence for each gate lives. Following a
link does not satisfy the gate; the pass condition in the tables above still
needs the retained evidence it names. [AUDIT_PACKAGE.md](AUDIT_PACKAGE.md) is the
auditor's index (scope, evidence and its limits, findings, reproduction commands,
unexecuted items).

| Gate | Repository evidence to start from |
|---|---|
| A1 | `python3 -m unittest discover`; `.github/workflows/test.yml`, `chaos.yml`; `python -m testnet.drills`; [AUDIT_PACKAGE.md section 7](AUDIT_PACKAGE.md#7-how-to-reproduce-every-check) (every command) |
| A2 | `python -m testnet.preflight --require-tls`; [WIRE.md transport security](WIRE.md#transport-security); [deploy/README.md](../deploy/README.md) (templates; executed only by the `containers` CI job) |
| A3 | [OPERATOR_TESTNET.md acceptance drills](OPERATOR_TESTNET.md#testnet-acceptance-drills); paid-stamp purchase: `tests/integration/test_deskd.py`, `test_desk_crash.py`; bond claim: [OPERATOR_TESTNET.md bond drill](OPERATOR_TESTNET.md#witness-bonds-post-publish-roll-over-claim-drill) (run against separate daemon processes on one machine: `tests/integration/test_bond_claim_daemons.py`; not with outside operators) |
| A4 | [OPERATOR_TESTNET.md lost store](OPERATOR_TESTNET.md#lost-store); `python -m testnet.drills` (`lost_store_quarantine`, `wallet_backup_restore`); `init-store` refusal tests `tests/integration/test_store_init.py` |
| B1 | [V1_SCOPE.md](V1_SCOPE.md) (draft scope and the gate map in its section 7) |
| B2 | [ECONOMICS.md](ECONOMICS.md); [design/PAID_STAMPS.md](design/PAID_STAMPS.md) (section 14: sandbox-measured cost per request class, break-even price, starter allowance, desk capacity) and [design/BONDS.md](design/BONDS.md) (section 12: worked sizing scenario) (implemented; **sandbox-measured only: not on intended hardware, and undrilled with outside parties**); `research/stamp_cost_probe.py`; [BENCHMARKS.md](BENCHMARKS.md), `bench/results.json` and `python3 bench/economics_report.py bench/results.json` (evidence pointers, not a pass of the gate) |
| B3 | [AUDIT_PACKAGE.md](AUDIT_PACKAGE.md); [VERIFICATION.md](VERIFICATION.md); [AI_THREAT_MODEL.md](AI_THREAT_MODEL.md) section 3 and 3.1 |
| B4 | none in the repository |

## CI check names (for branch protection)

The check names the workflows emit, for whoever administers the repository's required status checks (repository
settings; nothing in the tree sets them). Update this list when a job or a matrix in `.github/workflows/` changes.

Reported on every pull request and every push to `main` (`test.yml`); these are the ones that can be required:

```
lint
audit
test (3.10)
test (3.12)
test (3.13)
formal
rotation-proof
succession-proof
wallet-proof
late-bind-proof
certificate-check
rust
macos
integration (chaos-core)
integration (chaos-rest)
integration (e2e)
containers
```

`formal`, `rotation-proof`, `succession-proof`, `wallet-proof`, `late-bind-proof` and `certificate-check` each
check different proofs or TLC configs, so all six must be required for a merge to mean the formal models were
checked. `certificate-check` is new: **a repository admin must add it to the required checks**. `late-bind-proof`
was split out of `formal` earlier and needs the same if the branch protection rule does not list it yet.

**Release certificates** (SPEC §5.8): the double spend through a certificate of a dead payment is fixed by the history
rule. Before any network with value runs a release, upgrade at least *f*+1 members of every home (all, promptly):
`cli check-home` lists members without `certificate-history`.
A third defect in the same rule (a certificate of a later version let a late adopter of a superseded one vote a dead
payment) is fixed by the version condition: upgrade so that at most *f* members and *f*ₖ standby members of any home
lack `certificate-versions`. Three defects in one rule are a reason to have it reviewed by someone outside the project
before any network with value relies on it.

Scheduled or started by hand only, so **do not require them** (a pull request would wait for them for ever):
`chaos` (`chaos.yml`), and `fuzz`, `bfs`, `kani` (`nightly-verify.yml`).

### Nightly verification: first scheduled run pending

`nightly-verify.yml` in its current form has not run on GitHub. (An earlier version of its `fuzz` and `kani`
jobs ran there through a temporary pull-request trigger, [VERIFY_RUST.md](VERIFY_RUST.md) records it; the
`bfs` job and the longer Kani list never have.) GitHub runs a schedule, and offers the manual *Run workflow*
button, only for a workflow file that is on the default branch, so it has to be merged to `main` first. Then
start it by hand: Actions, *nightly-verify*, *Run workflow* (optional input `fuzz_seconds`, default 120), or
`gh workflow run nightly-verify.yml`. Until a run has passed, its three jobs are not evidence for any gate.

Record a gate as *open* when evidence is absent or a drill fails. Do not infer
real-value readiness from passing CI, the local Compose fixture, a worksheet,
or this checklist.
