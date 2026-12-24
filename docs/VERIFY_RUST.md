# Verifying the Rust witness

This document records what is machine-checked about the Rust witness
(`rust/sigil-witness`), what is only tested, the bugs found, and what could not be done.
It complements [VERIFICATION.md](VERIFICATION.md), which covers the protocol model and
the Python reference. Everything here can be re-run; the commands are given in each
section.

New code lives in:

| Path | What |
|---|---|
| `rust/sigil-witness/proofs/` | standalone crate: abstract model (`tla.rs`), transcription of the witness logic (`model_rust.rs`), the world and step checker (`world.rs`, `checker.rs`), Kani harnesses (`kani_proofs.rs`), tests (`tests/`), differential driver (`src/bin/diff_driver.rs`, `diff/differential.py`), mutation testing (`mutants.py`) |
| `rust/sigil-witness/fuzz/` | cargo-fuzz targets, `run.sh`, `coverage.sh`, the bug-1 reproducer in `regressions/` |
| `tests/test_rust_verification_findings.py` | Python regression tests for the findings that also affect the reference (bugs 2 and 4) |

Neither crate is a member of `rust/Cargo.toml`. The verification itself did not modify
`src/`; the six bugs it found were then fixed there, and their tests now run as regression
tests (§6), including in CI.

## 0. Summary

| Kind of evidence | Scope | Result |
|---|---|---|
| Kani proofs on the transcription of the record logic | every record state (unbounded i128 generations), vote histories of ≤ 2 votes | each SPEND/RELEASE step is a TLA+ `Spend`/`Release` step or a stutter, and an invariant implying one tid per `(sigil, gen)` is inductive |
| Kani proofs on shipped functions | quorum arithmetic (all `usize`); the pure rules of the contested RELEASE and the lone-survivor binding (`witness::{after_kills, skip_own_votes, abstains_at, votes_not_above, lone_top}`, lists of ≤ 3, any generation); the clock-dependent lock leaves (`locks::{time_after, time_before}`, all i128) | proved, each against the TLA+ guard it implements (`ReleaseCand`, `ResolveTop`, `ResolveOK`, `LoneLocal`, `LoneSurvivor`). The `votes_of_seal`, whole-lock-evaluator and parser harnesses still do not complete (time or memory, now at 600–900 s each, with stubs and tighter bounds tried); see §2 |
| Exhaustive bounded checks of shipped functions | lock evaluation: 72,009 locks × 6 clock readings; parser: all 3.4 M inputs of ≤ 5 bytes over a 20-symbol alphabet | locks are monotone in time and match the spec semantics; the parser never panics on these, and 9,360 inputs of the form `"\u` + ≤ 5 bytes panic (bug 1) |
| Bounded exhaustive check of the real witness | every state reachable with a 171-op alphabet (3 sigils, 7 headers, gens 0..3, two clock readings, 84 death-proof shapes; since the late bind the reduced alphabet also has a sealed expired SPEND, 192 ops with the later SPEND, 171 without it: the figures below are for the alphabet before it, except the row marked), and with a 363-op alphabet (276 proof shapes, one clock reading) | 6,067 states / 1,037,457 checked transitions, and 521 / 189,123; no violation. All 10 non-equivalent seeded mutants are killed (§3.4) |
| Fuzzing (libFuzzer) | 5 targets, 40 min each, plus a 5-min re-run (original campaign); 8 targets, 60 s and 10 min each on the current tree (§4.1) | 65.0 M executions in the original campaign, 1 crash (bug 1); 30.3 M executions and no crash in the 10-minute pass on the current tree |
| Differential vs the Python reference | 4,000 episodes, 143,594 steps; 56,040 JSON texts | votes byte-identical; divergences are bugs 2 and 5 or deliberate strictness |

Bugs: **6, all fixed**. One High (bug 3, a deep request bricks the store), one Medium (bug 4,
CPU amplification; it also affected the reference), four Low. No bug let an honest Rust
witness vote two tids at one `(sigil, gen)`. The counts in this table were measured before
the fixes.

## 1. The abstraction function and the refinement claim

The TLA+ model is `formal/Sigil.tla`. `formal/SigilProofs.tla` has the same `Spend` and
`Release` with unbounded generations, and TLAPS proves `Spec => []Safety` for it. The
state of one honest witness `w` for a sigil `s` is `gen[w][s]`, `bound[w][s]` and the
votes `<<c, w, s, g, t>>` it has cast. **α** maps the Rust witness to it, per sigil:

```
α(rec).gen   = rec.gen
α(rec).bound = rec.tid          (None ↦ NoTid; "!contested" ↦ a phantom tid no header has)
α(rec).votes = { <<v.constellation, v.witness, s, v.gen, v.tid>> : v ∈ rec.votes }
α(no record) = (0, NoTid, {})
```

`rec.header`, `rec.vote`, `rec.abstain` and `rec.log` are not part of the TLA+ state. The
three components of α are exactly what STATUS returns (§5.3), so α is computed through the
public API (`proofs/src/tla.rs`).

**Refinement claim.** Every call of `Witness::spend`, `Witness::release` and
`Witness::status` on the real witness either changes nothing in α (a stutter), or is:

* for SPEND: `Spend(w, s, t)` with `t = H("transition", req.header)` and `g = GenOf(t, s)`.
  The guard holds in the pre-state, `s` is named once in `t`'s header, `Home[s] = ConsOf(w)`,
  and the post-state is `(g, t)` with `votes' = votes ∪ {<<c, w, s, g, t>>}`; or
* for RELEASE: `Release(w, s)`. `bound ≠ NoTid` and the post-state is `(gen + 1, NoTid)` with
  votes unchanged. Its guard `DeathProofExists(bound)` holds in a vote set containing the
  votes the proof carries, which are genuinely signed.

Every other sigil is unchanged (frame), and every vote the witness lets out is in its
STATUS before the reply (persist-before-answer).

`checker.rs` checks exactly this after every step, in every harness below. "Genuinely
signed" is checked against a spec-level oracle (`World::oracle_dead`), written from SPEC §3.9
and not from `proofs.rs`. It counts only votes the harness or the witness actually signed,
so the cryptographic assumption (Ed25519 unforgeability) is the only one used.

## 2. What is proved (Kani 0.68.0, CBMC 6.11.0)

`cd rust/sigil-witness/proofs && ./kani.sh --completing` runs the five harnesses below that
finish, one `cargo kani --harness` each, with a wall-clock limit per harness, and exits 1 on a
failed, errored, out-of-memory or timed-out one; `./kani.sh --all` also runs the others (logs in
`proofs/kani-logs/`). `cargo kani` alone runs all 24, including the 11 that do not finish (harnesses in
`src/kani_proofs.rs`). `./kani.sh --completing` now runs 13 harnesses (the five above plus the eight
below marked *new*); `Cargo.toml` enables Kani's unstable `stubbing` feature for the harnesses that stub a
function.

**Measured on this tree.** Kani 0.68.0 (its bundled toolchain is nightly-2026-08-21, rustc
1.100.0-nightly) compiles the current dependency graph unchanged: `ed25519-dalek` 3 /
`curve25519-dalek` 5.1, `sha2` 0.11, the TLS crates and the workspace's MSRV 1.89 are no obstacle,
so the pin did not need to move. Times are wall-clock seconds of `kani.sh` on a 4-core machine
shared with other jobs, with the crate already built (a first run adds about 20 s of
compilation). The original five completing harnesses together take about 15 s; the eight new ones add about
2 minutes (the times below are from a machine with a load average of 11–17, so they are upper bounds).

| Harness | Code | Bounds / assumptions | Result | Time |
|---|---|---|---|---|
| `quorum_intersection_all_n` | real `charter::{faults, quorum}` | every `n: usize` | **SUCCESSFUL**: no panic or overflow; `q ≥ 1`; `q ≤ n`; for `n ≥ 1`: `3f < n`, `2q ≥ n + f + 1` (Lemma 1 counting), `2f < q` (Lemma 2 counting) | 3 s |
| `quorum_of_empty_charter_is_one` | real `quorum` | `n = 0` | **SUCCESSFUL**: `quorum(0) = 1` (bug 2, fixed: it used to be 0) | 1 s |
| `init_satisfies_invariant` | transcription | | **SUCCESSFUL**: `Init` satisfies `inv`, and α(empty) = TLA+ `Init` | 1 s |
| `spend_refines_tla_and_preserves_invariant` | `model_rust::spend_core` | every record (gen any i128 in [0, 2^62], tid any of 6 or CONTESTED, vote, abstain free), absent records, any authorisation/expiry outcome **and any late-bind evidence outcome (`sealed`, SPEC §5.1 step 4a)**, `0 ≤ g < 2^62`, any tid; histories of ≤ 2 earlier votes | **SUCCESSFUL**: stutter, or exactly TLA+ `Spend`; a conflict carries only our vote for another tid at the same gen; `inv` preserved | 6 s before the late bind; 159 s with `sealed` free (shared machine). That the code sets `sealed` only for a valid seal of exactly this binding is **not** proved: tests, golden vectors and the refinement search |
| `release_refines_tla_and_preserves_invariant` | `model_rust::release_core` | same | **SUCCESSFUL**: only from bound non-contested records with a valid proof; exactly TLA+ `Release`; `gen + 1` never overflows; `inv` preserved | 4 s |
| **new** `lone_top_is_lone_local` | **real** `witness::lone_top` (the "top of the evidence" test of `lone_survivor`, extracted unchanged from it) | binds: ≤ 3 `(gen, tid)` pairs, gens any i128 in [0, 2^62], tids any `u8`; `g`, `t`, "a seal settles generation g" free | **SUCCESSFUL**: equals `LoneLocal`'s conjunct "every `b2 # b` has `b2[1] < b[1]`, or `Sealed(b) /\ b2[1] = b[1]`" | 11 s (+ 80 s first build) |
| **new** `votes_not_above_is_resolve_ok` | **real** `witness::votes_not_above` (used by `sealed_candidate` and `lone_survivor`) | ≤ 3 votes, each with a generation or none | **SUCCESSFUL**: equals `ResolveOK` / `LoneLocal`'s `\A o \in Own : o[1] <= b[1]`; a vote whose generation cannot be read makes it fail (closed) | 6 s |
| **new** `abstains_at_is_spec_abst` | **real** `witness::abstains_at` | ≤ 3 votes `(gen, tid)` | **SUCCESSFUL**: equals `\E o \in Own : o[1] = b[1] /\ o[2] # b[2]`; an unreadable generation never matches, a missing tid counts as another tid | 9 s |
| **new** `after_kills_composes_release_cand` | **real** `witness::after_kills` (the generation after a contested RELEASE killed candidates, also `top` of `sealed_candidate`) | ≤ 3 killed generations, any gen | **SUCCESSFUL**: result ≥ old generation and above every killed one, and is the least such; each running prefix is an admissible `ng` of a one-candidate `ReleaseCand` step (`CandGenOK`: `ng >= g0`, `ng > c[1]`) | 18 s |
| **new** `contested_release_unbound_gen_is_release_cand` | **real** `after_kills` + `skip_own_votes` | ≤ 3 killed, ≤ 3 own votes | **SUCCESSFUL**: when every candidate died (no seal, no lone survivor) the new generation also satisfies the last step's guard `rest = {} => \A o \in Own : o[1] < ng`, and is never raised further than that needs | 23 s |
| **new** `seal_top_is_resolve_top_and_ok` | **real** `after_kills`, `votes_not_above` | ≤ 3 killed, ≤ 3 own votes | **SUCCESSFUL**: `sealed_candidate`'s `top <= g + 1 && votes_not_above(g)` is exactly `ResolveTop /\ ResolveOK` of `ResolveContested` | 14 s |
| **new** `lone_survivor_binding_never_equivocates` | real `lone_top`, `votes_not_above`, `abstains_at` + transcription `spend_core` | ≤ 3 evidence binds, ≤ 3 own votes, tids < 6; guards assumed true; `g < 2^62` | **SUCCESSFUL**: the record `lone_survivor` writes (`gen = g`, bound to `t`, `abstain = abstains_at(..)`) has every own vote at or below `g`, abstains if one at `g` names another tid, and from it `spend_core` never signs a vote at a generation where the history holds another tid. Four `cover!`s are satisfied (the checks are not vacuous) | 29 s |
| **new** `time_leaves_are_monotone` | **real** `locks::{time_after, time_before}` (the only code through which the clock reaches a verdict) | all `i128` times and clocks | **SUCCESSFUL**: `eval(Some(now)) ⇒ eval(None)` for `after` and `before`, both always hold with no clock, and each equals `now >= t` / `now < t` | 3 s |
| `votes_of_seal_shapes_own_{none,w,t,wt,s,ws,ts,wts}` | real `proofs::votes_of_seal` | one entry whose own keys are the named subset of `witness`, `time`, `sig`, with no extra key or one of the five seal fields as an extra key (48 shapes in all); symbolic integer values | **no verdict**: `none` and `wts` (the smallest and the largest) were re-run with a 600 s limit and CBMC ran out of memory at a 9 GB cap after 578 s and 575 s; the other six were not re-run. Earlier runs (same code, before the dependency upgrades) exceeded 45 min each, and one formulation with symbolic key names crashed CBMC. BTreeMap code is out of practical reach of CBMC here; the property is covered by the `proofs_verify` fuzz target (asserted on every input) and the bounded exhaustive check (§3) | > 575 s |
| | | | **Re-tried on the current tree** (where `json::Map` is a sorted vector, not a `BTreeMap`): `votes_of_seal_shapes_own_none` again has no verdict at 600 s. The other seven were not re-run; the shapes are not reduced further because each is already one concrete key set | |
| `lock_eval_monotone_in_time` | real `locks::evaluate` | locks of depth ≤ 2 (≤ 2 children) over `after`/`before`/`never`/absent-`sig` leaves; any i64 times and clock | **no verdict**: timed out at 600 s (earlier: 20 min). Re-tried this time with `crypto::signing_message` stubbed (sound: the unlock carries no signature, so the message is never checked), which cut nothing: a **single leaf**, the shape fixed and the lock leaked to avoid its drop glue, had no verdict after 700 s, and the all-shapes version failed after 730 s when CBMC was killed for memory (CBMC unrolls `Json`'s recursive drop glue and the evaluator's `HashMap`/`RefCell` state). **Partly replaced** by the *new* `time_leaves_are_monotone` above, which proves on the real code that the only two clock-dependent leaves are monotone for every i128; that `all`/`any` are monotone in their children and the other leaves ignore the clock is a structural argument, checked exhaustively by §3.2 (72,009 locks × 6 clock readings) | > 600 s |
| `parse_no_panic_4` | real `json::parse` | now: every **valid-UTF-8** input of ≤ 4 bytes (≤ 4 chars) without `.`, `e`, `E`, generated as symbolic `char`s | **no verdict**: timed out at 600 s. Invalid UTF-8 never reaches our code (`from_utf8` refuses it first), so this is every byte string of ≤ 4 bytes that can reach the parser; the old byte-array formulation timed out or ran out of memory. Re-tried with `Parser::err`'s `format!` compiled out under `cfg(kani)` and `f64::from_str` stubbed to a panic (so "no float is parsed" is a checked fact, not an assumption): still no verdict. A bound of 2 bytes (`parse_no_panic_2`, since removed) did not finish in 600 s either: the cost is the parser's integer/string/map code, not the input size | > 600 s |
| `parse_unicode_escape_finds_bug_1` | real `json::parse` | `"\u` + valid UTF-8 of ≤ 5 bytes (≤ 5 chars: a multi-byte character can sit at any of the four escape digits) | **no verdict**: timed out at 600 s, same stubs as above (earlier: 20 min). Written to find bug 1, which is fixed, so a completed run would now be SUCCESSFUL. The exhaustive check of §3.2 (`parse_never_panics_after_unicode_escape`) covers this shape | > 600 s |

**The new harnesses can fail.** Two mutants of the shipped functions were tried by hand and each is
reported FAILED by the matching harness: `after_kills` without the `+ 1` (`after_kills_composes_release_cand`,
15 s) and `lone_top` accepting every bind at or below `g` whether sealed or not (`lone_top_is_lone_local`, 5 s).
The source was restored afterwards. `lone_survivor_binding_never_equivocates` has four `cover!`
statements, all satisfied, so its assumptions are not contradictory.

`inv` (per record) says: the generation is in range, and a bound record's generation is
below 2^62. The stored vote is for the bound tid at the current generation and is in the
history. Every vote in the history is at or below the current generation, and one at the
current generation is either the stored vote or the reason for `abstain`. The history has
one tid per generation. Because `inv` is inductive and implies "one tid per `(sigil, gen)`",
the transcription never equivocates, for any number of steps.

**Limits of the proofs.**
(1) The record-logic proofs are about a transcription (`model_rust.rs`), not the shipped
`witness.rs`. §3 checks that the shipped code behaves exactly like the transcription
(reply, α, and the hidden fields read back from the store) on every reachable state of the
bounded world and on every fuzzed step. That is a test of the link, not a proof.
(2) The vote history is bounded at two votes. Symbolic-length `Vec`s made CBMC run out of
memory (10 GB). The invariant's clauses are per vote and per pair of votes, so one step
interacts with at most two of them; the generalisation is an informal argument.
(3) Signature checks, hashing and the store are outside the proofs: `authorised`,
`expired` and `proof_ok` are free booleans. The death-proof checker is covered by §3–§5.

**Panic freedom (audit).** On attacker-controlled paths, `witness.rs`, `proofs.rs`,
`locks.rs`, `charter.rs` and `model.rs` use `expect` only where the value was established
just before (`authorises` returns `Some` only for a string sigil and an integer `expires`;
`vote_payload` of a vote it just built; `verify_many(&[c])[0]`). Arithmetic on generations
is bounded by `authorises` (`g < 2^62`), so `rec.gen += 1` cannot overflow (proved above).
`json.rs` slices `str`s only at ASCII positions, except in `hex4` (bug 1). Recursion is
bounded: the parser at 256 levels, `well_formed` at depth 8, and `evaluate` runs only on
well-formed locks. The state mutex is poisoned only by a panic under the lock, and no code
under the lock can panic. Deliberately out of scope: `std::process::abort` in `store.rs`,
which is fail-closed by design.

## 3. Bounded exhaustive check of the real witness

`cargo test --release --test refinement_bfs -- --nocapture` (`SIGIL_BFS_FULL=1` for the
full alphabet).

The **world** (`proofs/src/world.rs`) has three constellations. C has 4 members and q = 3,
with `w0` as the witness under test. D has 1 member and q = 1. R is a 1-member rogue
constellation that homes no sigil. There are sigils `a`, `b` (homed at C) and `c` (homed
at D). Seven headers have the shapes of `formal/MC.tla`: a same-generation conflict, a
two-home transition, release to generation 1, a jump to generation 2, and more.

The **alphabet** is SPEND of any sigil in any header, with the owner's or an intruder's
signature and a live or expired authorisation, also with the clock one second later (a repeated request must be answered with the stored vote, not a fresh one), plus STATUS. Then RELEASE with a death proof
of any of these shapes: either input of the bound header; seal or votes; from the home, the
rogue or the other constellation; for a phantom tid, for the bound tid itself, or for any
header's tid; with all, or all but one, of the harness-held members; with or without `w0`'s
own votes; with a correct or a wrong parcel.

The **search** is breadth-first to a fixpoint. Each transition restores a real `Witness`
from the parent state's full record table into a fresh redb store on tmpfs and runs one
checked step. It then reopens the store and compares every stored field (`gen`, `tid`,
`vote`, `abstain`, `header`) with the transcription. State identity is the record table
without `log`, and every restored record has an empty log. **That is no longer a claim
that the log never matters**: `log` was write-only when this check was written, but STATUS
with a generation (`status_auths`) and the contested RELEASE (`sealed_candidate`,
`lone_survivor`'s `classify_evidence`) read it now. The search therefore covers the
vote/bind/release record logic from log-less records (the state after a restart from a
compacted store), and not those log readers; they are covered by `tests/status_evidence.rs`,
the Kani harnesses on their pure rules (§2), and, for STATUS evidence, by the checks `Op::Status`
runs (below). Initial states are the empty store plus one a successor's ADOPT could
write: `a` CONTESTED, and `b` bound with `abstain` because the key already voted another
tid at that generation.

| Alphabet | States | Transitions checked | Depth | Time |
|---|---|---|---|---|
| reduced, without the one-second-later SPEND (150 ops) | 521 | 78,150 | 11 | 158 s |
| full, without the one-second-later SPEND (363 ops) | 521 | 189,123 | 11 | 590 s |
| **reduced, with the one-second-later SPEND (171 ops)** | **6,067** | **1,037,457** | 11 | 2,308 s (sharing the CPU with Kani) |
| **CI variant: reduced, without the later SPEND, `SIGIL_BFS_NO_LATER=1` (150 ops), re-run on the current tree with the STATUS-evidence checks** | 521 | 78,150 | 11 | 508 s on a machine with load average 11–14; 222 s on the final tree under lighter load |
| **CI variant with the late bind (SPEC §5.1 step 4a): the 150 ops above plus one SPEND per sigil and header with an expired authorisation and a valid seal (`sealed: true`), 171 ops, `SIGIL_BFS_NO_LATER=1`** | 521 | 89,091 | 11 | 236 s on an otherwise idle 4-core machine; 1,018 s shared with a TLAPS proof run |

`tests/refinement_bfs.rs` had stopped compiling when the record type gained `settled` and the
store's `Loaded` gained eight fields; it builds again (`..Default::default()`, `settled: 0`), and
nothing it checks was weakened. The late bind adds `Op::Spend { sealed }` (SPEC §5.1 step 4a: `model_rust::spend_core` takes `sealed`, `World::add_seal` builds a valid seal of the request's own `(sigil, gen, tid)` by members 1 to q of the home) and the search found no divergence; the 192-op variant with the later SPEND was not rerun. It found no divergence: the CI variant above passes with the same
521 states and 78,150 transitions as before. The 171-op run (6,067 states) was **not** repeated on
the current tree: the attempt was stopped after 29 minutes on a machine shared with three other
jobs (it took 38 minutes in the recorded run), and it is now the `bfs` job of
`.github/workflows/nightly-verify.yml`. The `rust` job of `test.yml` runs the 150-op variant on
every push (`SIGIL_BFS_NO_LATER=1 cargo test --release --test refinement_bfs`) together with
`restart_equivalence`.

**STATUS with a generation.** Every `Op::Status` step now also asks STATUS for generations 0–3 and
the record's own (`Checker::check_status_evidence`), and checks: the reply equals the plain STATUS in
`gen`, `tid` and `votes`; at most `MAX_STATUS_AUTHS` entries, none repeated, each at the asked
generation; each entry names a transition the transcription says the record reports there (its
binding if bound at that generation, or a vote cast there), never another; each entry's `auth` has
the home, lock, salt and header of the request the harness submitted for that header (not
fabricated) and passes `authorises` for exactly the `(gen, tid)` it names; the request changed no
state; and, on the continuous witness started from empty (`Checker::new`, where the log is
complete), every reported transition has its entry. Records restored from a store have no log, so
there only the first group is checked (a restored record reports no evidence, which is correct).
`Checker::do_status_raw` (fuzzing) keeps its own check that an entry is a valid authorisation.

The one-second-later SPEND was added after mutation testing (§3.4) showed that with a single
fixed clock a fresh vote is byte-identical to the stored one, so returning a fresh vote was
invisible. Votes can now carry either timestamp, which is why the state count grows.

No violation of refinement, transcription, frame, persist-before-answer, one tid per
`(sigil, gen)`, death-proof soundness, or **completeness**: every proof the spec oracle
accepts (with exactly-`{witness, time, sig}` seal entries), the witness accepts too.

**What this proves.** For this world and alphabet, every reachable state of the real
witness has been visited, and every step from it is an allowed TLA+ step. Generations,
tids and sigils are few; the Kani proofs cover the record logic for all values.

### 3.2 Exhaustive checks of the lock evaluator and the parser

Kani could not complete these two (above), so they are checked by enumeration instead, on the
real code.

* `cargo test --release --test locks_exhaustive`: every lock of depth ≤ 2 with 1–2 children
  per `all`/`any`, over 9 leaves. The leaves are `after t` and `before t` for t ∈ {−1, 0, 1},
  `never`, a `sig` whose signature is absent, and a `sig` with a real valid signature. That is
  72,009 locks at every clock in {−2..2} and untimed: 360,045 timed evaluations. Each one
  matches an independent evaluator of the §3.5 semantics. eval(now) ⇒ eval(None) always holds;
  this is the monotonicity `Witness::spend` relies on to evaluate a lock once. Batch and single
  verification agree.
* `cargo test --release --test parser_exhaustive`: every input of ≤ 5 bytes over an alphabet of
  JSON punctuation, escapes, digits, whitespace and multi-byte UTF-8 fragments, 3,368,421
  inputs. None panics, and the canonical output of every accepted input re-parses to itself.
  `parse_never_panics_after_unicode_escape` enumerates `"\u` + ≤ 5 alphabet bytes: before
  the bug 1 fix 9,360 of 3,368,421 panicked; now none does.

### 3.3 Restart equivalence

`cargo test --release --test restart_equivalence`. 720 random steps (12 seeds × 60) were
run twice: on a continuously running witness, and on one closed and reopened from its redb
store, with logs dropped, before every step. Replies are byte-identical, and so is the final
state. This shows persist-before-answer leaves nothing a reply depends on in memory only,
and that `log` does not influence the SPEND, RELEASE and plain STATUS replies compared here. It
does influence two replies this test does not compare: STATUS with a generation (`auths`) and a
contested RELEASE that finds a sealed candidate or a lone survivor (§7).

### 3.4 Mutation testing of the harness

`python3 rust/sigil-witness/proofs/mutants.py` copies `rust/` to a scratch directory,
applies one edit to `sigil-witness/src`, and runs the reduced bounded check against it.

| Mutant (edit to `src/`) | What it breaks | Killed by (all checks) | Killed with transcription checks off (`--no-model`) |
|---|---|---|---|
| `release-any-proof` | RELEASE accepts any death proof (the TLA+ mutant `AnyProof`) | SAFETY: death proof the spec oracle rejects | SAFETY, same |
| `proof-any-constellation` | seal-kind evidence from any constellation (TLA+ `AnyConstellationProof`, the fixed v0 double spend) | SAFETY, same | SAFETY, same |
| `votes-proof-any-constellation` | the same for votes-kind evidence | SAFETY, same | SAFETY, same |
| `proof-same-tid` | death proofs made of votes for the bound transition itself | SAFETY, same | SAFETY, same |
| `stale-accepted` | SPEND accepts the generation just below the record's | MODEL: reply differs | **SAFETY: w0 voted two tids at one (sigil, gen)** |
| `release-keeps-vote` | RELEASE leaves the stored vote in place | MODEL: stored vote differs | **SAFETY: vote tid is not the request header's tid** |
| `fastpath-wrong-vote` | a repeated request gets a freshly signed vote, not the stored one | SAFETY: vote let out but not stored (only after the one-second-later SPEND was added; before that it survived) | SAFETY, same |
| `home-ignored` | votes on sigils homed at other constellations | SAFETY: `Home[s] = ConsOf(w)` violated | SAFETY, same |
| `jump-while-bound` | SPEND at a higher generation while bound answers Conflict instead of "release it first" | MODEL: reply differs | survives: no state changes, so this is not a safety bug |
| `expiry-ignored` | binds on an expired authorisation (§5.1) | MODEL: reply differs | survives: TLA+ abstracts time; the owner-side expiry rule is modelled separately in `formal/` |
| `conflict-revotes` | the slow-path Conflict re-binds instead | **survives (equivalent)**: that branch is unreachable, since the fast path answers every same-generation conflict | not run |

All 10 non-equivalent mutants are killed. All 8 that are safety bugs are caught by the safety
and refinement checks alone. The two that only change replies are caught by the transcription
check.

## 4. Fuzzing (cargo-fuzz 0.13.2, libFuzzer, nightly)

`rust/sigil-witness/fuzz/run.sh SECONDS [targets]` (exit status 1 if any target crashed, timed out or ran out of memory). Seeds come from
`cargo run --release --manifest-path proofs/Cargo.toml --bin gen_seeds -- fuzz/corpus`.
`fuzz/coverage.sh` reports line coverage of `src/`.

| Target | What it checks | Execs (40 min) | Edges (cov) | Line coverage of the key file |
|---|---|---|---|---|
| `json_roundtrip` | parser never panics; canonical output is ASCII, re-parses to the same value and is a fixpoint | 57,882,230 | 988 | json.rs 81.5 % |
| `witness_ops` | structured SPEND/RELEASE/STATUS sequences (≤ 48 ops) and mutated requests/proofs, raw sigils, varying clock; every step checked by `checker.rs` (refinement, transcription, one tid per gen, death-proof soundness) | 482,142 (+95,500 in a 5-min re-run after the one-second-later SPEND was added) | 5,170 | witness.rs 81.5 %, proofs.rs 89.1 % |
| `witness_http_body` | raw bodies through the server's parse → object → field path, sequences of up to 8 messages, then the same checks | 3,974,073 | 3,401 | json.rs 81.2 %, witness.rs 67.6 % |
| `locks_eval` | evaluate never panics; batch = single verification; monotone in time; true ⇒ well formed; agreement with a spec oracle on generated locks (shape rules, depth 8, 64 nodes, sig/multi/hash/equivocation/time semantics) | 2,133,942 | 3,405 | locks.rs 99.2 % |
| `proofs_verify` | mutated seals, death proofs and equivocation proofs: no panic; batch = single; accepted ⇒ valid per the spec oracle (genuine votes only); `votes_of_seal` never lets an entry override the seal | 404,767 | 4,085 | proofs.rs 97.1 % |

The only crash was bug 1, found by `json_roundtrip` after about 10,000 executions with the
known-bug filter off (`FUZZ_FLAGS=--no-default-features`). The filter
(`fuzzgen::hits_known_parser_panic`) is on by default so the campaigns could run past it.
LibFuzzer flagged "slow units" during runs that overlapped an out-of-memory CBMC run; re-run
alone, every one takes under 1 s including start-up.

### 4.1 Eight targets on the current tree

The original campaign above predates the `ed25519-dalek` 3 / `curve25519-dalek` 5.1, `sha2` 0.11
and `rand_core` 0.10 upgrade, the TLS listener, the admin listener, bonds, stamp tokens and
`init-store`. After it the fuzz crate was rebuilt on the current tree (nightly toolchain,
cargo-fuzz 0.13.2; no source change was needed for the upgrades), three targets were added for
that surface, and every target was run once for 60 s and once for 10 minutes, one at a time, on a
4-core machine shared with other jobs. No target crashed, timed out or ran out of memory.

| Target | New | What it covers | Execs, 60 s | Execs, 10 min | Peak RSS |
|---|---|---|---|---|---|
| `json_roundtrip` | | as above | 2,933,282 | 15,856,804 | 584 MB |
| `locks_eval` | | as above | 231,314 | 1,379,211 | 665 MB |
| `proofs_verify` | | as above | 27,584 | 199,068 | 464 MB |
| `witness_ops` | | as above | 65,968 | 293,085 | 515 MB |
| `witness_http_body` | | as above: the body parse and field path into `World`, not the router | 141,239 | 1,387,015 | 484 MB |
| `server_router` | yes | the real axum router through `router_with_bonds` / `router_with_tokens`, ungated and gated to the public and the admin listener, with admin and stamp tokens configured or not: raw method, path (operator methods and `/v0/info`, `/v0/bonds`, charters, spend and the rest, with percent-encoded characters and suffixes such as `%2f`, `?`, `/..`), `Authorization` header (valid, wrong, wrong scheme) and body (including a well-formed `sell_stamp`). Asserts: a POST path containing `%` is 404; the public listener answers every operator call 403; an operator call is 200 only with the admin token, or the stamp token for `sell_stamp`, and 403 without a valid one; the admin listener serves nothing but the operator calls and `GET /v0/info`; a 200 body is a JSON object with `ok`. A rate-limited router has to survive the same requests | 141,154 | 1,130,506 | 500 MB |
| `store_open` | yes | `Store::open` and `Witness::open` on a redb file whose rows are arbitrary (every kind `store.rs` reads, keys without a separator, junk values), then the read-only calls over what was restored. Run without AddressSanitizer (about 100 executions per second against 15 with it) | 990 (with ASan) | 60,931 | 42 MB |
| `bonds_body` | yes | `server::bonds_body` on arbitrary file bytes: always one JSON object with `ok`; a served document is the file's bytes with the five whitespace bytes trimmed | 1,507,734 | 10,001,802 | 500 MB |

The router target was checked by mutation: with the `%` check of `plain_method_path` removed it
fails within 39 executions (`POST /v0/%62%6fnds?m=%73 was not an unknown path`); the source was
restored afterwards.

Coverage (`fuzz/coverage.sh`, line coverage of `src/` reached by that target's corpus): the
`server_router` corpus covers `gate`, `plain_method_path`, `admit`, `check_admin` and `bonds_doc`
completely, `read_body` except the two body-too-large and timeout arms, and 36.8 % of `server.rs`
as a whole (the rest is the standby router and the TLS and connection loop). `bonds_body` covers
`server::bonds_body` completely except the over-4-MiB cut-off; `store_open` covers 60.5 % of
`store.rs` lines.

**Deliberately not fuzzed.** (1) The standby router (`standby_router`, `/v0/probe`, `/v0/succeed`):
a second router with its own token check, but building a standby takes a full succession world;
it has Rust tests and the Python twin. (2) The TLS handshake and `load_tls`: rustls is the parser,
the files are the operator's, and `tests/tls.rs` covers the configuration. (3) `check_marker` and
the `init-store` driver in `main.rs`: the marker is one row of the store and is read by `store_open`;
`check_marker` only compares three strings with `unwrap_or`, and `init-store` is exercised by
`tests/init_store.rs` and `tests/integration/test_store_init.py`. (4) Bodies large enough to
reach the 1 MiB and 256 MiB limits. (5) The Python bonds, desk and wallet parsers (red-team tests
instead).

## 5. Differential testing against the Python reference

```
cargo build --release --manifest-path rust/sigil-witness/proofs/Cargo.toml --bin diff_driver
PYTHONPATH=. python3 rust/sigil-witness/proofs/diff/differential.py --episodes 3000 --seed 7
PYTHONPATH=. python3 rust/sigil-witness/proofs/diff/differential.py --episodes 1000 --seed 11 --empty-charter
PYTHONPATH=. python3 rust/sigil-witness/proofs/diff/differential.py --canonical --texts 50000 --corpus rust/sigil-witness/fuzz/corpus/json_roundtrip
```

The same random requests are serialised once with `json.dumps` and sent to an in-process
`sigil.witness.Witness` and to the real Rust `Witness` (through `diff_driver`). The requests
are SPENDs over 14 parcels with sig/multi/time/hash/equivocation/never locks in 3–4
constellations, multi-input headers, varied expiry and signers, and 15 % structurally
mutated. The RELEASEs carry death proofs from the home, the rogue or other constellations,
with all or some signers, with the witness's own votes, and 25 % mutated. There are also
STATUS calls. Replies are compared byte for byte, and after each agreed step the STATUS of
every sigil is compared too. The reference was merged at `fc8a82b` (successor-bound FREEZE,
CONTESTED candidates); those changes are rotation-only and do not touch
SPEND/RELEASE/STATUS of a non-contested record.

| Run | Steps | Agreed votes / releases / conflicts | SAFETY | STATE | PANIC | Other divergences |
|---|---|---|---|---|---|---|
| seed 7, 3,000 episodes | 108,753 | 15,221 / 8,072 / 2,578 | 0 | 0 | 0 | 427 seal entries with extra keys; 135 integers beyond i128; 24 + 6 + 1 other deliberate type strictness (see below) |
| seed 11, 1,000 episodes, empty charter registered | 34,841 | 4,980 / 2,497 / 861 | **56, all bug 2** | 0 | 0 | as above |
| canonical, 56,040 texts (incl. 6,040 fuzz-corpus files) | | 39,720 identical encodings | **5 different encodings (bug 5)** | | 0 | 8,080 refused by Rust only (integers beyond i128, lone surrogates); 0 accepted by Rust only |

**Deliberate strictness** is behaviour where Rust abstains and Python votes or releases.
It is a liveness difference only, documented in the source.
* A seal vote entry with keys besides `{witness, time, sig}` is refused (`proofs.rs`).
* JSON outside Rust's value range is refused: integers beyond i128, lone surrogates,
  NaN/Infinity, nesting deeper than 256.
* Header inputs must be `[string, int]` pairs. Python unpacks any 2-iterable, so a
  2-character string `"ab"` counts as an input, and it tolerates non-string sigils in
  other inputs.
* Header generations must be below 2^62.
* A death proof's `gen` must be an integer. Python's `==` also accepts `false` and `1.0`.

**Harness artefacts found and fixed on the way** (not bugs).
* The first STATE divergence came from the driver mutating objects it shared with the
  in-process reference: the world's locks, the witness's stored `header`, and the vote dicts
  that the in-process `Witness.status()` returns by reference. Over HTTP these are copies.
  The driver now deep-copies before mutating.
* The same sharing had silently disabled most spends, which explained the early low vote
  counts.

## 6. Bugs found

Every bug has a test in `rust/sigil-witness/proofs/tests/bugs.rs` that failed before its fix
and passes after it (`cargo test --release --test bugs`, run in CI). Fixes:

1. `Parser::hex4` reads the four hex digits as bytes, so a multi-byte character is a parse
   error, not a panic.
2. `quorum(0)` is 1, and both implementations' `verify_chain` refuse a charter whose witness
   list is empty or repeats a key.
3. The store parses values with a nesting limit of `MAX_DEPTH + 16`, so whatever a request
   could carry still loads after a restart.
4. Lock evaluation memoises the equivocation result per witness key (Rust and Python), so each
   proof is verified at most once per request. Later hardening: an unlock may carry at most 64
   equivocation proofs (`MAX_EQUIVOCATIONS`, equal to the lock node limit, so no satisfiable
   lock is lost; SPEC §3.5), in both implementations, and the Rust server runs SPEND, RELEASE,
   gossip, FREEZE and ADOPT on the blocking pool (`spawn_blocking`).
5. On an exact tie between two shortest digit strings, `py_float_repr` takes the even last
   digit, as Python's `repr` does (checked against the exact decimal expansion).
6. `store::load` treats any `frozen` value other than `false`/`null` as frozen.

| # | Severity | Where | Summary | Test |
|---|---|---|---|---|
| 1 | Low–Medium | `json.rs` `Parser::hex4` | remote panic on `"\u` + non-ASCII bytes | `bug1_…`, `parse_never_panics_after_unicode_escape`, `fuzz/regressions/json_roundtrip/hex4-char-boundary` |
| 2 | Low | `charter.rs` `faults`/`quorum` | `quorum(0) = 0`: an empty charter accepts unsigned seals and death proofs | `bug2_…`, differential `--empty-charter` |
| 3 | **High** (availability) | `witness.rs` + `store.rs` + `json::MAX_DEPTH` | one deep but accepted SPEND makes the store unloadable: the witness never restarts | `bug3_…` |
| 4 | Medium (DoS) | `locks.rs` `Ctx::ev` "equivocation"; also `sigil/locks.py` | lock evaluation costs #nodes × #proofs signature checks | `bug4_…`, `tests/test_rust_verification_findings.py` |
| 5 | Low | `json.rs` `py_float_repr` | exact-tie floats are encoded differently from Python, so hashes differ | `bug5_…`, differential `--canonical` |
| 6 | Low (latent, fails open) | `store.rs` `load` | `frozen` stored as a successor hash (the reference's format since `fc8a82b`) loads as not frozen | `bug6_…` |

None of them lets an honest Rust witness sign two tids at one `(sigil, gen)`. Bug 2 lets the
witness release on evidence the reference rejects, but only for a home constellation that
violates the §8 fault assumption, so it falls outside the theorem.

### Bug 1: the JSON parser panics on `\u` followed by non-ASCII bytes

`Parser::hex4` slices `&self.src[self.i..self.i + 4]`. When a multi-byte UTF-8 character
straddles `i + 4`, this panics with "byte index is not a char boundary".

**Reproduction.**
```
curl -X POST --data-binary $'{"sigil":"\\u111\xc3\xa9"}' http://127.0.0.1:PORT/v0/status
```
The reply is empty (curl exit 52). The server prints the panic and keeps serving, because
the binary unwinds on panic.

**Impact.** Any unauthenticated client can drop its own connection and spam the log; a
build with `panic = "abort"` would crash the witness. libFuzzer found it in about 10,000
executions; the exhaustive enumeration finds 9,360 inputs of ≤ 8 bytes that trigger it.

**Fix.** Work on bytes:
```rust
fn hex4(&mut self) -> Result<u32, ParseError> {
    let h = self.s.get(self.i..self.i + 4).ok_or_else(|| self.err("truncated \\u escape"))?;
    let mut v = 0u32;
    for &c in h {
        v = v * 16 + (c as char).to_digit(16).ok_or_else(|| self.err("invalid \\u escape"))?;
    }
    self.i += 4;
    Ok(v)
}
```
Also consider a catch-panic layer in `server.rs` that answers 500, as the reference does.

### Bug 2: `quorum(0) = 0`

`faults(n) = n.saturating_sub(1) / 3` gives `f = 0`, so `q = 0`. SPEC §7 has
`f = ⌊(n−1)/3⌋ = −1` and `q = 1`, and Python's `(n - 1) // 3` agrees.

**Effect.** For a registered constellation whose charter lists no witnesses (both
implementations load one, since `verify_chain` does not reject it):
* `verify_seal` accepts a seal with no member votes;
* `proves_dead` accepts a death proof made only of non-member votes;
* `verify_chain` accepts a successor charter with zero signatures.

The differential run with an empty charter registered shows 56 RELEASEs that the reference
refuses.

**Fix.** Either `pub fn quorum(n: usize) -> usize { if n == 0 { 1 } else { n - faults(n) } }`,
or (better, in both implementations) make `verify_chain` reject charters with an empty or
duplicated witness list, as `charter_body` already does when one is created.

### Bug 3: a deeply nested SPEND bricks the store

The server accepts bodies nested up to 256 levels (`json::MAX_DEPTH`). The witness stores
the authorisation (`salt`, `header`, `unlock`) inside `record.log[i].auth`, two levels
deeper than in the body. On the next start, `Store::open` parses each record with the same
limit, fails with `corrupt store value: … nesting too deep`, and the witness refuses to
start.

**Reproduction.** `bug3_deep_request_bricks_the_store_on_restart` sends a SPEND whose
`salt` is 254 nested arrays: the body depth is exactly 256, the witness votes, and reopening
the store fails. The salt is chosen by the parcel's owner, so anyone can do this to every
witness of a constellation with one request each. It is fail-closed (no equivocation), but
the witness stays down until an operator edits the store by hand. The reference is not
affected: it refuses such requests while hashing, and its loader accepts far deeper JSON.

**Fix.** Parse store values without the request limit, for example a
`json::parse_with_limit(bytes, MAX_DEPTH + 16)` used by `store::load`, since stored values
are produced by the witness itself. In addition, or instead, refuse requests deeper than
`MAX_DEPTH - 8` in `server.rs`. Add the test as a regression.

### Bug 4: equivocation-lock evaluation is O(#nodes × #proofs)

Each `{"op":"equivocation"}` node runs `verify_equivocation` on every proof in
`unlock.equivocations`. A proof whose cheap field checks pass but whose signatures do not
verify costs three Ed25519 verifications (a failed batch check, then two single ones).

**Cost.** With 63 nodes, the work is 63 × #proofs. A 1 MiB unlock holds about 1,400 proofs,
which is roughly 5 s of CPU per evaluation; a failed SPEND evaluates twice. SPEND runs on
the async worker threads (only RELEASE uses `spawn_blocking`), so a handful of concurrent
requests stall every reply.

**Measurements.** With 60 proofs: 1 node takes 5.6 ms, 63 nodes take 229 ms (ratio 41). The reference has the same
structure (ratio 44, inside its single dispatch lock).

**Fix.**
* Memoise per proof in `Ctx`, as `has_sig` already is: a
  `RefCell<Vec<Option<bool>>>` indexed like `equivocations`. Check the cheap `a.witness`
  filter first.
* Cap the number of equivocation proofs and signatures considered, for example 16.
* Run `spend` in `spawn_blocking`.

### Bug 5: canonical float encoding differs from Python on exact ties

When two shortest digit strings both round-trip to a double and are exactly equally close
to it, Python's `repr` (David Gay's dtoa) picks the even last digit; Rust's `{:e}` picks
the other one. Example: `1966098015293243369E-3`; Python gives `1966098015293243.2`, Rust
gives `…243.3`. The double is exactly `…243.25`.

**Impact.** `H(...)` of any value containing such a float differs between the
implementations, including `sigil_of` and the `tid`. The owner signs the reference's tid,
so the Rust witness only refuses: an interop and liveness bug, not theft. The canonical
differential hit it 5 times in 39,725 texts both sides accept.

**Fix.** After `{:e}`, if decrementing or incrementing the last digit gives a string that
also parses to `x` and lies at exactly the same distance, choose the even digit. Equal
distance is checked exactly by comparing the decimal midpoint with `x`'s exact expansion,
e.g. `format!("{:.1100e}", x)` trimmed. Alternatively port Python's
`float_repr_style='short'` rule. Add these five cases to `tests/gen_vectors.py`.

### Bug 6: the `frozen` entry in the reference's new format loads as not frozen

Since `fc8a82b`, the reference stores `frozen` as the hash of the one successor charter it
froze for (`true` only in older stores). `store.rs` documents the same entry kinds, but
`load` sets `out.frozen = value == Json::Bool(true)`, so a hash loads as **not frozen**, and
the witness would vote again after a restart.

**Impact.** Latent: the Rust witness never freezes and does not read Python's sqlite stores.
But it fails open, and it will matter as soon as FREEZE is ported or stores are migrated.

**Fix.**
```rust
"frozen" => out.frozen = !matches!(value, Json::Bool(false) | Json::Null)
```
Keep the successor hash, so a later FREEZE for a different successor is refused, as in the
reference.

### Informational (no test)

* **Batch Ed25519 verification.** `ed25519-dalek`'s batch equation is documented as able to
  accept signatures that single verification rejects. This only concerns signatures made
  with keys their holder controls, and is already noted in BENCHMARKS.md. In every fuzzing
  campaign above, with honest and randomly corrupted signatures, batch and single
  verification gave the same verdict.
* **Storage growth without stamps.** Anyone can create sigils homed at a witness, and each
  SPEND stores up to 1 MiB of authorisation forever. The Rust witness now supports `--stamps`,
  as the reference does, which is the intended answer; without it the growth remains.
* **Rotation divergence (resolved).** The Rust witness now implements FREEZE, ADOPT and the
  RELEASE of CONTESTED records exactly as the reference (golden vectors). A CONTESTED record
  with no candidates, the only kind the bounded check (§3) starts from, is refused as before.

## 7. Ported after the verification: not covered by §1–§5

Rotation (FREEZE, ADOPT, RELEASE of a CONTESTED record), stamps, gossip storage, the
`/v0/freeze` and `/v0/adopt` endpoints with their admin token, and the move of SPEND to the
blocking pool were added after the work above. They are **tested, not verified**:

* **Tested:** golden vectors replayed byte for byte against the reference (`tests/vectors.rs`:
  rotation, stamps and gossip scripts, the equivocation cap); Rust tests of restarts and the
  HTTP admin path (`tests/rotation.rs`); `bench/interop.py` against Rust processes and mixed
  constellations, including both rotation regressions of `RotationRegressionTests`; all of
  §2–§5 still pass unchanged (the record type gained `candidates`, which the BFS harness now
  initialises).
* **Partly covered since:** the generation, abstention and "top of the evidence" arithmetic of the
  contested RELEASE and of the lone-survivor binding is proved against the TLA+ guards
  (`ReleaseCand`, `ResolveContested`, `LoneSurvivor`) on the shipped functions, by the Kani
  harnesses of §2 marked *new* (`lone_top`, `votes_not_above`, `abstains_at`, `after_kills`,
  `skip_own_votes`; they were extracted unchanged from `release_inner`, `sealed_candidate` and
  `lone_survivor` so that the harnesses run the shipped code). **Still not mechanised:** which
  bindings of the record's log are alive, dead or sealed (`classify_evidence`, `proves_dead`,
  `verify_seal`: signatures and `Json`, out of Kani's practical reach, so the harnesses take the
  classification as given), the choice among the three outcomes (sealed candidate, lone survivor,
  unbound) in `release_inner`, and the persisted record. The guard harnesses prove each
  clause equal to the spec's; that the code applies them to the right inputs is tested only
  (`tests/rotation.rs`, the golden scripts, scenario M of the Python rotation tests).
* **Not covered:** the Kani transcription (`model_rust.rs`) models only SPEND and RELEASE of a
  bound or unbound record, so the refinement proofs say nothing about ADOPT, FREEZE or the
  candidate-removing RELEASE as a whole. The bounded exhaustive check starts from a CONTESTED record
  without candidates, so it never exercises a successful contested RELEASE. The differential
  driver and the fuzz targets do not generate FREEZE, ADOPT, stamps or gossip. The rotation
  safety argument for ADOPT rests on the reference's TLA+ model (`formal/MC_rot_sibling*.cfg`)
  plus the vectors that pin the Rust code to the reference; there is no mechanised link
  between the Rust ADOPT and that model.
* **Concurrency to keep in mind:** membership, the frozen flag and the records share one
  mutex, so a SPEND or RELEASE that raced a FREEZE commits before the FREEZE snapshot or is
  refused; ADOPT holds that mutex for its whole run (it is an operator call on a witness that
  votes on nothing yet). Stamp redemption checks, verifies outside the lock, then inserts
  atomically. Gossip copies the registry only when it learns a chain (copy on write).
* **Big integers:** stamps use `num-bigint-dig` (prime generation and `modpow`). Signing is not
  constant time, exactly like the reference's `pow(blinded, d, n)`; the key never signs
  anything secret-dependent for a client other than the blinded value it chose.

## 8. Tools

| Tool | Status |
|---|---|
| cargo-fuzz 0.13.2 + libFuzzer (rustc 1.102.0-nightly) | installed (`cargo install cargo-fuzz --locked`); llvm-tools-preview for coverage; used for §4.1 |
| Kani 0.68.0 (CBMC 6.11.0, toolchain nightly-2026-08-21) | installed (`cargo install --locked kani-verifier --version 0.68.0 && cargo kani setup`); compiles the current dependency graph; §2 |
| Verus | **not installed**: it is distributed only as GitHub release binaries, and the proxy answers 403 for `github.com/verus-lang/verus/releases` and `api.github.com/repos/verus-lang/verus/releases`. TLS verification was not disabled. Kani plus the exhaustive check of the real code stand in for it |
| proptest / quickcheck | not needed: the exhaustive check and the hand-written PRNG in `restart_equivalence.rs` cover the same ground without new dependencies |
| `.github/workflows/nightly-verify.yml` | the commands above (fuzz `run.sh`, `proofs/kani.sh --completing`) were run locally, and the workflow itself was executed on GitHub (as a pull-request run, since removed) on commits da45fad and 3be1757 and passed: all 8 fuzz targets at 60 s each with no crash, and the Kani harnesses that complete. It now runs on the schedule and on `workflow_dispatch` only |
| TLC / TLAPS | not re-run here; `formal/check.sh` covers them (VERIFICATION.md) |
