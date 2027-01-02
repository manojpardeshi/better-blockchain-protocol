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
| Kani proofs on shipped functions | quorum arithmetic (all `usize`); the pure rules of the contested RELEASE and the lone-survivor binding (lists of ≤ 3, any generation); what the checked log entries mean (`witness::select_evidence`, logs of ≤ 4) and the choice among the release outcomes (`release_outcome`, `lone_choice`); the field comparison of the late-bind guard (`seal_names`); which transitions STATUS reports, for small shapes (`status_reported`), and the evidence it attaches (`match_evidence`); what each check of a handover log entry may make of it (`classify_entry`); **`verify_seal` by composition** (§2.1): every step it is made of, and the steps run together over abstract entries; monotonicity in time of the lock evaluator's leaves and the induction step over its nodes (`eval_node`); **the JSON parser step by step, its loop and `parse` over them** (§2.2): the step, the lexing steps, `drive` and `parse_with_depth` on input of any length up to 2^40 bytes, with loop contracts | proved, against the TLA+ guard or documented rule each implements, within the bounds of §2. 86 harnesses complete. 10 more ("stretch": `votes_of_seal` over `Json`, the parser in one run) never have; the compositional ones of §2.1 and §2.2 stand in for them, with the assumptions listed there, and exhaustive tests (§3.2) |
| Exhaustive bounded checks of shipped functions | lock evaluation: 72,009 locks × 6 clock readings; parser: all 3.4 M inputs of ≤ 5 bytes over a 20-symbol alphabet and every valid UTF-8 input of ≤ 4 bytes (386 M); `votes_of_seal`: 14,112 seals; `status_reported`: 4 M inputs; the late-bind guard: every one-field deviation from a valid seal | locks are monotone in time and match the spec semantics; the parser never panics on these, and 9,360 inputs of the form `"\u` + ≤ 5 bytes panicked before the bug 1 fix |
| Wallet-proof assumptions on the real witness (§3.5) | every state reachable from an empty witness with a small alphabet: 517 states, 22,748 transitions | F1–F3, the witness's share of F4, and "reports nothing it never bound" hold; one seeded mutant per assumption is killed |
| Bounded exhaustive check of the real witness | every state reachable with a 171-op alphabet (3 sigils, 7 headers, gens 0..3, two clock readings, 84 death-proof shapes; since the late bind the reduced alphabet also has a sealed expired SPEND: 192 ops with the later SPEND, 171 without it), and with a 363-op alphabet (276 proof shapes, one clock reading, measured before the late bind) | 6,067 states / 1,164,864 checked transitions (192 ops), and 521 / 189,123 (363 ops); no violation. All 10 non-equivalent seeded mutants are killed (§3.4) |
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

`cd rust/sigil-witness/proofs && ./kani.sh --completing` runs the 86 harnesses that finish, one
`cargo kani --harness` each, with a wall-clock limit per harness, and exits 1 on a failed, errored,
out-of-memory or timed-out one; `./kani.sh --stretch` runs the 10 that do not finish (the nightly job
`kani-stretch`: a timeout there passes, a failed check does not) and `--all` runs both (logs in
`proofs/kani-logs/`). All are in `src/kani_proofs.rs`. `Cargo.toml` turns on Kani's unstable
`function-contracts`, and `stubbing` for the harnesses that stub a function and passes CBMC
`--max-field-sensitivity-array-size 4096`.

**Measured.** Kani 0.68.0 (its bundled toolchain is nightly-2026-08-21, rustc 1.100.0-nightly)
compiles the current dependency graph unchanged. Times are wall-clock seconds of one full
`./kani.sh -t 1200 --completing` run on a 4-core, 15 GB machine that was also running the mutation
tests, so they are upper bounds; together about 13 minutes.

The 13 harnesses added after that run (the rows from `seal_entry_never_overrides_a_seal_field` on)
were each run alone on the same kind of machine, under a 9.5 GB address-space limit; their times and
peak memory are in the table. They add about 12 minutes to `--completing`. The heaviest needs about
7 GB.

The 17 harnesses of §2.1 and §2.2 were added later, when the parser became a state machine and `verify_seal`
was split into its steps; their times in §2.1 and §2.2 are from the run below, their peak memory from
single runs under the same 9.5 GB limit. One full `./kani.sh -t 1200 --completing` run of the 54, on a
4-core machine shared with the integration tests, took 38 minutes (the sum of the harnesses' times),
all successful; the nightly job's limit is 90 minutes, which leaves room for installing Kani.

The last 15 harnesses (the UTF-8 fact, `Tree`, `Map` and `SealValue` ones of §2.1 and §2.2) came with
a run of all of them at once. **One `./kani.sh -t 1200 --completing` run of the 77, all successful,
took 114 minutes** (first build included) on a 4-core, 15 GB machine shared with other work: other
agents' builds, TLAPS and tests, and alongside it `cargo test`, the long differential test, the
integration tests and fuzzing (load average 3 to 40). The longest harness took 11 minutes
(`seal_entry_never_overrides_a_seal_field`), the peak resident memory of a harness was about 6.5 GB.
The times of these 15 and of the parser harnesses below are from that run. The nightly job's limit is
150 minutes.

The 8 harnesses added after that (the `_of_any_length` ones of §2.2 and `votes_of_seal_whole_*` of §2.1)
were run by `kani.sh` on a 4-core machine shared with other work; their times are in the tables and add
about 10 minutes, so the 62 take about 48. (`tree_is_a_sink_*` and `map_set_*`, added later still,
need `--object-bits 12` too.) They need flags that `kani.sh` (`flags_for`) and
`mutants.py` pass: `-Z loop-contracts` for the parser ones, and `--object-bits` 8 or 12 (with CBMC's
default of 16 they run out of memory at the 9.5 GB limit; with too few it stops with "too many addressed
objects", so a wrong number cannot pass a harness).

**The current tree: one `./kani.sh -t 1200 --completing` run of the 86, all successful, took 7,555 s
(126 minutes)** on the same kind of machine, shared with other agents, the proofs crate's tests and the
fuzz targets. The peak resident memory of a harness was 7.1 GB
(`seal_entry_never_overrides_a_seal_field`), under a 9.5 GB address-space limit; the longest took
11 minutes (`map_set_is_a_sorted_insert_2`). The nightly job's limit is now 180 minutes.

**What made harnesses tractable.** CBMC loses constant propagation on heap objects, so it unrolls the
recursive drop and clone glue of `Json` exponentially, and a `Vec` of symbolic length runs it out of
memory. What worked: (1) pure functions extracted from `witness.rs` and `locks.rs` (no behaviour or
wire change: the test suite and the vector replay pass unchanged), so a harness targets the decision
and not the `Json` around it; (2) one harness per concrete list length or combinator, which together
cover the statement; (3) `drop_in_place` stubbed to leak where `Json` remains (sound here: no type
has a `Drop` with an effect other than freeing); (4) the field-sensitivity flag, without which the
`Json` harness runs out of memory; (5) a function generic over what CBMC cannot handle, given small
array stand-ins (`Fields`, `EvidenceIndex`, `EntryChecks`, `valid_signers`' closures); (6) no list
that grows: with a `retry` list in the signature tally CBMC ran out of memory at 8 GB even for
concrete first signatures, and with fixed-length flags the fully symbolic harness takes 50 s;
(7) composition: a pure part is proved for all its inputs and the composition is run with what
steers its control flow (who signed, which entry is refused) concrete, one assignment at a time. A
single assignment with a symbolic choice behind it ran out of memory at 9.5 GB; (8) a parser with no
recursion, whose one step can be checked from any state.

| Harness | Code | Bounds / assumptions | Result | Time |
|---|---|---|---|---|
| `quorum_intersection_all_n` | real `charter::{faults, quorum}` | every `n: usize` | **SUCCESSFUL**: no panic or overflow; `q ≥ 1`; `q ≤ n`; for `n ≥ 1`: `3f < n`, `2q ≥ n + f + 1` (Lemma 1 counting), `2f < q` (Lemma 2 counting) | 27 s (includes the first build) |
| `quorum_of_empty_charter_is_one` | real `quorum` | `n = 0` | **SUCCESSFUL**: `quorum(0) = 1` (bug 2, fixed: it used to be 0) | 2 s |
| `init_satisfies_invariant` | transcription | | **SUCCESSFUL**: `Init` satisfies `inv`, and α(empty) = TLA+ `Init` | 3 s |
| `spend_refines_tla_and_preserves_invariant` | `model_rust::spend_core` | every record (gen any i128 in [0, 2^62], tid any of 6 or CONTESTED, vote, abstain free), absent records, any authorisation/expiry outcome **and any late-bind evidence outcome (`sealed`, SPEC §5.1 step 4a)**, `0 ≤ g < 2^62`, any tid; histories of ≤ 2 earlier votes | **SUCCESSFUL**: stutter, or exactly TLA+ `Spend`; a conflict carries only our vote for another tid at the same gen; `inv` preserved. That the code sets `sealed` only for a seal of exactly this binding is `seal_names_only_the_exact_binding` (the fields) and `late_bind_guard` (the whole guard) | 8 s |
| `release_refines_tla_and_preserves_invariant` | `model_rust::release_core` | same | **SUCCESSFUL**: only from bound non-contested records with a valid proof; exactly TLA+ `Release`; `gen + 1` never overflows; `inv` preserved | 6 s |
| `lone_top_is_lone_local` | **real** `witness::lone_top` (the "top of the evidence" test of `lone_survivor`, extracted unchanged from it) | binds: ≤ 3 `(gen, tid)` pairs, gens any i128 in [0, 2^62], tids any `u8`; `g`, `t`, "a seal settles generation g" free | **SUCCESSFUL**: equals `LoneLocal`'s conjunct "every `b2 # b` has `b2[1] < b[1]`, or `Sealed(b) /\ b2[1] = b[1]`" | 15 s |
| `votes_not_above_is_resolve_ok` | **real** `witness::votes_not_above` (used by `sealed_candidate` and `lone_survivor`) | ≤ 3 votes, each with a generation or none | **SUCCESSFUL**: equals `ResolveOK` / `LoneLocal`'s `\A o \in Own : o[1] <= b[1]`; a vote whose generation cannot be read makes it fail (closed) | 6 s |
| `abstains_at_is_spec_abst` | **real** `witness::abstains_at` | ≤ 3 votes `(gen, tid)` | **SUCCESSFUL**: equals `\E o \in Own : o[1] = b[1] /\ o[2] # b[2]`; an unreadable generation never matches, a missing tid counts as another tid | 8 s |
| `after_kills_composes_release_cand` | **real** `witness::after_kills` (the generation after a contested RELEASE killed candidates, also `top` of `sealed_candidate`) | ≤ 3 killed generations, any gen | **SUCCESSFUL**: result ≥ old generation and above every killed one, and is the least such; each running prefix is an admissible `ng` of a one-candidate `ReleaseCand` step (`CandGenOK`: `ng >= g0`, `ng > c[1]`) | 18 s |
| `contested_release_unbound_gen_is_release_cand` | **real** `after_kills` + `skip_own_votes` | ≤ 3 killed, ≤ 3 own votes | **SUCCESSFUL**: when every candidate died (no seal, no lone survivor) the new generation also satisfies the last step's guard `rest = {} => \A o \in Own : o[1] < ng`, and is never raised further than that needs | 25 s |
| `seal_top_is_resolve_top_and_ok` | **real** `after_kills`, `votes_not_above` | ≤ 3 killed, ≤ 3 own votes | **SUCCESSFUL**: `sealed_candidate`'s `top <= g + 1 && votes_not_above(g)` is exactly `ResolveTop /\ ResolveOK` of `ResolveContested` | 19 s |
| `lone_survivor_binding_never_equivocates` | real `lone_top`, `votes_not_above`, `abstains_at` + transcription `spend_core` | ≤ 3 evidence binds, ≤ 3 own votes, tids < 6; guards assumed true; `g < 2^62` | **SUCCESSFUL**: the record `lone_survivor` writes (`gen = g`, bound to `t`, `abstain = abstains_at(..)`) has every own vote at or below `g`, abstains if one at `g` names another tid, and from it `spend_core` never signs a vote at a generation where the history holds another tid. Four `cover!`s are satisfied (the checks are not vacuous) | 22 s |
| `time_leaves_are_monotone` | **real** `locks::{time_after, time_before}` (the only code through which the clock reaches a verdict) | all `i128` times and clocks | **SUCCESSFUL**: `eval(Some(now)) ⇒ eval(None)` for `after` and `before`, both always hold with no clock, and each equals `now >= t` / `now < t` | 2 s |
| `lock_eval_monotone_in_time_{all,any}` | **real** `locks::eval_tree`, the recursion `evaluate` runs | one `all` or `any` over 0, 1 or 2 leaves of every kind (fact, `after`, `before`), any verdicts, `i128` times and clock | **SUCCESSFUL**: `eval(Some(now)) ⇒ eval(None)`, and the combinator equals the conjunction or disjunction of its leaves. This is **narrower** than the harness it replaces (`lock_eval_monotone_in_time`, which stated it for whole JSON locks of depth ≤ 2 through `evaluate` and did not finish): it is the step of a structural induction whose base is `time_leaves_are_monotone`; the step for arbitrary children is `lock_eval_monotone_induction_step` below; the JSON reading of a node is not machine-checked, and whole locks are checked exhaustively (§3.2) | 31 s, 28 s |
| `select_evidence_is_retention_rule_{1,2,3,4}` | **real** `witness::select_evidence` (what `classify_evidence` does with the entries after its checks) | logs of exactly 1 to 4 findings, every entry any kind, gen and one of 3 tids, voter and member flags and the cap free; the shipped `HashSet` index replaced by an array one with the same operations | **SUCCESSFUL**: entry by entry, what is kept in the log and in `kept` is the retention rule of SPEC §5.4, whatever the order of the log. Longer logs are an informal argument | 9, 16, 56, 117 s |
| `lone_choice_is_lone_local` | **real** `witness::lone_choice` (the decision of `lone_survivor`) | ≤ 3 distinct binds, dead tids, seal and ≤ 3 own votes free | **SUCCESSFUL**: takes bind `i` iff `LoneSurvivor` allows it: the only live tid, the record's candidate, every other bind below it (or level when sealed), no own vote above | 202 s |
| `release_outcome_chooses` | **real** `witness::release_outcome` (the choice in `release_inner`) | ≤ 3 killed, ≤ 3 own votes, a seal candidate and a lone survivor each present or not | **SUCCESSFUL**: the sealed candidate if any (the lone survivor is then not looked for), else the lone survivor, else unbound past every killed candidate and own vote if none is left, else still contested | 18 s |
| `seal_names_only_the_exact_binding` | **real** `witness::seal_names` (the field comparison of `sealed_for`) | strings of one symbolic letter, any `i128`, each of the five fields present or not | **SUCCESSFUL**: true iff all five are there and equal what was asked. `verify_seal` (the quorum's signatures) is not part of it | 52 s |
| `status_evidence_is_of_what_it_names_{1,2}` | **real** `witness::match_evidence` (evidence matching of `status_auths`) | 1 or 2 wanted transitions, 3 binds (some unreadable), any scan limit and cap | **SUCCESSFUL**: each wanted transition gets the evidence of the first bind of exactly it, never another's, and gets one if the log has a bind of it within the scan limit | 19, 43 s |
| `seal_entry_never_overrides_a_seal_field` | **real** `proofs::{seal_common, seal_entry_vote}`, which `votes_of_seal` is made of | a seal and an entry over 10 keys (the 5 common, `witness`, `time`, `sig`, 2 others), each present or not, any `u8` value; the shipped `Map` replaced by an array object | **SUCCESSFUL**: the common fields are the seal's five or nothing; an entry gives a vote iff its keys are exactly `{witness, time, sig}`, and the vote is the seal's five fields and the entry's three, so no entry overrides a seal field. **Not** covered here: `Map` itself and the `as_obj`/`as_arr` checks (`votes_of_seal_exhaustive`); the loop over the entries is `collect_votes_is_every_step_in_order` (§2.1) | 456 s, 6.8 GB |
| `verify_seal_counts_exactly_the_validly_signed` | **real** `proofs::valid_signers`, the tally of `counted_witnesses`, so of `verify_seal` and of votes-kind death proofs | 3 signers with 1 to 3 votes each (0, 1 and 2 signers: `valid_signers_counts_exactly_for_fewer_signers`, §2.1). **Signature model:** each vote is free to be complete or not and to verify or not; a batch answers for each signature as a single check would | **SUCCESSFUL**: a signer is counted exactly once if some vote of it is complete and verifies, and not otherwise. **Not** covered: Ed25519 (including that a passing batch agrees with single checks). The grouping by signer, the membership, conviction and same-`(constellation, version)` tests, the threshold and the composition are in §2.1 | 64 s, 1.8 GB |
| `lock_eval_monotone_induction_step` | **real** `locks::eval_node`, which `eval_tree` is made of | every node kind, up to 8 children with any verdicts satisfying the induction hypothesis, `i128` times and clock | **SUCCESSFUL**: if every child that holds at the clock holds with it ignored, so does the node; `all`/`any` equal the conjunction or disjunction. Induction over the finite lock (the usual meta-argument) then gives monotonicity at any depth for this width | 9 s, 0.3 GB |
| `classify_entry_needs_every_check` | **real** `witness::classify_entry`, the first pass of `classify_evidence` | every entry kind, every outcome of every check free | **SUCCESSFUL**: an entry is evidence only of its own kind and only if every check of that kind passed, carries what was checked, and is otherwise junk; an unverifiable release is recorded only by STANDBY. **Not** covered: how `CheckedEntry` reads the JSON and verifies signatures for each check | 3 s, 0.3 GB |
| `status_reported_{votes_2, binding_vote_1, candidate_1_votes_2, candidate_1_binding_vote_1, candidates_2_vote_1, candidates_2_binding}` | **real** `witness::status_reported` | exactly these shapes: (candidates, binding, votes) = (0,no,2), (0,yes,1), (1,no,2), (1,yes,1), (2,no,1), (2,yes,0); any generations, 3 tids, each vote's fields readable or not | **SUCCESSFUL**: the result is the candidates, the binding if at `gen`, then the readable votes at `gen`, in that order, each once. **Larger shapes are not proved** (CBMC runs out of memory at 9.5 GB on (2,no,2), (1,no,3), (0,no,3), (0,yes,2), (2,yes,1), (1,yes,2)); `status_reported_exhaustive` checks ≤ 2 candidates with ≤ 3 votes over 3 generations and tids | 69, 69, 14, 12, 12, 11 s; up to 6.5 GB |
| `hex_quad_is_four_hex_digits` | **real** `json::hex_quad` (the `\uXXXX` digits, where bug 1 was) | any 4 bytes | **SUCCESSFUL**: no panic; `Some(value)` exactly for four ASCII hex digits | 2 s |
| `surrogate_pair_is_utf16` | **real** `json::surrogate_pair` | every high surrogate, every 16-bit second unit | **SUCCESSFUL**: no overflow; `Some` only for a low surrogate, and UTF-16 encodes the result back to the pair | 3 s |
| `plain_run_end_stops_at_an_ascii_byte` | **real** `json::plain_run_end` (the unescaped run of a string) | every byte string of ≤ 8 bytes, every start | **SUCCESSFUL**: ends at the first `"`, `\` or control byte or at the end, so a `str` may be sliced there | 3 s |

### 2.1 `verify_seal`, by composition

`verify_seal` is `seal_verdict(votes_of_seal(seal), counted_witnesses)`. `votes_of_seal` is
`seal_common` and then `collect_votes` of `seal_entry_vote` over the entries. `counted_witnesses`
picks the charter the first vote names and runs `tally`, which is `group_votes` over `ballot_of`
followed by `valid_signers`. Each named function is shipped code. They are generic in what CBMC
cannot handle (`Json`, `Map`, `String`, `HashMap`, signatures), so a harness that instantiates one
with small values speaks about the shipped instance too: the generic code cannot look into them.

| Harness | Code | Bounds / assumptions | Result | Time |
|---|---|---|---|---|
| `seal_entry_never_overrides_a_seal_field` (above) | `seal_common`, `seal_entry_vote` | every key set over 10 names | the field rule | above |
| `collect_votes_is_every_step_in_order` | **real** `proofs::collect_votes` | up to 4 entries, each a vote or a refusal | **SUCCESSFUL**: `Some` iff no entry is refused, and then every entry's vote, once, in order | 6 s, 0.5 GB |
| `ballot_needs_membership_and_no_conviction` | **real** `proofs::ballot_of` | each field present or not, one-letter strings, any versions, membership and conviction free | **SUCCESSFUL**: inconsistent unless all three fields are there and constellation and version are the set's; counted only for a member who is not convicted | 2 s, 0.3 GB |
| `group_votes_groups_eligible_votes_by_signer` | **real** `proofs::group_votes` | up to 3 votes, 3 signers, every ballot; `Groups` over arrays | **SUCCESSFUL**: refuses iff a vote is inconsistent; else one group per eligible signer with all its votes, in order | 70 s, 2.5 GB |
| `verify_seal_counts_exactly_the_validly_signed` (above), `valid_signers_counts_exactly_for_fewer_signers` | **real** `proofs::valid_signers` | 0 to 3 signers of 1 to 3 votes | **SUCCESSFUL**: exactly the signers with a complete, verifying vote, each once | above, 113 s, 2.6 GB |
| `seal_verdict_needs_a_quorum` | **real** `proofs::seal_verdict` (and `quorum`) | every count and member number | **SUCCESSFUL**: true iff the seal gave votes, the tally succeeded and the signers are a quorum | 7 s, 0.3 GB |
| `verify_seal_composition_{1..8}` | **real** `collect_votes`, `tally`, `group_votes`, `valid_signers`, `seal_verdict`, run together as `verify_seal` runs them | 3 entries: each of the 15 ways to give them to signers (ineligible, or up to 3 members named in order of first appearance, since the tally only compares signers), and one with a refused entry; all signature outcomes; any member number | **SUCCESSFUL**: accepted iff no entry is refused and the eligible members with a valid vote are a quorum | 21 to 46 s each, ≤ 1.4 GB |

`votes_of_seal` is also checked as one function. It is now `votes_of_seal_in::<Json>`, generic over
`SealValue` (what it needs of a JSON value: is it an object, the list under a key, the object as a
value), and the harnesses run that code over a model value:

| Harness | Code | Bounds / assumptions | Result | Time |
|---|---|---|---|---|
| `votes_of_seal_whole_entries_0` | **real** `proofs::votes_of_seal_in` | a seal that is no object, lacks a common field or lacks the list, and a seal of no entry | **SUCCESSFUL**: votes iff the seal is an object with the five fields and a list and every entry is exactly `{witness, time, sig}`; then one vote per entry, in order, of the seal's five fields and the entry's three | 51 s, 1.3 GB |
| `votes_of_seal_whole_entries_1` | same | 1 entry: not an object, exact, without `sig`, with an extra `tid` | **SUCCESSFUL**: same | 101 s, 1.6 GB |
| `votes_of_seal_whole_entries_2` | same | 2 entries: each of the four shapes beside an exact one, on either side | **SUCCESSFUL**: same | 342 s, 3.4 GB |

Which keys each object has is concrete in these (every key set is the field rule's harness); the values
are symbolic.

**The shipped `Json` and `Map`.** The harnesses above use a model value and array objects. That the
shipped ones answer alike is checked separately, within these bounds:

| Harness | Code | Bounds / assumptions | Result | Time |
|---|---|---|---|---|
| `seal_value_of_json_is_the_model_s` | **real** `impl SealValue for Json` | each variant as the value and as the member `votes` (scalars, an empty list; no nested object) | **SUCCESSFUL**: an object exactly for `Json::Obj`, the list exactly when the member is a list (the same slice), `of` is `Json::Obj` | 8 s |
| `fields_of_map_reads_{a_seal,a_short_seal,an_entry,a_short_entry,an_override}` | **real** `Fields for Map`: `field`, `count`, `each` (`Map::get`, `len`, `iter`) | the key sets of the shapes of `votes_of_seal_whole_*`, any integers as values, every key of the models asked for | **SUCCESSFUL**: the answers of the array object | 39 to 260 s, ≤ 3.8 GB |
| `map_set_is_a_sorted_insert_{0,1,2}` | **real** `Fields::set` for `Map` (`Map::insert`) | 0, 1 or 2 members, keys of one letter, every place the key can take (new before, between, after; or replacing), any integers | **SUCCESSFUL**: the old members and the new one, in key order | 6, 62, 498 s, ≤ 4.3 GB |

The harnesses build a `Map` from members already in key order (`Map::of_sorted`, Kani only): after
the sort of `collect` CBMC no longer knows the keys.

**Larger objects.** `Map::get` is `json::lookup` and `Map::insert` is `find` and then `json::place`;
`find` and `lookup` go through `json::position` (std's binary search). The three are generic, so they
are checked over pairs of bytes with a symbolic number of members, the comparison answering by where
the key is (`Less` before a symbolic place, `Equal` there if present, `Greater` after). Those are all
the answers `x.cmp(k)` can give over members sorted by unique keys, `String`'s order being total
(assumed of std).

| Harness | Code | Bounds | Result | Time |
|---|---|---|---|---|
| `map_lookup_of_up_to_1024_members` | **real** `json::position`, `json::lookup` | any number of members ≤ 1,024, any place, present or not | **SUCCESSFUL**: `Ok` of the place if present, `Err` of it if not; the value of that member | 181 s, 0.4 GB |
| `map_insert_of_up_to_32_members` | **real** `json::place` | any number of members ≤ 32, any place, present or not | **SUCCESSFUL**: any member of the old list is where it should be, the new one at its place, a replaced value returned | 55 s, 2.1 GB |

So `set` into a vote (up to 8 members) is covered, which `map_set_*` (real `String` keys, 0 to 2
members) is not by itself. **These are bounds, not "any size":** with a larger one the lookup runs
for many minutes and the insert (a `memmove` of symbolic length) over 8 GB at 64. Making the list's
memory of symbolic size, as the harnesses over `str` do, did not finish at 16 members. No loop
contract applies: the loop of the search is std's.

**`Clone` is not proved.** `Map` and `Json` derive it. A Kani contract cannot be put on a derived
impl, and a harness that only clones an object of four scalar members (null, bool, integer, string)
did not finish in 400 s (CBMC unrolls the recursion of `Json::clone` although no member recurses).
`tests/map_exhaustive.rs` checks it instead: 64,583 values of depth ≤ 3 (§3.2).

**How the pieces join (parametricity, not a harness).** `votes_of_seal` is
`votes_of_seal_in::<Json>`, and `votes_of_seal_whole_*` check `votes_of_seal_in` over a model value.
Generic Rust code with no specialisation and no `'static` bound can use a `V` only through
`SealValue`, and its objects only through `Fields`. So what holds over the model holds over `Json`
wherever the shipped trait methods answer as the model's do: `seal_value_of_json_is_the_model_s`,
`fields_of_map_*`, `map_set_*` and the two harnesses above. That step is a property of the language
and is not machine-checked; neither is the run of the real function over `Json` in one piece (the
stretch harnesses of §2.3). What the trait harnesses leave out: keys other than those of the shapes,
`Map::get` on real `String` keys in objects of more than 4 members, and `Clone`.

**Outside any proof** (this is the glue left):

* reading the `Json` in the functions below (`get`, `as_str`, `as_int`);
* in `counted_witnesses`, taking `(constellation, version)` from the first vote, the `Registry`
  lookup, the closures that hand a vote's fields, `Charter::is_member` and the convicted set to
  `ballot_of`, and the set whose size is the count (group keys are distinct, so it is the number of
  calls);
* `HashGroups`, the shipped `Vec` with a `HashMap` index, being a `Groups` as the array one is;
* `vote_check` (the signed payload, decoding key and signature) and `verify_many` (Ed25519, batch);
* sets of signers and seals larger than the bounds above. Each loop treats every element alike, but that is an argument,
  not a proof. `tests/votes_of_seal_exhaustive.rs`, the golden vectors and the fuzz target
  `proofs_verify` run the real `verify_seal` end to end.

`proofs::quorum_signed` (the pre-check that rations stampless repairs, SPEC §5.1 step 4b) reads a
seal through the same `votes_of_seal` but is not part of `verify_seal` and has no harness.

### 2.2 `json::parse`, step by step

The parser no longer recurses. `parse` checks UTF-8 and then runs `drive`, the loop of `step`, into
`Tree`, the sink that builds the `Json`. `step` consumes the whitespace and one token (a whole
string at once), is given what it expects next, and reads back from the sink only the number of open
containers and whether the innermost is an object. It builds nothing itself. The lexing steps
(`ws_end`, `number_end`, `string_body`, `escape`, `hex_quad`, `surrogate_pair`, `plain_run_end`) are
pure or write only to the sink. Accepted inputs, values and error messages are those of the recursive
parser it replaced, and that is **guarded by tests**, since the harnesses below are about panics and
positions, not about what is accepted:

* `tests/json_reference/mod.rs` is that parser, copied unchanged from commit `05e9c60`; it is in no
  build of the witness.
* `tests/json_differential.rs` compares the two, value and error message, on every `cargo test`
  (the `rust` job; about 30 s in a release build): every valid UTF-8 input of ≤ 3 bytes, all strings
  of ≤ 4 JSON fragments, all structures of ≤ 5 tokens at depth limits 0 to 3, 200,000 random
  nestings, nestings at and around the request limit (256) and the store's (272), and the golden
  vectors, the other JSON files of the tests and the fuzz regression inputs, with every value inside
  them and their prefixes and one-byte changes.
* `cargo test --release --test json_differential -- --ignored --nocapture` is the full corpus, as run
  when the parser was replaced (about 90 s on 4 cores): every valid UTF-8 input of ≤ 4 bytes
  (385,939,457), 199,411,801 strings of ≤ 6 fragments, all structures of ≤ 7 tokens at depth limits
  0 to 3 and 5,000,000 random nestings. It is not part of CI.
* The fuzz target `json_roundtrip` compares the two on every input (§4.1).
* Against the Python reference, `tests/integration/test_wire_compat.py`
  (`test_json_parsers_agree_on_malformed_and_edge_texts`, the `e2e` job) sends a corpus of edge and
  malformed texts to a Rust and a Python witness over HTTP and requires the same status and error
  kind. `tests/integration/test_wire_strict.py` does the same for every other spelling a value could
  take (docs/WIRE.md "Canonical forms").

| Harness | Code | Bounds / assumptions | Result | Time |
|---|---|---|---|---|
| `json_step_advances_and_keeps_the_invariant` | **real** `json::step` | inputs of ≤ 6 bytes, **any** state satisfying the invariant, any position, any depth limit and any number of open containers; an abstract sink | **SUCCESSFUL**: no panic; fails at a position inside the input, or completes at the top level, or ends strictly further on, on a character boundary, with the invariant kept | 388 s, 6.4 GB |
| `json_string_body_ends_after_a_quote` | **real** `json::string_body` | inputs of ≤ 8 bytes | **SUCCESSFUL**: no panic; ends just after a `"`, further on, on a character boundary, or fails inside the input | 230 s, 3.7 GB |
| `json_escape_never_panics_or_splits_a_character` | **real** `json::escape` (with `hex4`, where bug 1 was) | inputs of ≤ 11 bytes, so a full surrogate pair | **SUCCESSFUL**: no panic; a character and a later character boundary, or a failure inside the input. With bug 1 put back it FAILS (`mutants.py bug1-str-slice-in-hex4`) | 14 s, 0.4 GB |
| `json_number_end_stays_in_bounds` | **real** `json::number_end` | byte strings of ≤ 7 bytes | **SUCCESSFUL**: ends further on, inside the input, having consumed only number bytes, or fails inside it | 7 s, 0.4 GB |

"Input" here is any bytes in which each UTF-8 continuation byte follows a non-ASCII byte, a superset
of valid UTF-8.

**Input of any length, and the loop.** The harnesses above stop at a few bytes. These take any bytes of
any length up to 2^40, with Kani's loop contracts: each loop in `json.rs` (`ws_end`, `digits_end`,
`plain_run_end`, `string_body`, `drive`) carries an invariant that CBMC checks on entry and from an
arbitrary turn, instead of unrolling it. Each function is checked with those it calls replaced by a
model that asserts what the callee's harness assumes and assumes what it asserts (the links are listed
below).

| Harness | Code | Bounds / assumptions | Result | Time |
|---|---|---|---|---|
| `json_number_end_of_any_length` | **real** `json::number_end`, `digits_end` | any start | **SUCCESSFUL**: ends further on, inside the input, just after a digit, or fails inside it | 21 s, 0.3 GB |
| `json_escape_of_any_length` | **real** `json::escape`, `hex4` | any start | **SUCCESSFUL**: no panic; ends further on, just after an ASCII byte, or fails inside the input | 25 s, 0.4 GB |
| `json_string_body_of_any_length` | **real** `json::string_body`, `plain_run_end` | from just after any ASCII byte; `escape` is its contract | **SUCCESSFUL**: no panic (every slice of the `str` is on boundaries); ends just past a `"` or fails inside; opens and closes nothing | 55 s, 1.1 GB |
| `json_step_of_any_length` | **real** `json::step`, `ws_end` | any state satisfying the invariant, any position, depth limit and number of open containers; `number_end` is its contract, `string_body` its model | **SUCCESSFUL**: no panic; fails inside the input, completes at the top level, or ends further on just after an ASCII byte with the invariant kept; at most one container opened or closed | 45 s, 0.4 GB |
| `json_drive_of_any_length` | **real** `json::drive` | any input and depth limit; `step` is its model | **SUCCESSFUL**: the loop invariant (`i <= len`, and the state invariant `json::state_ok`) holds at every turn, so `step` is only called from states it accepts; every turn that goes on moves forward (`debug_assert!` in the loop); `Ok` only with no container open | 17 s, 0.3 GB |
| `parse_of_any_length` | **real** `json::parse_with_depth` (`parse` is it at `MAX_DEPTH`) | any bytes of any length, any depth limit; `drive` is its model, `from_utf8` a model (assumed) | **SUCCESSFUL**: no panic: UTF-8 check, `drive`, the error and the result | 11 s, 0.5 GB |

**The links between a function's harness and its caller's.**

| Callee → caller | Kind of link | What checks it |
|---|---|---|
| `number_end` → `step` | **Kani function contract** (`json.rs`) | `proof_for_contract` (`json_number_end_of_any_length`), `stub_verified` (`json_step_of_any_length`) |
| `escape` → `string_body` | **Kani function contract** | `proof_for_contract` (`json_escape_of_any_length`), `stub_verified` (`json_string_body_of_any_length`) |
| `string_body` → `step` | **model with shared predicates** | the model asserts `string_pre`, havocs the **whole** sink, assumes of it only that the nesting is as before, and assumes `string_post` of an arbitrary result; the harness assumes `string_pre`, asserts the sink unchanged and `string_post` |
| `step` → `drive` | **model with shared predicates** | the same with `step_pre` and `step_post` (which bounds how the depth may change) |
| `drive` → `parse` | **model with shared predicates** | the same with "no container open" and `drive_post` |
| `plain_run_end`, `digits_end`, `ws_end` | none needed | run inline, with their loop contracts |

A model does what the replacement of a contract does (assert the precondition, havoc everything
written, assume the postcondition), so it covers every change the real function can make to the sink
(it takes the sink by `&mut` and touches nothing else: safe Rust, no globals). The havoc needs a sink
that can be made up, hence the `Sink: SinkBound` supertrait (`kani::Arbitrary` under Kani, nothing in
the witness build). Until now `step_model` changed the sink by one `open` or `close`, and that it
covered the real function was by reading. That `*_post` is the predicate asserted and assumed is by
the shared function, which is what a contract would give.

**Why not Kani contracts on the last three** (Kani 0.68.0, tried on this code):

* `string_body`: `modifies(out)` on a function whose loop has a loop contract fails the
  instrumentation's own checks ("Check assigns clause inclusion for loop", or, with an explicit
  `loop_modifies`, "Check that var_40 is assignable" on a temporary of the loop body).
* `step`: its `proof_for_contract` passes only with `s[i..].starts_with(word)` rewritten (`memcmp`
  fails the write-set check: "Check that sc1 is assignable") and takes 400 s; with
  `stub_verified(step)` inside `drive`'s loop contract, `goto-instrument` runs out of memory at 9.5 GB.
* `drive`: with a contract on it (and `stub_verified(step)` in its harness), `goto-instrument` runs out
  of memory at 9.5 GB; a contract on `drive` with `step` as a model was not tried.

These are observations on this code, not reduced to standalone examples.

So the induction that used to be argued is machine-checked: `parse` over any input up to 2^40 bytes
(the server reads at most 1 MiB) does not panic. **What it still rests on:** (a) the three models
being what is said above (shared predicates in place of Kani's contract machinery), and the sink
`step` was proved over (`Depth`) standing for `Tree` (below); (b) termination: each turn moves forward
(checked) and `i <= len` (checked), hence at most len + 1 turns (arithmetic; Kani's `loop_decreases`
is not applied to `drive`, and CBMC failed it on `digits_end` and nested scans); (c) `step` is never
entered with `usize::MAX` containers open (no `Vec` of frames can hold that many); (d) a failure's
message is not modelled (no control flow reads it); (e) UTF-8, below; (f) `core::str::from_utf8`
does not panic and an `Ok` is its input; (g) `Vec`, `String`, `str::parse` and the sort of
`Map::from_iter`.

**The UTF-8 fact.** The harnesses over any bytes assume, where `json.rs` slices a `str`, that the byte
after an ASCII byte does not continue a character (`json::utf8_fact`, a no-op in the witness, stubbed
to the assumption `utf8_fact_holds`). It is now checked of `str`s:

| Harness | Bounds | Result | Time |
|---|---|---|---|
| `utf8_fact_holds_across_any_two_chars` | the encodings of any two `char`s, one after the other, at every position | **SUCCESSFUL** | 4 s |
| `utf8_fact_holds_for_every_str_of_up_to_6_bytes` | every byte string of ≤ 6 bytes that `core::str::from_utf8` accepts | **SUCCESSFUL** | 28 s |

Two bytes in a row lie in one character or two adjacent ones, so the first covers a `str` of any
length. That step (a `str` is its characters' encodings in a row) is the definition of UTF-8 and is
not machine-checked, and stays a named assumption: proving it of `core::str::from_utf8` for any
length needs an invariant on std's validation loop, which Kani cannot attach to std's code, and a
proof about a validator of our own would not be about the one that runs.

**`Tree`, the sink `parse` uses.** `drive`, `step` and `string_body` are generic over the sink and are
proved over `Depth`, which keeps only the number of open containers and whether the innermost is an
object. `tree_is_a_sink_with_{0,1,2,3}_open` (**SUCCESSFUL**, 21 to 85 s, ≤ 1.6 GB) run every method
of the real `Tree` from 0 to 3 open containers of any kinds: no panic, and `depth`/`in_object` change
as `Depth`'s do. `Map::of_members` (the sort) is a model returning an empty object and no destructor
runs. Two more groups go further:

| Harness | Bounds | Result | Time |
|---|---|---|---|
| `tree_any_depth_{reads,opens,closes,takes_a_scalar,takes_a_string}` | any number of containers open from 2 to 16, of which only the innermost two are initialised; the memory below holds anything | **SUCCESSFUL**: as `Depth`, so no method goes further down than the second | 26, 50, 147, 88, 126 s, ≤ 4.4 GB |
| `tree_number_takes_a_text_of_any_length` | a number text of any length, integer or float, at the top level or in a container; `str::parse` for `i128` and `f64` any answer | **SUCCESSFUL**: no panic, nesting unchanged | 28 s, 0.7 GB |

**Not covered:** more than 16 open containers (the parser allows 257, the store 273): with 300 CBMC
ran out of memory. That no method depends on the depth beyond its two top elements is what the
harnesses show up to 16, and an argument above it (Kani has no induction over the length of a `Vec`
of heap values). Nor is what is built.

**`json::parse` in one run**, without the models, still does not finish (the stretch harnesses; also
tried with `number_end` and `string_body` replaced by their contract and model: 4 bytes ran out of
memory at 9.5 GB, 2 bytes gave no verdict in 550 s). The differential tests above,
`parser_exhaustive` and the fuzz targets run the real `parse`.

### 2.3 Stretch harnesses: the ones that do not complete

These 10 are not counted as gaps: what each states is covered by composition (§2.1, §2.2), except as
the table says. They are kept, listed as `stretch` in `kani.sh`, and run by the nightly job
`kani-stretch`, so that a newer Kani that gets through one is noticed.

| Not completing | Compositional replacement | What the replacement does **not** claim that the harness stated |
|---|---|---|
| `votes_of_seal_shapes_own_*` (8) | `votes_of_seal_whole_*`, `seal_entry_never_overrides_a_seal_field`, `collect_votes_is_every_step_in_order`, and the `Map`/`SealValue` harnesses of §2.1 | the same through the shipped `Map` and `Json` in one run (tested: `votes_of_seal_exhaustive`) |
| `parse_no_panic_4` | `parse_of_any_length`, the `_of_any_length` and `tree_*` harnesses of §2.2 | the whole function in one run, without models; `from_utf8` |
| `parse_unicode_escape_finds_bug_1` | `json_escape_of_any_length`, `json_drive_of_any_length`, `parse_of_any_length`, `tree_*` | reaching the escape through `parse` in one run |

`parse_no_panic_4` (570 s) and
`parse_unicode_escape_finds_bug_1` (600 s) were re-tried on the state-machine parser and still did not
finish. Measured again when the `_of_any_length` harnesses were added, without their flags, 570 to 600 s
each, no verdict: in `parse_no_panic_4` and `votes_of_seal_shapes_own_none` symbolic execution itself
does not end (the first unrolls the key comparisons of `Map`'s sort and lookup over heap strings, the
second the recursive drop glue of `Json`; `parse_unicode_escape_finds_bug_1` behaves as `parse_no_panic_4`); with `drop_in_place` and `Json::clone` stubbed, one exact
entry through `votes_of_seal` still unrolls `memcmp` in `Map::find` past 580 s. **Measured again, all 10, with the 77-harness tree** (`kani.sh -t 600`, each under an 8 GB
address-space limit, on the shared machine): none completes, and in none does symbolic execution end.
Out of memory: `votes_of_seal_shapes_own_{none,t,wt,s,ws,ts,wts}` after 357 to 567 s (about 7 to
7.6 GB resident). No verdict at 600 s: `votes_of_seal_shapes_own_w`, `parse_no_panic_4` and
`parse_unicode_escape_finds_bug_1`. The log of `own_w` is mostly the recursive drop glue of `Json` and
`Map`, those of the two parser ones `memcmp`. Also tried, without success, for the shipped `Map`
inside `seal_common` and `seal_entry_vote` on one concrete key shape: members in key order without the
sort, a shallow `Json` clone and no destructors still ran CBMC out of memory (the inserts move the
members, after which it no longer knows the keys), also with `Map::insert` rewritten as push and
swaps. Not tried here: a run with more memory or a longer limit than stated.

**Not completing** (10), none of them proved by Kani; each is stood in for by an exhaustive test,
and for some by the harnesses above on their pure parts:

| Harness | What was tried | Covered instead by |
|---|---|---|
| `votes_of_seal_shapes_own_{none,w,t,wt,s,ws,ts,wts}` | 600 to 1,200 s, including drop, clone and copy stubs and the field-sensitivity flag; earlier runs ran out of memory at 9 GB. Re-tried after the field rule was extracted (`own_none`, `own_wts`): no verdict in 600 s. With the drop and `Json` clone stubs, one shape still did not finish in 420 s: the `Map` lookups over heap strings are not constant-folded | `tests/votes_of_seal_exhaustive.rs`: all 48 key shapes, values of every JSON type, alone and in every ordered pair (14,112 seals); the `proofs_verify` fuzz target asserts it on every input. The field rule on every key set: `seal_entry_never_overrides_a_seal_field` |
| `parse_no_panic_4` | 600 s (re-tried on this code), earlier 400 to 600 s with the drop stub and the flag. Even a string literal with two symbolic ASCII bytes does not finish in 180 s, so a smaller bound would not help | `parse_never_panics_on_any_utf8_of_4_bytes`: **every** valid UTF-8 input of ≤ 4 bytes (385,939,457), which is a superset of what the harness states |
| `parse_unicode_escape_finds_bug_1` | 600 s and more (re-tried on this code); `"\u` with 6 of 8 bytes fixed did not finish in 250 s | `parse_never_panics_after_unicode_escape` (`"\u` + ≤ 5 alphabet bytes) and `..._any_width` (279,802 inputs, characters of every width and class). Both use representative characters, so this one is **not** exhaustive over all characters. The site of bug 1 for any four bytes: `hex_quad_is_four_hex_digits` |

### 2.4 Mutants, the record invariant and limits

**The new harnesses can fail.** Two mutants of the shipped functions were tried by hand and each is
reported FAILED by the matching harness: `after_kills` without the `+ 1` (`after_kills_composes_release_cand`,
15 s) and `lone_top` accepting every bind at or below `g` whether sealed or not (`lone_top_is_lone_local`, 5 s).
The source was restored afterwards. The harness groups of §2.1 and §2.2 each have a `kani:` mutant in
`mutants.py`, all killed: `collect-skips-refused-entry`, `convicted-signer-eligible`,
`inconsistent-vote-passed-over`, `quorum-one-short`, `tally-counts-unverified`,
`number-skips-past-the-point`, `bug1-str-slice-in-hex4`, `string-ends-past-the-quote` and
`one-level-too-deep`. Each of the 8 harnesses of the any-length and whole-`votes_of_seal` groups has one
too, all killed: `exponent-without-digits`, `hex4-length-check-short`, `byte-skipped-after-an-escape`,
`literal-takes-one-more`, `loop-overshoots`, `seal-without-a-list-is-empty`,
`seal-vote-ignores-the-entry` and `seal-reads-one-entry`. The 15 newest each have one too: `utf8-fact-too-strong-{chars,str}`
(on the assumption itself, in `kani_proofs.rs`), `seal-value-of-drops-the-object`,
`map-count-capped-{seal,short-seal,entry,short-entry,override}`, `map-insert-drops-the-member-{0,1,2}`
and `tree-array-opens-as-object-{0,1,2,3}`. The 10 newest harnesses and the sink model of
`string_body` each have one: `map-lookup-reads-the-member-before`, `map-new-member-goes-last`,
`tree-kind-read-from-too-low` (wrong only past four open containers), `tree-open-stops-at-eight`,
`tree-close-drops-to-four`, `tree-deep-scalar-closes`, `tree-deep-key-closes`,
`integer-out-of-range-panics`, `error-position-underflows` and `string-opens-a-container`.
`map-insert-drops-the-member-*` now patch `json::place`, where that code moved. `lone_survivor_binding_never_equivocates` has four `cover!`
statements, all satisfied, so its assumptions are not contradictory. Eight further mutants in
`mutants.py` (`kani:` entries: `python3 mutants.py --kani`, or by name) are each killed by the
matching harness among the 13 newest: a seal entry with extra keys accepted, a signer counted
without a valid vote, a `before` lock that fails with the clock ignored, a vote for another sigil
kept, a STATUS transition listed twice, hex digits read in base ten, a wrong surrogate shift and an
unescaped control byte accepted.
Six more hand mutants, one per new group, are each reported FAILED in a scratch copy: a seal candidate
ignored while candidates remain (`release_outcome_chooses`), every release kept
(`select_evidence_is_retention_rule_2`), `seal_names` without the tid comparison, evidence matched on the
tid alone (`status_evidence_is_of_what_it_names_1`), `all` evaluated as `any`
(`lock_eval_monotone_in_time_all`), and a lone survivor chosen although a second binding is alive
(`lone_choice_is_lone_local`).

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
(4) In the harnesses over the shipped pure functions, the step that produces their inputs is not
proved: the checks of each log entry (`CheckedEntry`: reading the `Json`, signatures,
`proves_dead`, `verify_seal`), the reading of a lock node in `evaluate`, the grouping of votes by
signer in `HashGroups`, the shipped `Map` and the `HashSet` implementation of
`EvidenceIndex`. These are covered by tests and the TLA+ models. `verify_seal` is proved by
composition with the glue listed in §2.1 outside, and `json::parse` by composition (with `Tree`
checked against the abstract sink up to 16 open containers), with `from_utf8` and the other items of
§2.2 outside; neither is proved in one run without models.

**Panic freedom (audit).** On attacker-controlled paths, `witness.rs`, `proofs.rs`,
`locks.rs`, `charter.rs` and `model.rs` use `expect` only where the value was established
just before (`authorises` returns `Some` only for a string sigil and an integer `expires`;
`vote_payload` of a vote it just built; `verify_many(&[c])[0]`). Arithmetic on generations
is bounded by `authorises` (`g < 2^62`), so `rec.gen += 1` cannot overflow (proved above).
`json.rs` slices `str`s only at ASCII positions, and reads the `\u` digits as bytes (bug 1; the
positions are checked by the harnesses of §2.2). The parser does not recurse; what it builds nests at
most 257 levels, which is what the recursion of encoding and dropping a `Json` is bounded by.
Recursion is bounded: `well_formed` at depth 8, and `evaluate` runs only on
well-formed locks. The state mutex is poisoned only by a panic under the lock, and no code
under the lock can panic. Deliberately out of scope: `std::process::abort` in `store.rs`,
which is fail-closed by design.

### 2.5 What the first full run with the 15 newest harnesses found

Two of the 77 failed in a first full run. `json_number_end_stays_in_bounds` failed a real check: the
contract on `number_end` spoke of its `mut` argument; the body now copies it (`let mut i = start`, no
behaviour change). `json_step_advances_and_keeps_the_invariant` ran out of memory: it needs about
6.3 GB, and other processes on the machine held the rest (the kernel log shows the kill). The second
run, on the corrected code, is the one quoted in §2. That harness took 587 s in it (388 s before the
contracts, which Kani also checks where an ordinary harness calls the function, on a machine loaded
differently): half the 1200 s limit of a harness.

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
| **Nightly job: reduced, with the later SPEND and the late bind (192 ops), current tree** | 6,067 | 1,164,864 | 11 | 3,641 s on a 4-core machine with load average 8–12 |

`tests/refinement_bfs.rs` had stopped compiling when the record type gained `settled` and the
store's `Loaded` gained eight fields; it builds again (`..Default::default()`, `settled: 0`), and
nothing it checks was weakened. The late bind adds `Op::Spend { sealed }` (SPEC §5.1 step 4a: `model_rust::spend_core` takes `sealed`, `World::add_seal` builds a valid seal of the request's own `(sigil, gen, tid)` by members 1 to q of the home) and the search found no divergence. The 192-op run, which is the `bfs` job of
`.github/workflows/nightly-verify.yml`, was run on the current tree with that job's exact command: the
same 6,067 states as before the late bind, no divergence. The job has not yet run on GitHub. The `rust` job of `test.yml` runs the 150-op variant on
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

Kani does not complete whole locks through `evaluate`, the parser or `votes_of_seal` over `Json`,
so these are also checked by enumeration, on the real code.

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

* `cargo test --release --test parser_exhaustive` also runs
  `parse_never_panics_on_any_utf8_of_4_bytes` (every valid UTF-8 input of ≤ 4 bytes,
  385,939,457 of them; the file takes about 45 s) and
  `parse_never_panics_after_unicode_escape_any_width` (279,802 inputs after `"\u`, representative
  characters of every width and class).
* `--test map_exhaustive`: `Map` against `BTreeMap` for every sequence of ≤ 5 inserts of 9 keys
  (66,430 objects, with every removal) and every order of inserting all 9 (362,880); every value of
  depth ≤ 3 over a small alphabet (64,583) clones to an equal one.
* `--test votes_of_seal_exhaustive` (14,112 seals of ≤ 2 entries, and seals of up to 12 entries with any one bad), `--test status_reported_exhaustive`
  (3,975,790 inputs) and `--test late_bind_guard` (the whole guard of SPEC §5.1 step 4a on the real
  witness, signatures and size limit included: every seal that differs from a valid one in one
  respect is refused and leaves no record) stand next to the harnesses of §2.

The `rust` job of `test.yml` runs these, `wallet_assumptions` (§3.5) and clippy on the proofs crate.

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

`late-bind-no-evidence` and `late-bind-seal-ignored` (binding on an expired authorisation without
a seal, or never) are killed by the transcription check, and `late-bind-any-tid` (a seal of
another transition is accepted) by `late_bind_guard`. The five wallet-proof mutants are in §3.5.

All non-equivalent mutants are killed. Of the first 10, all 8 that are safety bugs are caught by the safety
and refinement checks alone. The two that only change replies are caught by the transcription
check.

### 3.5 The wallet proof's assumptions about honest members

`formal/SigilWalletProofs.tla` proves the wallet's guard under `Faithful`: assumptions about what
an honest member's STATUS answers. `cargo test --release --test wallet_assumptions` checks them on
the **real** witness. From an empty witness it searches breadth-first to a fixpoint over SPEND (with
a live authorisation, and with an expired one and a seal) and RELEASE (517 states, 22,748
transitions, 1,670 reports, about 40 s), keeping the history of what the member ever held; in each
state it reads STATUS for every sigil and generation as `Wallet._bound_elsewhere` does.

| Assumption | Checked | Also | Mutant (`mutants.py`) it kills |
|---|---|---|---|
| F1: an answering honest member reports every transition it holds | every `(sigil, gen, tid)` ever bound or voted is in the report | `status_reported_exhaustive` (§3.2) | `f1-report-omits-votes` |
| F2: its evidence is never invalid | every entry of `auths` passes `authorises` for exactly the `(gen, tid)` it names | `status_evidence_is_of_what_it_names_{1,2}` (§2) | `f2-evidence-of-another` |
| F3: it lacks evidence only for a sealed, checkpointed transition | every reported transition has an entry (nothing is checkpointed in this world) | the same harnesses | `f3-evidence-missing` |
| F4: at most f members are silent | the witness's share only: an active member answers. The bound on silent members is an assumption about the deployment | | `f4-silent-when-released` |
| a member that holds no binding reports none; a report never names a transition it did not bind | the report is a subset of the history | `status_reported_exhaustive` | `unbound-report` |

Limits: the world's records are never contested and never checkpointed, so F3's exception is not
exercised; STATUS reads at most `MAX_STATUS_SCAN` = 64 distinct transitions of a record's log and returns at
most `MAX_STATUS_AUTHS` = 4 (the Python witness has the same caps), so beyond them F3 does not hold
of the code and evidence can be missing; a record restored from a compacted store has no log and so
no evidence (§3).

## 4. Fuzzing (cargo-fuzz 0.13.2, libFuzzer, nightly)

`rust/sigil-witness/fuzz/run.sh SECONDS [targets]` (exit status 1 if any target crashed, timed out or ran out of memory). Seeds come from
`cargo run --release --manifest-path proofs/Cargo.toml --bin gen_seeds -- fuzz/corpus`.
`fuzz/coverage.sh` reports line coverage of `src/`.

| Target | What it checks | Execs (40 min) | Edges (cov) | Line coverage of the key file |
|---|---|---|---|---|
| `json_roundtrip` | parser never panics; canonical output is ASCII, re-parses to the same value and is a fixpoint (and, since the parser became a state machine, the same value or error message as the recursive parser, §2.2; the runs below predate that) | 57,882,230 | 988 | json.rs 81.5 % |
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

**Deliberate strictness.** The runs above also counted behaviour where Rust abstained and Python
voted or released: extra keys in a seal entry, a body with a byte-order mark or in UTF-16 or UTF-32,
integers beyond i128 and the rest of what Rust's JSON values cannot hold, loosely typed header inputs
and death-proof generations. The reference now refuses all of these too (docs/WIRE.md "Canonical
forms"); batch verification (docs/BENCHMARKS.md) remains the deliberate difference.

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
  `lone_survivor` so that the harnesses run the shipped code). `lone_candidate`, the record-only
  form of the same test (VERIFICATION W12), calls `votes_not_above`; it has no harness of its own. What the checked log entries mean
  (`select_evidence`), the lone survivor's decision (`lone_choice`) and the choice among the
  outcomes in `release_inner` (`release_outcome`) are proved too, as is how the first pass of
  `classify_evidence` turns check results into findings (`classify_entry`) and, by composition,
  `verify_seal` (§2.1). **Still not mechanised:** the checks themselves (reading the `Json`,
  signatures, `proves_dead`), and the persisted record. The guard harnesses prove each
  clause equal to the spec's; that the code applies them to the right inputs is tested only
  (`tests/rotation.rs`, the golden scripts, scenario M of the Python rotation tests).
* **Not covered:** the Kani transcription (`model_rust.rs`) models only SPEND and RELEASE of a
  bound or unbound record, so the refinement proofs say nothing about ADOPT, FREEZE or the
  candidate-removing RELEASE as a whole. The bounded exhaustive check starts from a CONTESTED record
  without candidates, so it never exercises a successful contested RELEASE. The differential
  driver and the fuzz targets do not generate FREEZE, ADOPT, stamps or gossip. The rotation
  safety argument for ADOPT and the contested RELEASE rests on the reference's TLA+ model (`formal/MC_rot_sibling*.cfg`)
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
| `.github/workflows/nightly-verify.yml` | the commands above (fuzz `run.sh`, `proofs/kani.sh --completing`) were run locally, and the workflow itself was executed on GitHub (as a pull-request run, since removed) on commits da45fad and 3be1757 and passed: all 8 fuzz targets at 60 s each with no crash, and the Kani harnesses that complete. It now runs on the schedule and on `workflow_dispatch` only. The harnesses added since have not run on GitHub |
| TLC / TLAPS | not re-run here; `formal/check.sh` covers them (VERIFICATION.md) |
