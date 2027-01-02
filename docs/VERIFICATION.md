# Verification status

This document states precisely what has been **mathematically verified** about
Sigil, with which tool, under which assumptions, and — just as importantly —
what has **not**. "Safe and bug-free" is not a property any tool can establish
for a whole system; what follows is the honest decomposition.

Three kinds of evidence, in decreasing order of strength:

1. **Machine-checked proof, no size bounds** (TLAPS) — the core safety theorem,
   also under charter rotation and constellation succession.
2. **Exhaustive bounded model checking** (TLC) — features the proof abstracts
   away, on small instances, each with mutation tests that must fail.
3. **Randomised conformance testing** — the real Python `Witness` is checked,
   step by step, against the abstract model the proof is about.

Everything here is reproducible with `formal/check.sh` (TLAPS proof + TLC
models) and `python -m unittest tests.test_conformance` (conformance + rotation
regression tests). The tools download pinned, SHA-256-checked binaries over TLS.

---

## 1. What is proven with no size bounds (TLAPS)

`formal/SigilProofs.tla` is an abstract transition system faithful to the
witness protocol of [SPEC §5.1–§5.2](SPEC.md) and the death proofs of §3.9, with
a single charter version per constellation. TLAPS (the TLA⁺ Proof System,
backends Zenon, Z3 4.8.9 and Isabelle2025) machine-checks the following for
**arbitrary** numbers of witnesses, sigils, transitions, generations and
constellations — there is no `MaxGen`, no bound on the sets, no enumeration.

| Theorem (module `SigilProofs`) | Statement | Status |
|---|---|---|
| `SpecSafety` | `Spec ⇒ □Safety`: in every reachable state, no sigil is an input of two different *complete* transitions (SPEC §8 Theorem) | **proved** |
| `SpecOneSealPerGen` | `Spec ⇒ □OneSealPerGen`: for any `(sigil, gen)` and charter version, at most one tid has a valid seal (SPEC §8 Lemma 1) | **proved** |
| `SpecDeathProofsSound` | `Spec ⇒ □DeathProofsSound`: a transition with a valid death proof is never complete, *including* the home-constellation binding of §3.9 (SPEC §8 Lemma 2) | **proved** |
| `SpecHonestNoEquiv` | `Spec ⇒ □HonestNoEquiv`: an honest witness never signs two tids for one `(constellation, sigil, gen)` | **proved** |

The proof is by an inductive invariant `Inv` (`InitInv`, `NextInv`, and
`Inv ⇒ Safety`), discharged through **842 proof obligations, all checked** in
≈ 60 s (`check.sh` runs it with `--strict`, i.e. incomplete proofs are errors).

**Quorum intersection with Byzantine witnesses is proved, not assumed.** Lemma
`HonestInBothQuorums` shows any two quorum-sized subsets of a fault-bounded
constellation share an *honest* member. It rests only on the finite-set
cardinality theorems of the TLAPS standard library (`FS_Union`, `FS_Subset`,
`FS_Difference`, `FS_Intersection`, `FS_MajoritiesIntersect`, `FS_CardinalityType`),
which are themselves machine-checked in that library and are the **only**
mathematical facts taken as given. The arithmetic fact `n > 3f` (where
`f = ⌊(n−1)/3⌋`) is discharged by Z3 (`FaultArith`).

### Assumptions of the proof (hypotheses, stated as `ASSUME`)

* Every constellation's membership is a **finite, non-empty** set.
* Every sigil's **home** satisfies the fault bound: `q = n − f` with
  `f = ⌊(n−1)/3⌋`, and **at most `f` Byzantine** members (SPEC §8). Other
  constellations (e.g. attacker-run "rogue" ones) are unconstrained but home no
  sigil of the model — a holder that trusts a rogue home has no guarantee, by
  assumption.
* Cryptography is **idealised**: a vote is a record, and only witness `w` can
  create a vote carrying `wit ↦ w`. Hashes, Ed25519 and tids are opaque
  identifiers; the sigil→home commitment of §3.2 is the constant map `Home`.
* The owner is **fully adversarial** (every spend request may reach any honest
  witness, in any order, at any time), and Byzantine witnesses may sign any
  vote for themselves. Votes are public and never disappear (STATUS, §5.3).

### What the proof abstracts away (hence does **not** cover)

Charter rotation (FREEZE/ADOPT, multiple versions, the contested state);
holder-side validation (conservation, output well-formedness); owner-signed
expiry; stamps; wall-clock time; the network; and bounded generations. These
are covered — to a bounded extent — by §2 and §3 below, or listed as gaps in §4.

A second TLA⁺ model, `formal/Sigil.tla`, is the pre-existing *concrete* model
that TLC checks exhaustively on fixed small instances (including a rogue
all-Byzantine constellation). It and `SigilProofs.tla` describe the same
transition system; `MC_proofs.cfg` (below) cross-checks that the proof's own
module is non-vacuous and that its invariant holds on reachable states.

### 1b. Safety under charter rotation, unbounded (`formal/SigilRotProofs.tla`)

`SigilRotProofs.tla` proves the same safety theorems **under charter rotation**,
for any number of charter versions (keys may be re-used across versions),
witnesses per version, sigils, transitions and generations: **3,772 proof
obligations, checked by tlapm 1.6.0-pre with `--strict`** (see the tlapm build
note below), none omitted.
Run it with `SIGIL_ROT_PROOF=1 formal/check.sh`, which also runs its TLC
instances (CI job `rotation-proof`); it takes tens of minutes, so the default
run skips both.

* `SpecSafety`: no sigil is an input of two different complete transitions.
* `SpecOneSealAcrossVersions`: at most one tid is sealed per (sigil, gen),
  counting the seals of every version.
* `SpecDeathProofsSound`: a death proof means the transition never completes.
* `SpecHonestNoEquiv`: an honest key, re-used or not, never signs two tids for
  one (sigil, gen), even across versions.

What is modelled, per honest key: it runs in one version at a time and only
moves forward; it may stay unfrozen in an old version (an ex-member that keeps
voting), FREEZE there, and ADOPT any later version it is a member of. Per sigil
it keeps the record of `sigil/witness.py` (gen, tid or NoTid or Contested,
candidates, abstain, the log of bind/release/seal entries) and performs SPEND,
RELEASE, the contested RELEASE, its settlement on a last candidate that is sealed
(W9) or the top of the evidence (W12, `ResolveLone`), the
lone-survivor binding (`LoneSurvivor`: a contested record whose releases left one
candidate binds to it when the record's own log, read as ADOPT reads it, has it
as the one live binding at the top, SPEC §5.2 step 2), FREEZE and ADOPT with
own-vote abstention. `LoneInv` proves the step preserves the invariant (all
obligations of the lemma proved); it uses the same local test `LoneLocal` as
the ADOPT rule and adds nothing to the evidence. ADOPT reads the union of the snapshots of
the honest members of a freezing quorum of the previous version, plus what its
Byzantine members may add (bind entries for any transition, release entries
only with a valid death proof, seal entries only with a valid seal). Quorum
intersection between every seal or against-quorum of a version and every
freezing quorum of it is **proved**, not assumed. The ADOPT rule proved
(`LoneOK`, `ResolveOK`) is exactly the one in `sigil/witness.py` and the Rust
witness (§4, Bugs 3 and 4).

Assumptions: each version's charter is finite and non-empty with `q = n − f`,
`f = ⌊(n−1)/3⌋` and at most `f` Byzantine members (`VersionsFaultBounded`);
idealised cryptography (only `w` creates votes carrying `w`); one home
constellation whose charter chain is fixed (FREEZE binding one successor makes
it the only verifiable chain). Not modelled: holder validation, expiry and
time, the network, and wallets (see §2 and §3b for those).

The resource bounds (SPEC §5.1 step 2a and the generation cap, §5.2 step 1a, §5.6
admission control) leave the proof unchanged: each is a SPEND or RELEASE the witness
declines, and in the model SPEND and RELEASE are actions that may simply not be
taken, so every behaviour of the bounded witness is a behaviour of the spec. ADOPT
now keeps each distinct log entry once; the model's log and snapshots are already
sets (`lg`, `ld`, `sb`, `sd`), so the evidence ADOPT reads is the same set. The
proof was re-run after the change (`SIGIL_ROT_PROOF=1 formal/check.sh`).

TLC instances of the proved spec (`MC_rotp*.cfg`; `MC_rotp_cex.cfg`, the proved rule on
the Bugs 3/4 instance, is opt-in via `SIGIL_TLC_EXTRA` as it takes over 20 minutes) check that it is non-vacuous
(recovery after rotation, abstention, contested release, lone inheritance,
seal settlement and settlement on the top of the evidence are all reachable) and that each condition of the rule is
needed: removing the own-vote condition, the seal-settlement condition or the
`top <= g + 1` guard, or the top-of-the-evidence guard of W12 (all of it, or only its strictness at the
candidate's own generation), or using the first sibling rule, is caught. The lone-survivor
step has its own probe (`MC_rotp_witness_lonesurv`: reached, 28,587 states) and three
mutants, each caught: without the top-of-evidence condition
(`MC_rotp_lone_notop_mutant`, `OneSealAcrossVersions` violated, 47,344 states), binding
next to a dead sibling of its own generation with no seal
(`MC_rotp_lone_samegen_mutant`, `OneSealAcrossVersions`, 50,189 states) and without the
own-vote condition (`MC_rotp_lone_noown_mutant`, `HonestNoEquiv`, 186,012 states). The
proved spec with the new step holds on `MC_rotp.cfg` (192,080 distinct states, depth 21).
`ResolveLone` (W12, a branch of `ResolveContested`) and `LoneSurvivor` overlap on a record with
one candidate: the first reads the record (candidates, generation, own votes), the second its log,
and only the second takes a dead sealed sibling without the seal branch. The witnesses try both.

**tlapm build.** (The certificate proof of §1f was written and checked with the pinned build, `tlapm` 1.6.0-pre, SHA-256 `99db29f119cb…`; it has not been tried with any other.) The `tlapm-1.6.0-pre` tarball is a rolling release and upstream rebuilt it
after the pin in `formal/check.sh` was taken (its SHA-256 is now `a4805d30cfee…`, the pin is
`99db29f119cb…`). With the rebuilt tarball, run locally, `SigilRotProofs.tla` checks
except for **three type-preservation steps** (`TypeOK'` conjuncts of `<1>T`, in the proofs of
the `Resolve`/`Release`-style lemmas, lines 1284, 1577 and 1724) that time out in Zenon,
Isabelle and Z3 with the default 5 s limit, and **the same steps fail on the commit before
the lone-survivor change** (5 timeouts there, 6 with it at the default limit, 3 with `--stretch
5`): this is the prover build, not the rule. None of the lemma `LoneInv`'s obligations fails.
The pinned build is no longer downloadable, so these proofs were **not re-checked with it**;
CI works from its cache of the pinned build. A cold cache fails the hash check by design.
Before the pin or the cache keys are changed, the three steps need a build-independent proof
(VERIFICATION §6, `formal/check.sh` header). After the merge with the issue #85 fix the same
steps time out with that build (6 of 3,772 here, 8 of 4,526 in `SigilSuccProofs.tla`) and no
others, as on the commit before the merge.

### 1c. Safety under constellation succession, unbounded (`formal/SigilSuccProofs.tla`)

`SigilSuccProofs.tla` proves the same safety theorems under rotation **and
constellation succession** (dead-man takeover, [SPEC §5.5](SPEC.md)), for any
number of charter versions, witnesses per version, successor-committee members,
sigils, transitions and generations, with keys re-used across versions and
committees: **4,526 proof obligations (4,208 before the lone-survivor step), checked by
tlapm 1.6.0-pre with `--strict`**, none omitted. The 970–994 s timing (about 16 minutes, from
an empty fingerprint cache on 4 cores) is for the pinned build and the 4,208-obligation proof;
with the rebuilt tarball the same proof takes about 7 minutes and **8 type-preservation
obligations time out, exactly the same 8 on the commit before the lone-survivor step** (§1b,
"tlapm build"), none in `LoneInv`; the whole `SIGIL_SUCC_PROOF=1 formal/check.sh`
run, with the TLC instances (and, when this was measured, the base proof), takes about 19 minutes.
Run it with `SIGIL_SUCC_PROOF=1 formal/check.sh` (CI job `succession-proof`),
which also runs its TLC instances.

* `SpecSafety`, `SpecOneSealAcrossVersions` (seals of every version count,
  those of a succeeded version included), `SpecDeathProofsSound` and
  `SpecHonestNoEquiv`, as in §1b.
* `OneSuccessor` / `OneSuccessorK`: the honest keys of a version (or of its
  committee) sign at most one successor each, so two different successors never
  both collect the authority's quorum, and the chain is the only one a holder
  can verify, whether its next version came from a rotation or a succession.

What is modelled, on top of §1b: every version may name a committee; MIRROR (an
unfenced honest standby member stores any owner-authorised binding; anyone may
push one); **mirror before vote** (an honest witness of a version with a
committee creates a vote only if a committee quorum's honest members stored the
binding); FENCE (a standby member signs a successor of its version and never
mirrors for it again); STANDBY (a committee enters standby with the evidence its
version's members adopt: a freezing quorum's snapshots, a fenced committee
quorum's mirror logs, or anything for version 0); and ADOPT after a succession
(from the mirror logs of a fenced committee quorum, plus anything its Byzantine
members add). Rotation stays available for every version, and old members are
never forced to stop: after a succession they keep voting (an old quorum that
was merely partitioned comes back), subject only to their own discipline. The
inductive invariant generalises the rotation proof's `Lineage` (the evidence any
key adopted for a version covers every earlier version, by a freezing quorum's
snapshots *or* a fenced committee quorum's mirror logs) and adds `MirVotes`
(behind every honest vote of a version with a committee there is a mirror
quorum), `StandbyLin` and `FenceShape`. Quorum intersection inside a committee
is proved (`HonestInBothKQuorums`), not assumed.

**Assumptions:** each version is fault-bounded as in §1b, and so is each
committee a version names (`q_k = n_k − f_k`, at most `f_k` Byzantine,
`CommitteesFaultBounded`); idealised cryptography; static corruption; and the
operator who drives a rotation or succession hands the new members and the new
committee the snapshots of the keys that signed (`_install` in
`sigil/network.py` and `sigil/server.py`), as for ADOPT in §1b. **No timing
assumption:** the dead-man period only decides when an honest standby member
fences, and FENCE may happen at any time in the model, so a partition mistaken
for death is covered. The heartbeat and dead-man machinery is liveness only.

**The proved rules match the code** (Python reference and Rust port alike): the
mirror-ack gate is checked when a vote is created and a refused SPEND stores
nothing; a standby member stands by for one version at a time, mirrors only
while unfenced, fences (durably) before it signs, and hands over its whole
mirror log. The resource bounds of standby members (an authorisation of at most
32 KiB, generations below 16, at most 4 transitions per sigil and generation,
release entries only for bindings it holds with death proofs of at most 128
KiB) are refusals of MIRROR, which the model allows not to happen, and the
STANDBY handover keeps the evidence as a set, as the model does.
`tests/test_succession_conformance.py` drives the real Python `Witness`,
`Standby` and `Network` under randomised adversarial schedules (an owner who
signs everything, a Byzantine witness, a Byzantine standby member in every
committee that acknowledges without storing, acks replayed across a
succession, old quorums coming back, crashes, rotations and takeovers) and
checks the model's `MirVotes`, the fence, inheritance, `HonestNoEquiv`,
`OneSealAcrossVersions` and `Safety` after every step: 25 × 45 steps by default
(182 votes, 24 takeovers, 41 rotations, 4 late votes by old quorums); 60 × 80
(539 votes, 76 takeovers, 85 rotations, 11 late votes) without violation. A
witness that ignores mirror acks, and a standby member that stores after it
fenced, are both caught. The Rust witness and standby member replay a 111-step
golden-vector script of the reference byte for byte (`succession` in
`rust/sigil-witness/tests/vectors.json`), and `bench/interop.py` runs a
dead-man takeover of a mixed Rust+Python home by a mixed committee.

TLC instances of the proved spec (`MC_succ*.cfg`, formal/README.md): instances A
(5,764 states) and C (three versions: a rotation into a version with a
committee, then its succession; 8,196 states) hold; removing mirror before vote,
the fence, the committee quorum of a succession, or the history a committee
must stand by with, is each caught; and probes show lone inheritance, contested
records, settlement of one on the top of its evidence without a seal (W12), late
votes by the old quorum, successor seals and recovery through a succession are
reachable. Instance B (`MC_succ.cfg`) is opt-in: it does not
finish within the CI budget.

The proof found one problem, in itself: the first complete draft stated four
frame steps as `\A E, v1 \in Vers : ...`, which TLA+ reads as bounding the
evidence `E` by `Vers` too, so nine obligations failed; quantifying `E`
unboundedly fixed them. No protocol or code bug was found by the succession
proof. Reviewing the code against the proved rules found one: the mirror-ack
gate failed open when a witness's registry lacked its own charter version (a
member of a version with a committee restarted with a registry file nobody
updated): it found no committee and voted without acks, which the model does
not allow. It now creates no vote until it knows its charter (Python and Rust,
`test_a_witness_without_its_own_charter_votes_on_nothing` and
`without_its_own_charter_nothing_is_voted_or_signed`). Failing closed made such a member useless
until someone gossiped the chain again, so the charter chains a witness or
standby member learns (gossip, ADOPT, STANDBY) are now persisted in its store
and merged into the registry file's at start (`tests/test_charter_memory.py`,
Rust `adopted_member_votes_after_a_restart_with_an_old_registry_file`,
`chain_learned_by_gossip_survives_a_restart`,
`standby_member_keeps_its_charter_across_a_restart_with_an_old_registry_file`,
and the restarts in the integration test of a cooperative rotation with a
committee). A stored chain is verified again on load; one that does not
verify or forks from the file's is ignored, which only fails closed again.

**Code that stores less than the model.** ADOPT keeps in the new record's log
only verified bind entries and the verified releases and seals of transactions
bound in the evidence (SPEC §5.4). The proved spec keeps every entry it
models, so the code may forward fewer releases or seals than the model. Every
such entry was either unverifiable (never modelled) or about a transaction no
binding in that evidence names, which no decision at that ADOPT reads; at a
later ADOPT its absence is what the model produces when the Byzantine member
that supplied it omits it, a run the proofs cover. STANDBY filters a standby
member's handover with the same classification (SPEC §5.5, the shared
`classify_evidence`, Python and Rust, used by `Standby.enter`): the
succession spec keeps every handed-over entry in the member's mirror log, the
code the verified binds, the verified releases and seals of bound transactions,
a bounded number of releases whose death proof names a charter the member does
not know (a later adopter can verify them), and verified votes of members on a
bound sigil or by members of the version handed over. Every binding the
model's mirror holds with a valid owner authorisation is kept, so the bindings
behind every vote reach the successor exactly as in the model. Votes are kept
because ADOPT reads an adopter's own votes out of the evidence and the mirror
is the only carrier of a retired key's votes across more than one version
(dropping them let a key re-used two versions later vote a sibling of its own
vote; review regression `tests/test_review_fixes.py`). What is dropped is
either never modelled (unverifiable, or a vote by a non-member) or an entry
the successor's own ADOPT would drop from that evidence anyway, and handing it
on or not changes no ADOPT outcome. A mirror log that keeps fewer such entries
is what the model produces when the Byzantine predecessor that supplied them
omits them. The code therefore still refines the proved specs (rotation and
succession).

### 1d. The wallet guard, unbounded (`formal/SigilWalletProofs.tla`)

`SigilWalletProofs.tla` proves, for **any number of members and transitions** (n members,
f = ⌊(n−1)/3⌋, q = n − f, at most f Byzantine), the safety of the guard of
[SPEC §4](SPEC.md) rules 3a and 3b (`Wallet._bound_elsewhere`): `GuardSound` (a passing guard means every
other transition has at most f honest holders, so none is sealed), `GuardNoLive` (every answering honest member
that holds another transition holds one the wallet released), and `UnpledgeSound` (a released transition is
never sealed, ever after, in the machine of the module). With ADOPT of a released binding (`SpecRot`: a
rotation or succession handing a binding to any honest members, SPEC §5.4) the two guard theorems still hold in
every reachable state, because they depend on the count, not on the charter. 354 obligations, all proved
(Zenon, Z3, Isabelle backends; about 20 s). The machine includes the **late bind** of SPEC §5.1 step 4a (`LateBind`: an honest
member with no holding binds an expired authorisation when a seal of it exists, `LateOK(u) == Sealed(u)`); the invariant
`Inv` (a released transition has no honest holder) is preserved because a sealed transition has more than f honest
holders (`FewHoldersNotSealed`), so it was never released. The two mutants `MC_walletp_late_byz_mutant` (a Byzantine vote
is evidence) and `MC_walletp_late_any_mutant` (none) break `Inv` and TLC refutes them. CI job `wallet-proof` (`SIGIL_WALLET_PROOF=1 formal/check.sh`).

*Assumptions, stated in the module as `Faithful`* (the proof says what it needs): F1 an honest member that answers
reports every transition it holds; F2 an honest member's evidence is never invalid; F3 an honest member's report
lacks evidence only for a **sealed** transition (a checkpointed record, SPEC §5.7: assumption (E) of rule 3b, which
a charter's `evidence` flag declares), **for a transition within the reply's caps** (SPEC §5.3: the witness reads at
most 64 distinct transitions at the reported generations and returns at most 4 entries, its own votes first, so the
binding of a record that is not contested and its own votes are never cut unless the owner signed more than 64
transitions of the sigil at those generations. A contested record with more than 4 candidates sends no evidence for
the surplus, but the guard judges its `CONTESTED` report as one and blocks on a single valid entry); F4 at most f members are silent. Byzantine members report anything with any
evidence. The same shape as the TLAPS proofs above: the module's constants satisfy its own `ASSUME`s on a concrete
instance (`MC_walletp.cfg`, n = 4: TLC evaluates them and checks the invariant and both theorems at every guarded
signing; `MC_walletp_rot.cfg` with ADOPT), each guard clause has a mutant that TLC refutes (`MC_walletp_margin_mutant`
margin f+1, `…_silent_mutant` silent members not counted, `…_released_mutant` a valid report of an unreleased
transition set aside, `…_counted_mutant` evidence-less reports not counted), and two probes show a signing and a
release are reachable.

*What it does not prove.* That a seal never depends on the check (Lemma 1 of `SigilProofs.tla` does); expiry and
clock skew (`SigilExpiry.tla`); that the Python code implements the guard (the TLC models of §2, the conformance
tests of §3b and `tests/test_status_evidence.py`, `tests/test_byzantine_late_vote.py`, `tests/test_charter_evidence.py` do,
by test, not by proof); that honest members satisfy F1 to F3 (a property of the witness code, tested: golden
vectors, `tests/test_status_evidence.py`; for the Rust witness also checked on every reachable state of a small
world, with a mutant per assumption, and the evidence matching proved by Kani: [VERIFY_RUST.md](VERIFY_RUST.md) §3.5); the charter's `evidence` declaration being true of the members of a
version (an operator's claim, checked only by the daemons' announced features); the liveness of the second
transition (rule 3a step 3: TLC only); and the wallet outside the guard (pledges, abort, crash recovery: §2's
`SigilWallet.tla`, small instances). The wallet state machine around the guard is **not** unboundedly proved.

---

### 1e. The late bind under rotation and succession (`formal/SigilLateRotProofs.tla`, `formal/SigilLateRotAll.tla`, `formal/SigilLateRot.tla`)

The late bind of [SPEC §5.1 step 4a](SPEC.md) together with charter versions, ADOPT, successor committees and standby
members. Both modules take the succession machine of §1c as it is (a version without a committee is plain rotation) and
add the authorisation's life: transitions expire, a **new** binding needs a live one or a seal of the member's **own**
version for exactly `(sigil, gen, tid)` (`LateSpend`), and the wallet releases an expired pledge that no honest member of
the current version holds (`Unpledge`, SPEC §4 rule 3).

**Proved, unbounded** (TLAPS, 468 obligations; any number of versions, members, committees, sigils, transitions and
generations; `SIGIL_LATE_PROOF=1 formal/check.sh`, CI job `late-bind-proof`; it builds on the theorems of `SigilSuccProofs.tla`, whose own
obligations are checked by the `succession-proof` job):

* `LateRefines`: every run with expiry, the late bind and release is a run of §1c's `Spec`. So `Inv`, `Safety`, one seal
  per generation across versions, death-proof soundness and honest non-equivocation hold with the late bind.
* `LateReleaseHeld` and `LateReleaseNotSealed`: after a pledge is released in version *v*, no honest member of *v* has
  voted for the transition in *v* or earlier, or holds it while still in *v*; *v* never seals it, whatever rotates later.
* `SealInherited`: a member of a version later than a sealing one is never free to bind that `(sigil, gen)`: ADOPT gave it
  the binding. So the condition "of the member's own version" is not what safety rests on against **older** seals: there
  is no unbound later member for an older seal to persuade.
* `LateReleaseNoReplay`: after a release in version *v*, no MIRROR step ever stores the released binding at an honest
  standby member of *v*'s committee, the members a successor of *v* adopts from. The step is the SPEC §5.5 rule: a
  binding not held is stored only while live or on a seal of *v* for exactly it.

**Checked by TLC** (`MC_lrot*.cfg`, one coin, two rival transitions, n = 4, q = 3, two versions): all of the above plus
`ReleasedVoteRevived` (after a release, an honest vote for the transition exists only in a later version whose ADOPT
evidence held its binding: the late bind alone never brings it back), which is **not** proved unboundedly. Widening the
evidence to older versions' seals changes nothing (`MC_lrot_older`, the same 19,390 states); widening it to **newer**
versions' seals breaks `ReleasedFreeThere` (a member left in the old version binds a transition it released);
ignoring that the record moved past the generation breaks `HonestNoEquiv`; evidence of *f* votes, of none, or of another
transition breaks `ReleasedFreeThere`.

**Found here, and fixed: the MIRROR replay.** MIRROR used to verify an authorisation with `now = null`. With a successor
committee, no faulty member was needed: the owner signs *T*, it reaches nobody; *T* expires and the wallet releases it;
someone who has the expired authorisation sends it as a MIRROR; the home is succeeded; the new members adopt the binding
and seal a payment the owner was told had failed. No sigil was consumed twice. Now a standby member stores a binding it
does not hold only while it is live, or on a seal of exactly it (SPEC §5.5). Backing: TLC `MC_lrot_replay` (holds:
`ReleasedNotMirrored`, `ReleasedNeverSealed`, also asserted by `MC_lrot`, `_older`, `_succ`, `_promote`) against
`MC_lrot_mirror_mutant` (no expiry check: violated) and `MC_lrot_mirror_thin_mutant` (evidence of *f* votes: violated);
`MC_lrot_witness_expired` and `_mirror` (a binding mirrored while live is still voted by a successor after expiry; a
standby member that missed a binding takes it later on the seal: both reachable); TLAPS `LateReleaseNoReplay`; tests
`tests/test_standby_expiry.py`, `rust/sigil-witness/tests/succession.rs`, `vectors.json` (`succession`),
`tests/integration/test_released_replay_daemons.py` (the replay and the late standby member, Python, Rust and mixed).

**A released pledge is never sealed by any later version (`formal/SigilLateRotAll.tla`).** The module above proves "no version
that released it, or an earlier one, seals it"; that no LATER version does was only model-checked, on two versions. It is
now proved for all sizes: **TLAPS, 2,354 obligations** of its own (it extends the module above, whose 468 are checked as
before), run by `SIGIL_LATE_PROOF=1 formal/check.sh` (6 to 9 minutes on 4 cores). The earlier proof stopped because the machine it
is about lets a member of a version's successor committee enter standby **late with the snapshots of any freezing quorum**,
not those the members of its version adopted. A quorum no member of the version used can hold a binding that an honest
key voted while it was live and froze after the others handed over; the committee member mirrors it after the pledge was
released (the code could do this: the wallet released while a standby member had not entered standby yet), the successor adopts it from that mirror, and seals it. With three versions TLC finds this in 11 steps
(`MC_lrotp_standby_mutant`: h1 votes `Ta`, h1 to h3 freeze, h4 adopts v1 from a quorum without h1, `Ta` expires and is
released in v1, k1 enters standby with a quorum that has h1, fences, v2 = {k1} adopts and seals `Ta`). So the answer to
"is the property false, is it true under an assumption, or is the model too loose" is: **the model was too loose, and one
hypothesis remains that nothing guarantees** (below). The proof is for the same machine with three guards, each a rule of the
SPEC; every run of the restricted machine is a run of the unrestricted one (`LateRefines2`), so nothing proved before is weakened:

| Guard | Says | SPEC / code | Whether it is guaranteed |
|---|---|---|---|
| `EntryOK` | a member of *v*'s committee enters standby for *v* with evidence that an adopter of *v* adopted (`EvOK`), **or** while nothing has been released in *v* | SPEC §4 rule 3: the release waits until every member of the current version, standby members included, says it serves it; `Wallet._serves` in `unpledge_if_unbound` | enforced by the wallet: the machine it implements (`LSpec3`: any evidence at STANDBY, release only when v's committee stands by, `Entered`) is proved to refine the restricted one (`CodeRefines`), so `CodeNeverSealed`, `CodeNoHonestVote`, `CodeNeverComplete` hold of it (`tests/test_late_standby_release.py`, `tests/integration/test_late_standby_daemons.py`; `MC_lrotp_code`, refuted without the wait: `MC_lrotp_code_mutant`, `MC_lrotp_standby_mutant`) |
| `MirrorGate` | a standby member mirrors only for the version it entered standby for | SPEC §5.5 ("MUST NOT acknowledge, sign or fence before"); `Standby._active()`, `mirror_bind` rejects another `version` | enforced by the standby member (without it: `MC_lrotp_gate_mutant`) |
| `ForgeOK` | no Byzantine signer adds a binding released below the adopting version to the evidence of an ADOPT or STANDBY | SPEC §5.8, release certificates: `Wallet._certify`, `UNHELD`/`EXPIRE`, and the certificates' effect in ADOPT and STANDBY (`classify_evidence`) | **enforced** when the release left a certificate: the machine with certificates (`LSpec4`, no `ForgeOK` in it) is proved to refine the code's machine (`CertRefines`). Without one (an older wallet, a home of older daemons) it is an assumption, and `MC_lrotp_forge_mutant` is the revival |

*Proved* (`LSpec2`, the restricted machine, for every number of versions, members, committees, sigils, transitions and
generations): `ReleasedNoHonestVote` (no honest key votes for a released transition in any version from the releasing one on),
`ReleasedNeverSealed` (no version seals it, and the releasing and earlier versions inherited every older seal), and
`ReleasedNeverComplete` (it never completes). A pledge whose transition already had a death proof when it was released is
set aside (ghost `rd`): such a transition cannot complete whatever is sealed (`DeathProofsSound`), and it may still be sealed
at one input. The inductive facts are `PR` (what a release leaves behind: no vote, no record, no evidence, no snapshot, no
mirror log mentions the binding from the releasing version on) and three static ones of the machine (`Aux`).

*Checked by TLC on the proved machine itself* (`MC_lrotp*.cfg`, three versions v0 = {h1,h2,h3,z} → v1 = {h4} with committee {k1}
→ v2 = {k1}, and the order succession-then-rotation; `Inv`, `RI`, the inductive invariants `RI2` and `Aux` and the three
theorems on every reachable state): `MC_lrotp` 1,496 distinct states, `MC_lrotp_succ` 1,372, each about 25 s; the three
guards each have a mutant that is refuted (`MC_lrotp_{standby,gate,forge}_mutant`); probes show that a committee member enters
standby after the release, that version 2 is adopted after a release in version 1 and version 1 after one in version 0.
`MC_lrotp_code` checks the code's machine (`LSpec3`, with the release record invariant `EI`), 1,460 distinct states.
`MC_lrotp_2t` (opt-in, two rival transitions, 65,304 distinct states, about 12 min on a shared machine) is the same with an equivocating owner.

**The replay by a faulty member, closed by release certificates (SPEC §5.8).** A sealed transition is guaranteed only
**one** honest copy in a handover (n = 4: a sealing quorum and a handing-over quorum share two members, one of which may
be faulty and omit it), so one faulty copy of a real authorisation looks exactly like it, and no rule that counts copies
separates them. A rule at the vote instead (no first vote on an inherited expired binding) also stops legitimate
completions (a successor voting a mirrored payment, healing a rotated home, a swap whose counter-party does not sign
again; `tests/test_standby_expiry.py`, `tests/test_late_bind.py` pin some). So the release itself leaves the evidence:
every member and every committee member sign that they hold nothing, and the certificate travels with the honest
members' handovers and voids the authorisation. *Proved* (`LSpec4`, all sizes): `CertNeverSealed`, `CertNoHonestVote`,
`CertNeverComplete`, with `CI` (who holds a certificate) the new invariant. **`LSpec4` models a release that stores its
certificate at every participant at once**: it strips the Byzantine additions only, the honest part holding nothing to
strip (`PR`). It says **nothing** about a certificate stored in part, late or never, and has neither the veto nor the two
forms of SPEC §5.8; those are `SigilCertVeto.tla` and the TLC models below. *Checked by TLC* (one handover): `MC_lrotp_cert` 11,008 distinct states; `MC_lrotp_cert_strip_mutant` (the adopter
keeps what a certificate names) and `MC_lrotp_cert_carry_mutant` (the handover drops certificates) are refuted;
`MC_lrotp_cert_succ` adds the committee, 30,976 distinct states. *Assumed, not proved, by the TLAPS result:* the model's
certificate exists exactly for the releases the wallet's rule allowed, and every honest member stored it (the next
paragraphs drop both, with TLC only); signatures are unforgeable; and every honest member of a later version runs a build
that reads certificates. Tests: `tests/test_late_standby_release.py`, `tests/test_release_certificate.py`,
`tests/integration/test_release_certificate_daemons.py`, `vectors.json` (`release_certificate`). The `SigilLateRot.tla`
statement `ReleasedNeverSealed` stays model-checked there (two versions; false with `Forge`: it has no certificates).

**A certificate takes effect in two ways (SPEC §5.8), and no holder is trusted to follow a release rule.**

**The history rule.** A member signs no release statement and no storage receipt for a binding its log ever held. Before
it, the drop lost one seal per coin with no faulty witness: the members that had released a **sealed, dead** two-input
transition certified it, a handover to members unable to verify the death proof dropped the sealed bind, and a rival was
sealed (`MC_lrotm_anyhistory_mutant`, `_anyhistory_standby_mutant` refute that rule; SPEC §5.8).

*Proved, unbounded* (`formal/SigilCertVeto.tla`, TLAPS, 812 obligations, `SIGIL_LATE_PROOF=1`): `VetoNeverSealed`: a
certificate that every honest member and every honest standby member of its version stored before it froze or fenced is
never followed by a seal of what it names, in that version or any later one, for any number of versions, members, standby
members and transitions, with faulty members adding any signed certificate to any handover. This is **no revival** for a
released pledge. The abstraction: no bind entries (a member votes anything the veto and its own UNHELD statement allow);
storing may be partial, late or absent; the signers' condition is that they serve the version and hold no vote there.
A seal from a version *before* the certificate's is excluded by the inheritance theorem of §1c, not by this module.

*Proved, unbounded* (`formal/SigilCertHistory.tla`, TLAPS, 861 obligations, `SIGIL_LATE_PROOF=1`), for the history rule:
`SealIsCarried` (the `bind` entry of a sealed transition is held by every honest member and standby member of every later
version) and `FinalNamesNothingSealed` (a certificate signed and stored by every honest member and standby member names a
transition that no version, earlier or later, seals). It is `SigilCertVeto`'s machine plus bind entries: a vote logs one
(after a committee quorum mirrored it), a handover keeps all of them except any a final certificate names, and a signer's
log never held what it signs. Release entries and death proofs do not appear, so nothing depends on an adopter verifying
them. Assumed: an honest member in every version, and an honest member in the intersection of two quorums, and of two
committee quorums, of a version. Not modelled: how ADOPT turns logs into records, generations, checkpoints, old builds.
`MC_certh.cfg` checks the invariant on a small instance (55,216 distinct states); `_nohistory_mutant` refutes the rule
without the condition; two probes show certificates and seals are reached.

*Not proved unbounded:* that these compose with the inheritance theorems of §1c into one seal per coin under the code's
whole drop rule (argued, SPEC §5.8). Checked by TLC on small instances:

* `formal/MC_lrotc.tla`: anyone who can sign a request collects `UNHELD` statements at any time, with no STATUS sweep and
  no wait for the committee, and stores the certificate at whichever members still take it, or at none. A certificate
  **stored** everywhere is never followed by a seal or an honest vote (`StoredNeverSealed`, `StoredNoHonestVote`;
  rotation, a committee of four, three versions), and nothing a certificate removed from evidence is ever sealed
  (`VoidedNeverSealed`, `OneSealAcrossVersions`). Signed-only or partly stored ones do not give "never sealed"
  (`_unstored_`, `_somestore_`, `_nostandbystore_mutant`), and a certificate that does not take every member and every
  committee member can name what an honest one holds (`_partial_`, `_standbyquorum_mutant`; the second was found by this
  model, and the honest wallet's own rule had hidden it, `MC_lrotc_honest`). Signers require expiry (`_live_mutant`).
  Over three versions a final certificate can drop a binding an honest key voted in an *earlier* version, never sealed
  and never to be (`_witness_late_store`, a probe), so `VoidedNeverVoted` is a one-handover property.
* `formal/MC_lrotd.tla`: the shape in which the previous rule (any certificate drops, no veto) sealed two spends of one
  coin: v0 = {a,b,c,z} → v1 = {d,e,g,z} → v2 = {k}, z faulty, a member of v1 that adopts after the certificate reached
  one member of v0. `MC_lrotd_late_store` / `_partial` are that trace (64 and 128 distinct states) and hold;
  `MC_lrotd` is every freeze order, adopting quorum, faulty addition, showing of a final certificate and storage order
  on the same members (1,857 distinct states; the certificate is v0's, the rival is bound in v2) and holds `Safety`,
  `OneSealAcrossVersions`, `StoredNeverSealed`, `StoredNoHonestVote`, `VoidedNeverSealed`. Refuted: the previous rule
  (`_oldrule_*`), the stopgap in which certificates drop nothing and nothing is vetoed (`_stopgap_`: a released
  transition is revived, which is why that was not enough), no veto (`_noveto_`), certificates not carried
  (`_nocarry_`), and a certificate that drops once one honest member stored it (`_somefinal_`). Probes show the attack
  shape and a released coin being spent are reached.
* **Forged certificates and the seal override** are checked with certificates faulty members made up
  (`MC_lrotc_forged` holds `VoidedNeverWithSeal`; `_noseal_mutant`, `_forged_mutant` are refuted). Partial or forged
  certificates and receipts are rejected by `release_cert_key` in the code; the models take that as given.

**A release while a rotation is incomplete** (SPEC §5.8). `MC_lrotz.tla` is `MC_lrotc`'s machine with a holder: a
frozen member and a fenced standby member may sign UNHELD, they store nothing, and the holder releases only when every
honest participant without the certificate is frozen or fenced and there are at most *f* (*f*ₖ) of them. The hand-over
then completes at any later time, with any quorum, or never. No release is ever sealed and no honest key ever votes it
(`FrzReleasedNeverSealed`, `FrzReleasedNoHonestVote`), with all of `MC_lrotc`'s invariants. Model-checked only
(instances below, f = f_k = 1); the TLAPS theorems assume every honest participant stored the certificate and do not
cover it. The argument for every size is counting: a freezing quorum of *n* − *f* keys has more than *f* members that
were not frozen at the release, so one honest one of them stored the certificate before it froze.

| config | instance | expected | distinct states |
|---|---|---|---|
| `MC_lrotz`, `_rival` | rotation, v0 n=4 (one faulty) to v1 n=1; one or two transitions of the coin | hold | 401; 27,515 |
| `MC_lrotz_three` | the same with a further hand-over to v2 | hold | 1,479 |
| `MC_lrotz_succ`, `_succ_rival` | committee of four (one faulty), rotation or takeover | hold | 2,142; 205,514 |
| `_anyfrozen_mutant`, `_onemore_mutant` | any number, or f + 1, members without the certificate | **violated** | — |
| `_anyfenced_mutant`, `_onemorefenced_mutant` | the same for standby members | **violated** | — |
| `_blindfrozen_mutant`, `_blindfenced_mutant` | signing without the history rule or the mirror check | **violated** | — |
| `_witness_frozen`, `_witness_fenced`, `_witness_rival`, `_witness_succ_rival` | probes: released with a frozen (fenced) member and v1 runs; the rival is sealed afterwards | reached | — |

The code: `tests/test_incomplete_rotation_release.py` and `tests/integration/test_incomplete_rotation_daemons.py`
(Rust, Python, mixed homes; a member frozen or fenced, the release, the same hand-over completed with that member
lying; a daemon from before, commit 5972adc, keeps the pledge). What it costs: nothing of such a release is final, so a
faulty member that replays it into the next version leaves the coin bound to it until the owner signs it again
(`cli complete-released`), SPEC §5.8 limitation 3.

Further instances (`SIGIL_CERT_CHECK=1 formal/check.sh`, CI job `certificate-check`, TLC only):

* `MC_lrote`: `MC_lrotd`'s members with a successor committee at version 1 (one honest standby member and z): late
  adopters, late standby entry, mirrors, fences, and version 2 formed by rotation or succession. `Safety`,
  `OneSealAcrossVersions`, `DeathProofsSound` (vacuous: no death), `StoredNeverSealed`, `VoidedNeverSealed` hold.
  `MC_lrote_big` (the committee of four: three honest standby members and z) is exhaustive too: 140,300 distinct
  states, depth 23, about 5 minutes on 4 cores; the same invariants hold.
* `MC_lrotf`: members on old daemons, three versions of four with one faulty key each, in v1 and v2 one old member
  (first certificate build, or before certificates): P1 (`OneSealAcrossVersions`) and P2 (`StoredNeverSealed`) hold.
  Two first-build members in v2 break P1 (`_old2_mutant`); two from before certificates break P2 (`_pre2_mutant`) and
  keep P1 (`_pre2`). So the threshold in these instances is f = 1; "up to f at every size" is argued by counting, not
  checked. Old members in the releasing version are not modelled (no certificate can be final there).
* `MC_lrotg`: the stuck coin is reachable (every member of v1 holds Ta bound and vetoes it) and stays so while the
  owner does not sign again; once it does, every member can vote and, with fair scheduling, Ta is sealed.
* `MC_lrotm`: the dead two-input transition. All invariants hold with every adopter able to verify the death proof, and
  with adopters (`_blind`) or committee members (`_blind_standby`) that cannot; `_old` has one member of v1 on the old
  rule (the other holds it) and holds. `_anyhistory_mutant` and `_anyhistory_standby_mutant` (the rule before) are refuted;
  `_nocert` shows that without certificates unable adopters are harmless; `_witness` (a certificate becomes final) and
  `_witness_spend` are probes. Signers' RECEIPT refusal is not modelled (it only withholds a certificate).
  `MC_lrotf*` applies the history rule to its old-daemon members too; no instance of it has a dead transition.

**A certificate drops only for a later version (SPEC §5.8).** The third safety defect found in the release-certificate
rule. v0 = {a,b,c,z} splits at one generation (a votes u1, b votes u2, faulty z votes u1), which is a death proof of any
other t there; a takeover makes v2 before any member of v1 adopted; v2 truthfully certifies u1; a member of v1 that
adopts only then dropped u1 and voted t on mirror acks its committee had signed, so t was sealed. One faulty key.
**Why the models and proofs above missed it:** `SigilCertHistory.tla` lets a handover drop a binding that can no longer
be sealed (`Gone`), and u1 is one. It proves that no certificate drops what a seal rests on, not what a death proof rests
on. Nothing in it excluded adopters of superseded versions.

* *Proved, unbounded* (`formal/SigilCertBlock.tla`, TLAPS, 613 obligations, `SIGIL_LATE_PROOF=1`), `BlockerCarried`:
  with handovers that drop only under a final certificate of an **earlier** version, if every handover out of version 0
  holds the bind of one of a set `O` of transitions then every honest member and standby member of every later version
  holds the bind of one of `O`. Its machine is a restriction of `SigilCertHistory.tla`'s, with two facts of the code added
  (a holder signs no receipt; a standby member that holds a certificate mirrors no more). Not modelled: ADOPT's record
  rule (that the holder of `u` at g votes no `t` at g), generations, checkpoints, old builds.
* *Model-checked only* (`formal/MC_lroth*.cfg`, `SIGIL_CERT_CHECK=1`): the free machine from the split vote (v0 of four,
  v1 = {d} with a committee of one, v2 = {p}; 85,728 distinct states) holds `Safety`, `OneSealAcrossVersions`,
  `DeathProofsSound`, `HonestNoEquiv`, `StoredNeverSealed`, `StoredNoHonestVote`, `VoidedNeverVoted`,
  `VoidedNeverSealed`; `_anyversion_mutant` (the rule before) is refuted; `_atmost` (`<=`) holds; `_reuse` (v1's key
  serves v2 too) holds; `_old1` (v1 of four, one old member) holds and `_old2_mutant` (two) is refuted, as is
  `_guided_mutant`; `_deeper` (the old drop rule, but no vote in a superseded version, which no member can know
  reliably) holds. `MC_certh_block*.cfg` is a small instance of the proved statement, refuted with drops of any version.
* *Argued:* that the rule holds back nothing that has to be dropped (a certificate of w applies at every version above w;
  an honest adopter is never handed one of its own version while it adopts, since that needs its statement), that the
  threshold for old builds is f at every size. The composition with the rest into one seal per coin is §1f.
* *Tests:* `ACertificateOfALaterVersion` (`tests/test_certificate_double_seal.py`), `Superseded` and
  `AHomeFromBeforeCertificateVersions` (daemon tests, the latter against commit 5972adc), mutants `certver_*`. The
  contested-record reading (`_lone_survivor`) is tested in Python only, and no model covers it.

The code: `tests/test_certificate_double_seal.py` (the double seal by rotation and by a takeover with a late standby
member, the veto, the final form; all fail on the previous rule) and daemon tests in
`tests/integration/test_release_certificate_daemons.py` (Rust, Python, mixed homes).

*What it does not cover.* (The one-machine proof of one seal per sigil with certificates is §1f.) Clocks and skew (`SigilExpiry.tla`, single version; the standby member's clock is assumed to
lag the holder's by at most `skew`, as a witness's is), signing a released transition again, more than one coin or
generation per instance, checkpoint compaction together with the late bind, and the code itself (tests).

### 1f. One seal per sigil with release certificates, unbounded (`formal/SigilCertSafety*.tla`)

The machine and invariant are in `SigilCertSafety.tla`; the proof continues in `SigilCertSafetyVotes.tla`,
`SigilCertSafetyHandover.tla` and `SigilCertSafetyProofs.tla` (a chain of `EXTENDS`; split only because one module of
all the obligations runs tlapm out of memory on a 16 GB machine). 6,039 obligations (109, 2,009, 1,641, 2,280), about
20 minutes on 4 cores, peak about 8 GB of system memory.

One machine, one inductive invariant: the succession machine of §1c (votes, seals, death proofs, SPEND, RELEASE,
contested records, FREEZE, ADOPT after a rotation or a takeover, MIRROR, STANDBY, FENCE; forged handover evidence
arbitrary) plus release certificates. It does not change `SigilSuccProofs.tla` or the three certificate modules; it
imports the former's definitions and static lemmas and restates the invariant, because a drop breaks the base
Lineage conjunct.

**Proved** (TLAPS, `--strict`, any number of versions, members n ≥ 3f+1 per version and per committee, standby
members, sigils, transitions and generations; `SIGIL_CERT_PROOF=1`, CI job `certificate-proof`):

* `CSpecSafety`: no sigil is consumed by two complete transitions;
* `CSpecOneSealAcrossVersions`: one sealed transition per sigil and generation, across all versions;
* `CSpecDeathProofsSound`: no transition has both a death proof and all its seals;
* `CSpecHonestNoEquiv`;
* `CSpecFinalNeverSealed`: no version, earlier or later, seals what a final certificate names.

Certificates in the machine: a storage receipt needs the history rule (`HistoryOK`, `SHistoryOK`) and a member that is
not frozen (a standby member not fenced); a certificate is final when every honest member and standby member of its
version signed one; ADOPT, STANDBY, takeover and the contested record's re-read may drop any set of bindings that a
final certificate of a **strictly earlier** version names; an adopter applies any set of the death proofs, so one
that cannot verify a proof is covered; handovers carry the names in the honest snapshots; any key may
store any name as a veto at any time (so every bare certificate, including the `retired_ok` statements of frozen and
fenced members, is covered, whatever its statements say); a vote or mirror ack for a stored name needs a seal.

**Assumptions**: those of §1c (`HonestByzDisjoint`, `VersType`, `MembersType`/`Finite`/`Nonempty`, `QuorumType`,
`CommitteeType`/`Finite`, `KQuorumType`, `TidsNoTid`, `ContestedFresh`, `VersionsFaultBounded`,
`CommitteesFaultBounded`, `HeaderType`); the new module adds none.

**Not in the machine**: an authorisation's expiry, so signing the same transition again after a certificate of it (the
veto here lasts for ever); the UNHELD statements' own conditions and the holder's (any name can be stored or
receipted under the two receipt rules); that a released pledge is never voted for while a hand-over is incomplete
(the bound of f frozen, f_k fenced members, `MC_lrotz*`: a different property, model-checked); size limits;
checkpoints and SETTLE; builds that predate a rule (thresholds: model-checked, below and §1e); the late bind's clock
(§1e, `SigilLateRotAll.tla`); that the code refines the machine (tests).

**Model-checked** (`formal/MC_certsafe*`, the proved spec itself with quantifiers narrowed; see the module's header):

| config | instance | expected |
|---|---|---|
| `MC_certsafe`, `_pair`, `_succ`, `_byz` | three versions of one member; two coins; a committee; v0 of four with one faulty key | `CInv` and the theorems hold |
| `_guided` | the steps of the late-adopter trace of §1e (v0 of four, committee at v1) | hold |
| `_old2`, `_old3_mutant` | the certifying version (v1 of four, z faulty) with two, or all three honest, members on the build before the history rule, which signs for a binding it only inherited and has since released; the steps of that trace only | hold / `OneSealAcrossVersions` violated: the threshold n − f − 1 of SPEC §5.8 limitation 6 |
| `_nohistory_mutant` | a receipt for a binding the log holds | `OneSealAcrossVersions` violated |
| `_frozen_mutant` | a frozen member signs a receipt | `OneSealAcrossVersions` violated |
| `_version_mutant` | a certificate drops whatever its version | `DeathProofsSound` violated |
| `_witness_drop`, `_witness_moved` | probes: an adopter drops a forged binding under a final certificate; the coin is then sealed elsewhere | reached |

With the three rules in place, the proof shows a final certificate can only drop bindings that no seal rests on; in
the TLC instances the drop that occurs is of evidence a faulty member added.

---

## 2. What is model-checked exhaustively (TLC)

Each model is checked on a small instance; `*mutant*` / `*witness*` configs
**must** report a violation (so we know the checks have teeth). State counts are
from TLC 1.8.0 on 4 cores; `formal/check.sh` and CI now pin TLC 1.7.4 (§6), so a re-run may differ in time
but checks the same configs. All of these run from `formal/check.sh`.

| Config(s) | Module | What it checks | Bound / instance | Result | Distinct states |
|---|---|---|---|---|---|
| `MC`, `MC_all`, `MC_lazy` | `Sigil.tla` | SPEC §8 on the concrete witness model, 1 constellation | n=4 q=3, gens 0..2, all headers / eager+lazy Byz | hold | 47k / 688k / 517k |
| `MC_multi`, `MC_multi_all` | `Sigil.tla` | §8 across several constellations incl. a rogue one | C=4,D=1,R=1 | hold | 3.7k / 60k |
| `MC_mutant`, `MC_multi_mutant` | `Sigil.tla` | death proof accepted with no proof / from any constellation | — | **violated (expected)** | — |
| `MC_proofs_witness`, `MC_proofs_witness2` | `MC_proofs.tla` | non-vacuity: the proof's own spec reaches completions and releases | n=4, 2 sigils, 3 tids, gens 0..1 | **violated (expected)** | — |
| `MC_proofs` *(opt-in, ≈5 min)* | `MC_proofs.tla` | the proved invariant and §8 hold on all reachable states of a concrete instance; every `ASSUME` is evaluated | same | hold | **774,144** |
| `MC_rot` | `MC_rot.tla` | **charter rotation**: Safety, cross-version Lemma 1 (`OneSealAcrossVersions`) and honest non-equivocation across FREEZE/ADOPT, with the *fixed* ADOPT | 2 versions of C (n=4 q=3 each), sigils s,x, gens 0..1, eager Byz | hold | 44,746 (depth 19) |
| `MC_rot_mutant` | `MC_rot.tla` | the **old** ADOPT (before the Bug 1 fix) | same | **violated (expected)** — reproduces the double-spend of §4, Bug 1 | ~4k (depth 10) |
| `MC_rot_sibling` | `MC_rot.tla` | the **implemented** ADOPT (`AdoptMode = "sibling"`, SPEC §5.4 / `witness.py`): same-generation siblings make the sigil contested; contested release | same | hold | 77,392 |
| `MC_rot_sibling4` | `MC_rot.tla` | as above, plus `Tg = {(s,1)}` (recovery spend at gen 1) | same + Tg | hold | 172,997 |
| `MC_rot_sibling_v1_mutant` | `MC_rot.tla` | the first sibling rule (`AdoptMode = "sibling_v1"`) on an instance where a sealed generation lies above a lone binding | Ty, Tb, Tu, Tg | **violated (expected)**, Bugs 3/4 | — |
| `MC_rot_sibling_top` | `MC_rot.tla` | the implemented rule (top of the evidence) on the same instance | Ty, Tb, Tu, Tg | opt-in (`SIGIL_TLC_EXTRA`): the state space exceeds the CI budget; `MC_rotp_cex` checks this instance in the proved spec, and `SigilRotProofs.tla` proves the rule for every instance | — |
| `MC_rot_sibling_witness`, `…_witness2`, `…_witness3` | `MC_rot.tla` | non-vacuity: Tg completes after rotation; a contested record is released; a contested record is settled by a seal where the seal is needed (`ResolveLone` does not apply; with the seal branch removed the probe holds over all 34,023 states) | same + Tg | **violated (expected)** | — |
| `MC_ckpt` | `MC_ckpt.tla` (on `SigilRotProofs` via `MC_rotp`) | **compaction** (SPEC §5.7): settlement on completion certificates, an adversarial driver choosing any checkpoint set per charter, the signer rules at FREEZE, checkpointed sigils left out of snapshots and adopted from the set; Safety, cross-version Lemma 1, sound death proofs, honest non-equivocation, `CkSound`, `StatusSound` (what STATUS reports for a settled or checkpointed record is a real complete binding) and `SettledHeld` (SETTLE never changes a binding) | 3 versions (v0 n=4 q=3 with eager Byz, v1 and v2 n=1), sigil s, Ta={(s,0)}, Tg={(s,1)}, gens 0..1 | hold | 3,808 (depth 19) |
| `MC_ckpt_reuse` | `MC_ckpt.tla` | as `MC_ckpt`, with h1's key re-used in all three versions (it adopts with its own earlier votes) | v0 = {h1,h2,h3,z}, v1 = v2 = {h1} | hold | 5,666 (depth 17) |
| `MC_ckpt_ks` *(opt-in)*, `MC_ckpt_sib` *(opt-in)* | `MC_ckpt.tla` | as `MC_ckpt`, on the kill-switch instance (Tb={(s,0),(x,0)}, Ty={(x,0)}) and on the four-transition rotation instance | sigils s, x | opt-in (`SIGIL_TLC_EXTRA`): more than 1.2 M distinct states after 18 min with no violation, not run to completion | — |
| `MC_ckpt_forget_mutant` | `MC_ckpt.tla` | the adopter **forgets** checkpointed sigils (what "drop consumed records" would do) | as `MC_ckpt` | **violated (expected)**: v1 votes Tg on the consumed sigil, a double spend | 2,089 (depth 10) |
| `MC_ckpt_noextend_mutant` | `MC_ckpt.tla` | no **extension rule**: a member freezes for a charter whose checkpoint drops a sigil it holds checkpointed | as `MC_ckpt` | **violated (expected)**: a double spend across three versions | 4,769 (depth 14) |
| `MC_ckpt_nocheck_mutant` | `MC_ckpt.tla` | members freeze without checking entries against their settled records | as `MC_ckpt` | **violated (expected)**: `CkSound` | depth 6 |
| `MC_ckpt_settleany_mutant` | `MC_ckpt.tla` | the **first SETTLE**: any certificate (forgeable by retired keys) is accepted and overwrites the record (review finding 1) | as `MC_ckpt` | **violated (expected)**: `StatusSound` | depth 4 |
| `MC_ckpt_settlerewind_mutant` | `MC_ckpt.tla` | SETTLE on a complete transition without the binding the record holds (finding 2) | as `MC_ckpt` | **violated (expected)**: `SettledHeld` | depth 5 |
| `MC_ckpt_settleforeign_mutant` | `MC_ckpt.tla` | the record's binding, but a forged foreign seal makes a dead Tb look complete (finding 3) | kill-switch instance | **violated (expected)**: `StatusSound` | depth 4 |
| `MC_ckpt_witness`, `MC_ckpt_witness2` | `MC_ckpt.tla` | non-vacuity: a checkpointed record reaches version 2; and v2 still seals transitions meanwhile | as `MC_ckpt` (+ Ty) | **violated (expected)** | — |
| `MC_expiry` | `SigilExpiry.tla` | **owner-signed expiry** + the wallet unpledge rule: with drifting clocks and arbitrarily delayed requests, once the wallet drops a pledge the tid can never be sealed; **with the late bind of SPEC §5.1 step 4a** (`LateQ` = q votes of evidence) | n=4 q=3, skew 1, `max_skew` 2, time 0..7 | hold | 152,999 (113,030 before the late bind) |
| `MC_expiry_mutant`, `MC_expiry_skew_mutant` | `SigilExpiry.tla` | witness ignores expiry / wallet margin `max_skew < 2·skew` | same | **violated (expected)** | — |
| `MC_expiry_late_mutant` | `SigilExpiry.tla` | late bind on one vote (`LateQ = 1`: a Byzantine vote is evidence) | same | **violated (expected)**: the wallet drops the pledge, the Byzantine member votes, an honest witness binds | — |
| `MC_late`, `MC_late_big`, `MC_late_fplus1` | `SigilLate.tla` (`MC_late.tla`) | **late bind** (SPEC §5.1 step 4a) with the authorisation's life explicit: every `Sigil.tla` invariant (`Safety`, `HonestNoEquivocation`, `OneSealPerGen`, `DeathProofsSound`) plus `ReleasedFree` (a transition released by expiry has no honest holder, ever) and `ReleasedNotSealed`; `_fplus1` shows f+1 votes of evidence is sound as well | n=4 q=3, 1 coin with 3 rival transitions (`MC_late`, `_fplus1`); 2 coins, a two-input transition and a next-generation one (`_big`); eager Byz | hold | 433 / 3,049 / 433 |
| `MC_late_thin_mutant`, `MC_late_noguard_mutant`, `MC_late_anytid_mutant` | `SigilLate.tla` | evidence of one (Byzantine) vote / none / a seal of another transition | same | **violated (expected)**: `ReleasedFree` | — |
| `MC_late_nolate` | `SigilLate.tla` | without late bind (the protocol before) a seal short for a holder that discounts the convicted member, authorisation expired, is **never repaired** (`NotRepaired`) | same, `Convicted = {z1}` | hold | 433 |
| `MC_lrot` | `SigilLateRot.tla` | **late bind with rotation** (§1e): `Inv`, the theorems, `ReleasedFreeThere`, `ReleasedNotSealedUpTo`, `ReleasedVoteRevived`, `SealInherited` | v0 = v1 = {h1,h2,h3,z} (a new version of the same keys), Ta/Tb at (s,0) | hold | 19,390 |
| `MC_lrot_older` | `SigilLateRot.tla` | evidence widened to the member's own **or an older** version (not a mutant) | as `MC_lrot` | hold | 19,390 |
| `MC_lrot_succ` | `SigilLateRot.tla` | late bind with a **succession** (mirror before vote, fence, ADOPT from mirrors) | v0 = {h1,h2,h3,z} names committee {k1}; k1 alone is v1 | hold | 19,612 |
| `MC_lrot_forge` *(opt-in)* | `SigilLateRot.tla` | as `MC_lrot` plus a Byzantine signer's forged bind entry in ADOPT evidence (revival) | as `MC_lrot` | hold (without `Inv`) | 93,208 |
| `MC_lrot_promote` *(opt-in)* | `SigilLateRot.tla` | late bind at a **promoted standby member** | v1 = {h1,h2,k1,z}, k1 stood by for v0 | hold (without `Inv`; about 13 min) | 502,024 |
| `MC_lrot_{thin,noguard,anytid,newer,stale}_mutant` | `SigilLateRot.tla` | evidence of *f* votes / none / another transition / a **newer** version's seal / record moved past *g* | as above | **violated (expected)** | — |
| `MC_lrot_witness_{late,rotation,standby,release,revived}` | `SigilLateRot.tla` | probes: a late bind happens; after a rotation; at a promoted standby; a release then a new version; a released transition revived, sealed and late bound (`_revived` opt-in) | as above | **violated (expected: reachable)** | — |
| `MC_lrot_replay` | `SigilLateRot.tla` | late bind **off**: a released transition is never mirrored by its version's committee and never sealed by any version (§1e) | as `MC_lrot_succ` | hold | 19,612 |
| `MC_lrot_mirror_mutant`, `MC_lrot_mirror_thin_mutant` | `SigilLateRot.tla` | MIRROR without the expiry check / taking *f* votes as evidence | as `MC_lrot_succ` | **violated (expected)** | — |
| `MC_lrot_witness_rival` | `SigilLateRot.tla` | probe: a successor holds, contested, a sealed transition and a rival that standby members alone held (the holder that lost its pledge, SPEC §4 rule 6) | as `MC_lrot_witness_standby` | **violated (expected: reachable)** | — |
| `MC_lrot_witness_expired`, `_mirror` | `SigilLateRot.tla` | probes: a successor votes an expired, mirrored binding; a standby member takes a missed binding on the seal | as `MC_lrot_succ`; a committee of four, one transition | **violated (expected: reachable)** | — |
| `MC_lrotp`, `MC_lrotp_succ` | `MC_lrotp.tla` (the proved `SigilLateRotAll.tla`) | the restricted late-bind machine, **three versions**, a late-entering standby member: `Inv`, `RI`, `RI2`, `Aux`, `ReleasedNoHonestVote`, `ReleasedNeverSealed`, `ReleasedNeverComplete` | v0 = {h1,h2,h3,z}, v1 = {h4} with committee {k1}, v2 = {k1}; `_succ`: v0 names {k1}, v1 = {k1}, v2 = {h4}; one coin, one transition | hold | 1,496; 1,372 |
| `MC_lrotp_2t` *(opt-in)* | `MC_lrotp.tla` | as `MC_lrotp` with two rival transitions at one input | as `MC_lrotp` | hold | 65,304 |
| `MC_lrotp_{standby,gate,forge}_mutant` | `MC_lrotp.tla` | a late standby member takes any quorum's snapshots / a member mirrors before standby / a Byzantine signer adds the released binding | as `MC_lrotp` | **violated (expected)**: `ReleasedNeverSealed` | — |
| `MC_lrotp_code`, `MC_lrotp_code_mutant` | `MC_lrotp.tla` | the code's machine `LSpec3`: any quorum's snapshots at STANDBY, a release only once the committee stands by / without that wait | as `MC_lrotp` | hold / **violated (expected)** | 1,460; — |
| `MC_lrotp_witness_{late_standby,v2_after_release_in_v1,v1_after_release_in_v0}` | `MC_lrotpw.tla` | probes: a committee member enters standby after the release; version 2 adopted after a release in version 1; version 1 after one in version 0 | as `MC_lrotp` | **violated (expected: reachable)** | — |
| `MC_lrotp_cert`, `_cert_succ` | `MC_lrotp.tla` | release certificates, `LSpec4`: a Byzantine signer adds any binding, the certificates strip the released ones (one handover) | `Inv`, `RI`, `RI2`, `Aux`, `EI`, `CI`, the three release theorems | hold | 11,008 (30,976) |
| `MC_lrotp_cert_{strip,carry}_mutant` | `MC_lrotp.tla` | the adopter keeps what a certificate names / handovers drop certificates | `ReleasedNeverSealed` | **violated (expected)** | — |
| `MC_lrotc`, `_succ`, `_3v` | `MC_lrotc.tla` | **a holder with no release rule** (§1e): stored certificates, `StoredNeverSealed`, `StoredNoHonestVote`, `CertNoMemberHolds`, `CertNoStandbyHolds` (not the first), `VoidedNeverVoted` (not `_3v`), `VoidedNeverSealed`, `VoidedNeverWithSeal`, `Safety` | rotation v0 = {h1,h2,h3,z} → {h4}; `_succ`: v0 = {h1} with committee {k1,k2,k3,z}; `_3v`: three versions | hold | 296; 1,694; 5,592 |
| `MC_lrotc_honest` | `MC_lrotc.tla` | as `_succ` with a quorum of the committee signing and the wallet's committee rule: the same invariants | as `_succ` | hold | 3,034 |
| `MC_lrotc_forged` | `MC_lrotc.tla` | unverified certificates, seals still win: `VoidedNeverWithSeal`, `Safety` | as `MC_lrotc` | hold | 338 |
| `MC_lrotc_{unstored,somestore,nostandbystore,live,partial,standbyquorum,forged,noseal}_mutant` | `MC_lrotc.tla` | signed only / stored at one member / standby signers need not store / no expiry check / a quorum of members signs / a quorum of the committee signs / certificates unverified / a certificate beats a seal | as above | **violated (expected)** | — |
| `MC_lrotd`, `_late_store`, `_partial` | `MC_lrotd.tla` | certificates with a late adopter, three versions, partial or late store (§1e) | v0 = {a,b,c,z}, v1 = {d,e,g,z}, v2 = {k} | hold | 1,857; 63; 128 |
| `MC_lrotd_{oldrule,oldrule_late_store,oldrule_partial,stopgap,noveto,nocarry,somefinal}_mutant`, `_witness_{attack,spent}` | `MC_lrotd.tla` | the previous rule / no drop and no veto / no veto / certificates not carried / one stored copy drops; probes | as above | **violated (expected)** | — |
| `MC_lrotc_witness_{voided,late_store}` | `MC_lrotc.tla` | a handover removes a binding; a late-stored certificate drops an already voted binding | as above | **violated (expected: reachable)** | — |
| `MC_lrote`, `_witness` | `MC_lrote.tla` | late adopters and a successor committee over a multi-member v1 (SPEC §5.8) | v0, v1 n=4, committee at v1 of one honest key and z, v2 n=1 | hold / reached | 11,678 |
| `MC_lrotf`, `_pre`, `_pre2` | `MC_lrotf.tla` | one old member in v1 and in v2 (`_pre2`: P1 with two in v2) | three versions n=4, f=1 | hold | 84,091 / 74,647 / 35,829 |
| `MC_lrotf_{old2,pre2}_mutant`, `_witness` | `MC_lrotf.tla` | two (f+1) old members in v2 | as above | **violated (expected)** | n/a |
| `MC_lrotg`, `_witness` | `MC_lrotg.tla` | the stuck coin and signing again (safety and liveness) | v0, v1 n=4 | hold / reached | 8,330 |
| `MC_lrotm`, `_nocert`, `_witness`, `_witness_spend` | `MC_lrotm.tla` | a dead two-input transition, adopters able to verify (`_nocert`: unable, no certificate) | v0 n=4, v1, v2, v3 n=1, committee n=1 | hold / reached | 9,984 (`MC_lrotm`) |
| `MC_lrotm_blind`, `_blind_standby`, `_old` | `MC_lrotm.tla` | adopters or committee members that cannot verify the death proof; one member of v1 without the history rule | as above | hold | 4,232; 9,984; 12,348 |
| `MC_lrotm_anyhistory_mutant`, `_anyhistory_standby_mutant` | `MC_lrotm.tla` | a member signs whatever its log held (the rule before) | as above | **violated (expected)** | n/a |
| `MC_lroth`, `_atmost`, `_reuse`, `_deeper`, `_old1`; `_anyversion_mutant`, `_guided_mutant`, `_old2_mutant`, `_witness_kept`, `_witness_drop` | `MC_lroth.tla` | a certificate of a later version than an adopter's (§1e) | v0 n=4, v1 n=1 or 4, committee n=1, v2 n=1 | hold / **violated (expected)** | 85,728 (`MC_lroth`) |
| `MC_certh_block`, `_anyversion_mutant`, `_witness` | `MC_certh_block.tla` | `SigilCertBlock.tla` on two ids, certificates of v1 and v2; drops of any version; probe | v0 n=4, v1, v2 n=1, committee n=1 | hold / **violated (expected)** | 3,030; — |
| `MC_certh`, `_nohistory_mutant`, `_witness`, `_witness_sealed` | `MC_certh.tla` | `SigilCertHistory.tla` on one id; without the history condition; probes | v0, v1, v2 n=1, committee n=1 at v1 | hold / **violated (expected)** | 55,216; — |
| `MC_late_witness`, `MC_late_witness_stuck` | `SigilLate.tla` | probes: with the rule the stuck state is escapable (`NotRepaired` violated); the stuck state is reachable at all (`NotStuck` violated) | same | **violated (expected)** | — |
| `MC_deep` | `SigilDeep.tla` | **deep confirmation** (SPEC §9): `f+1` current-charter confirmations ⇒ the binding is real, against a retired-key forgery; and the true binding is always confirmable | current n=4 f=1, threshold 2 | hold | 4 |
| `MC_deep_mutant` | `SigilDeep.tla` | threshold `f` instead of `f+1` | same | **violated (expected)** | — |
| `MC_wallet` | `SigilWallet.tla` | **the wallet state machine** composed with the witness protocol, with the proposed wallet fixes (§4b): (a) `NoSelfEquiv`, (b) `UnpledgeSound`/`AbortSound`, (c) `PaidIsComplete`/`HeldIsTracked`, (d) `OneComplete`, under delayed requests, seal failures, wallet crashes/restarts, a swap counter-party and a Byzantine witness | n=4 q=3 (1 Byz), 3 tids (1 swap), gens 0..1, TTL 2, time 0..5 + FOREVER | hold | 16,784 |
| `MC_wallet_live` | `SigilWallet.tla` | recovery liveness: a pledged tid that is provably dead is eventually abandoned (`WF` on Tick, Unpledge, Abort; no symmetry) | same, no crashes | hold | 53,456 |
| `MC_wallet_code` | `SigilWallet.tla` | the **current** code (payments only, as in the CLI; header dropped after a failed seal; abort needs a release quorum; `cmd_pay` save points): safety (a)(b)(c-paid)(d) | same, no swaps | hold | 2,203 |
| `MC_wallet_big` *(opt-in, ≈5 min)* | `SigilWallet.tla` | as `MC_wallet` | 4 tids (2 swaps), gens 0..2, time 0..6 | hold | 1,307,022 |
| `MC_wallet_gen_mutant` | `SigilWallet.tla` | **current** `authorise` (no generation check): reproduces wallet bug W4 | as `MC_wallet` | **violated (expected)** | — |
| `MC_wallet_pending_mutant` | `SigilWallet.tla` | **current** failed-seal handling (header forgotten): bug W6 | as `MC_wallet` | **violated (expected)** | — |
| `MC_wallet_abort_mutant` | `SigilWallet.tla` | **current** `abort` (needs a quorum of releases): bug W8, liveness | as `MC_wallet_live` | **violated (expected)** | — |
| `MC_wallet_crash_mutant` | `SigilWallet.tla` | library `Wallet.pay` (no save between authorise and the first request): bug W7 | as `MC_wallet` | **violated (expected)** | — |
| `MC_wallet_expiry_mutant`, `…_status_mutant`, `…_noproof_mutant` | `SigilWallet.tla` | unpledge without expiry / trusting one member's STATUS / abort without a death proof | as `MC_wallet` | **violated (expected)** | — |
| `MC_wallet_guard_silent_mutant` | `SigilWallet.tla` | **item "f reports plus one silent member"**: the silent members are not counted (`SilentFree`); with a stale record of a sealed transition (2 honest voters, one reporting, one silent) the wallet signs over a sealed one (`GuardSound`): the block is inherent, a silent member may be the honest holder | as `MC_wallet_guard` | **violated (expected)** | — |
| `MC_wallet_witness`, `…_witness2` | `SigilWallet.tla` | non-vacuity: a payment completes after an abort / after an expired pledge is dropped | as `MC_wallet` | **violated (expected)** | — |
| `MC_wallet_guard` | `SigilWallet.tla` | **rule 3a** (`Wallet._bound_elsewhere` with the release record), library saves (a crash loses the pledge), no swaps: `GuardSound` (no signing after an answering honest member showed a transition that holds a seal), `GuardNoLive` (nor one the wallet has not released), `OneComplete`; the adversary picks up to *f* silent members and which Byzantine members answer | n=4 q=3 (1 Byz), 3 tids, gens 0..1, TTL 2, time 0..5 + FOREVER | hold | 113,482 |
| `MC_wallet_guard_cli` | `SigilWallet.tla` | as above with the CLI's save points, plus `NoSelfEquiv`, `UnpledgeSound`, `AbortSound` | as `MC_wallet_guard` | hold | 1,141 |
| `MC_wallet_guard_swap` | `SigilWallet.tla` | as `MC_wallet_guard` with a swap (a counter-party can send a released header again, leaving a stale record after a crash): `GuardSound` and `OneComplete` | 3 tids (1 swap) | hold | 700,071 |
| `MC_wallet_guard_margin_mutant`, `…_norecord_mutant`, `…_nocheck_mutant` | `SigilWallet.tla` | set aside up to *f*+1 reports (`GuardSound`); set aside any transition without a release record (`GuardNoLive`); no check at all, library saves (`GuardSound`) | as `MC_wallet_guard(_swap)` | **violated (expected)** | — |
| `MC_wallet_guard_stale_witness`, `…_pass_witness` | `SigilWallet.tla` | the residual (a stale record after a re-signed swap header: `GuardNoLive` fails, `GuardSound` holds); non-vacuity: the exception is used | as above | **violated (expected)** | — |
| `MC_wallet_evid` | `SigilWallet.tla` | **rule 3b** (STATUS evidence, home evidence-required): the adversary also picks the evidence a Byzantine member attaches (valid only for a transition the wallet really signed, invalid, or none) and honest members that hold a sealed transition as a checkpointed record have none (`CkptOn`): `FabNeverBlocks` (reports of invented transitions alone never stop a signature, every member answering), `GuardSound`, `GuardNoLive`, `OneComplete` | as `MC_wallet_guard` | hold | 113,482 |
| `MC_wallet_evid_transition` | `SigilWallet.tla` | the default posture (evidence read, not required: an evidence-less report blocks): `GuardSound`, `GuardNoLive`, `OneComplete` | as `MC_wallet_guard` | hold | 113,482 |
| `MC_wallet_evid_residual_witness` | `SigilWallet.tla` | **the residual**: without `evidence_required` a Byzantine member claiming "unavailable" for an invented tid blocks the wallet (`FabNeverBlocks` fails) | as `MC_wallet_guard` | **violated (expected)** | — |
| `MC_wallet_evid_noverify_mutant` | `SigilWallet.tla` | the guard ignores evidence validity: an invented tid blocks (`FabNeverBlocks`) | as `MC_wallet_guard` | **violated (expected)** | — |
| `MC_wallet_evid_legacy_mutant`, `…_nocount_mutant` | `SigilWallet.tla` | `evidence_required` while an honest member holds a binding without evidence (a home not yet migrated): a live honest binding is set aside (`GuardNoLive`); evidence-less reports set aside without counting toward the margin, with the sealed transition checkpointed everywhere (`GuardSound`) | as `MC_wallet_guard` | **violated (expected)** | — |
| `MC_wallet_evid_pass_witness` | `SigilWallet.tla` | non-vacuity: with evidence required a report is set aside and the wallet signs | 2 tids | **violated (expected)** | — |
| `MC_walletrot` | `SigilWalletRot.tla` | rule-3 release by a wallet whose view of its home may stay at version 0 while the home rotates (W11, issue #81), with the fixes (version check, more than f frozen, MIRROR expiry): `UnpledgeSound` (no released pledge is sealed at any version), `NoSelfEquiv`, `OneSealed` | each version n=4 q=3 (1 Byz), fresh keys at v1, a 2-member v0 committee, 2 tids, TTL 2, time 0..4 + FOREVER | hold | 13,178 |
| `MC_walletrot_stale_mutant` | `SigilWalletRot.tla` | rule 3 as before the fix (STATUS from frozen members counts): reproduces W11 | as `MC_walletrot` | **violated (expected)** | — |
| `MC_walletrot_mirror_mutant` | `SigilWalletRot.tla` | MIRROR storing an expired authorisation: a late MIRROR after a clean sweep is inherited at the rotation (W11, review) | as `MC_walletrot` | **violated (expected)** | — |
| `MC_walletrot_witness`, `…_witness2` | `SigilWalletRot.tla` | non-vacuity: the fixed wallet still releases a dead pledge after learning v1 / on its v0 view | as `MC_walletrot` | **violated (expected)** | — |

What the rotation model covers (SPEC §5.4): FREEZE then ADOPT over two charter
versions with evidence logs (bind/release entries), the **contested** state,
**own-vote abstention** semantics, a **re-used** (Byzantine) key, **unfrozen**
ex-members (generation jumps), and **cross-version seals** (holders accept a
seal from any version, §6.4). Byzantine votes are *eager* — every vote the
Byzantine key could sign exists from the start — which is the standard sound
over-approximation (the `Spend` guard never reads votes; `Release` and `Sealed`
are monotone in votes), and it also keeps the state space tractable. The
adversarial *forged-snapshot* dimension of rotation (a lying predecessor
handing new members fabricated logs) is exercised by the pre-existing Python
explorer `tests/test_model_check_extended.py`, not re-modelled here.

What the compaction model covers (`formal/MC_ckpt.tla`, SPEC §5.7,
docs/COMPACTION.md). It reuses the proved rotation spec's actions (Spend,
Release, the contested release and W9 seal settlement, the lone and contested
ADOPT rules, own votes) and adds: `Settle` (a record is settled only on a
completion certificate, and a settled record takes no further step), `Charter`
(the driver fixes each version's checkpoint set, any set of input entries),
`CFreeze` (the signer rules, the snapshot without the checkpointed sigils) and
`CAdopt` (checkpoint entries become settled records with no log; snapshot
entries for them, including what a Byzantine freezer adds, are ignored). Three
versions are needed for the extension rule: a sigil checkpointed by v1 must
still be covered when v1's members (whose records of it have no log) freeze for
v2. `Settle` writes the certificate's binding into the record, as the first
implementation did, and certificates are forgeable (retired keys sign anything):
the implemented rule only accepts a record that already holds exactly that
binding, with a transition that is really complete. The first version of this
model guarded Settle with `Complete(t)` alone and checked only vote properties,
so it could not see the review's findings 1–3 (rebinding, rewinding, and freezing
an honest input with a forged foreign seal), none of which creates a second vote;
`StatusSound` and `SettledHeld` and the three settle mutants close that gap.
Re-used keys are covered by `MC_ckpt_reuse`. **Not modelled:** succession
(standby members carry the checkpoint set and apply the extension rule at
SUCCEED; a dead-man successor carries exactly the set) and the witness's
registry being stale for a foreign home (SPEC §5.7's residual assumption).

**Refinement argument (why the TLAPS theorems carry over).** Map a run of the
protocol with settlement and checkpoints to a run of the uncompacted rotation and
succession specs (`SigilRotProofs.tla`, `SigilSuccProofs.tla`) with the same
witnesses, votes and charter chain, in which every log is kept in full. (1) A
settled or checkpointed record creates no vote and takes no release: the abstract
witness declines the same requests, which those specs allow at every step
(declining is abstention). (2) For a sigil outside every checkpoint so far, the
concrete records, logs and snapshots equal the abstract ones, by induction over
versions: by the extension rule (enforced by every honest signer, and a quorum of
signers contains one), a sigil outside `S_{v+1}` was outside `S_v`, so its
evidence was handed over in full at every earlier rotation or succession, and
FREEZE omits only sigils in the next set. (3) For a sigil inside `S_{v+1}` the
concrete adopter holds a checkpointed record, which takes no step, while the
abstract adopter holds whatever the full evidence gives and declines everything
on that sigil. Hence the concrete vote set is a subset of an abstract run's vote
set at every point. Safety, `OneSealAcrossVersions`, `DeathProofsSound` and
`HonestNoEquiv` are properties of the vote set alone (seals and death proofs are
defined from votes), so they hold for every compacted run. This is a paper
argument, not a TLAPS proof; TLC checks the compacted spec directly on the
instances above, and the two double-spend mutants show that steps (2) and (3)
are where the argument needs the extension rule and the checkpoint set. The
argument covers the vote properties only: deep confirmation (SPEC §9) reads what
current members report in STATUS, which is not a property of the vote set; for
that, `StatusSound` and `SettledHeld` are checked by TLC on the instances above,
and nothing is proved for succession.

What the wallet model covers (`formal/SigilWallet.tla`, SPEC §4, §5.1–5.2):
one parcel of an honest wallet whose home has 3 honest witnesses and 1
Byzantine one (votes for anything, always answers STATUS "unbound", claims
every release). Every authorisation the wallet ever signed stays deliverable
to any honest witness at any later time; honest witnesses newly bind only
before `expires`; anybody may release with a death proof. The wallet actions
mirror `Wallet.authorise`, a failing seal round, `finalise`,
`unpledge_if_unbound`, `abort` and a crash that restores the last
`wallet_store` save. A swap's counter-party writes the header (it may name any
generation for our sigil) and seals or kills its own leg at will. Flags select
the current code or the proposed fixes, so each wallet bug is a mutant that
TLC must reproduce. Abstractions: one global clock (the skew arithmetic is
`SigilExpiry.tla`'s job), one parcel, the counter-party's input as a
three-valued flag, no rotation, idealised cryptography, and the wallet's
honest construction of headers it builds itself. After `MAXT` the clock jumps
to `FOREVER` (later than every expiry, no new signatures), so liveness
counterexamples are not artefacts of the time bound.

TLC checks are **bounded**: they establish safety only up to the stated sizes.
The unbounded guarantees are the TLAPS proofs (§1, and §1b and §1c for rotation and succession).

---

## 3. Code-to-model conformance (the real Python witness)

`tests/test_conformance.py` closes the gap between the abstract model and the
executable `sigil.witness.Witness`. It drives the **real** witness under
randomised adversarial schedules (equivocating owner, a Byzantine witness,
well-formed and malformed spends, releases with assembled death proofs, status
queries) and, after **every step**, checks that the witness's state and the
votes it emits are allowed by the abstract model of `SigilProofs.tla`.

**Refinement mapping** (documented in the test):

```
abstract gen[w][s]    ←  w.records[s].gen          (0 when absent)
abstract bound[w][s]  ←  w.records[s].tid           (NoTid ← None)
abstract votes        ←  every (constellation, witness, sigil, gen, tid) in w.records[s].votes
```

Checked after each step: the abstract `Spend` precondition (an honest witness
emits a vote for `(s,g,t)` only when, just before, `g = gen` and `tid ∈ {⊥,t}`,
or `g > gen` and `tid = ⊥`); `HonestNoEquiv`; `VoteBelowGen`; `BoundVote`;
generation monotonicity; that malformed requests are refused without mutating
state or leaking exceptions; and, over the whole network, SPEC §8 (`OneSealPerGen`
and no double consumption). A mutated "amnesiac" witness that forgets its
generation floor is caught, so the checks are not vacuous.

* **Result (no rotation): the real witness conforms.** Default run (40 seeds ×
  60 steps) ≈ 3 s; scales via `SIGIL_CONFORMANCE_SEEDS` / `SIGIL_CONFORMANCE_STEPS`
  (120 × 150 ≈ 25 s) with no violation.
* **With rotation**, conformance against the single-version model does not apply;
  `RotationRegressionTests` covers the two rotation bugs of §4.

This links the verified model to the code for the single-version witness. It
does **not** verify the server, witness persistence, or the Rust witness.

## 3b. Wallet conformance (the real Python wallet)

`tests/test_wallet_conformance.py` drives the **real** `Wallet` (with
`wallet_store` restarts and `swap.propose_swap`) under randomised adversarial
schedules and checks the `SigilWallet.tla` invariants after every step. The
adversary: a Byzantine witness in the wallet's home (votes anything, lies
"unbound" in STATUS, claims releases); a link to the home that is good, lossy
(requests lost but delivered at a random later step, possibly after expiry;
replies lost; STATUS/RELEASE timeouts) or partitioned; wallet crashes in the
middle of sealing and restarts from disk at the `cmd_pay` save points; clock
jumps; retries of failed transitions; `abort` with death proofs; and a swap
counter-party who cooperates, double-spends her input first, splits her
witnesses or withholds her signature. Mapping: `pledge ← Wallet.pledged`,
`exp ← every expires the wallet signed` (a ghost that survives restarts),
`gen/bound/votes ← honest Witness.records` (+1 forged vote per Byzantine
member).

Checked: `NoSelfEquiv` at every signature (every other tid signed at that
`(s, g)` is already dead, or expired with too few votes to ever seal);
`UnpledgeSound`/`AbortSound` whenever a pledge disappears (dropped, replaced
or lost across a restart) and forever after; `OneComplete` and no double
finalise; `PaidIsComplete`; every **un-pledged** holding is unspent and
verifies from the wallet's own dossier with a fresh validator.

* **Result:** the real wallet satisfies them. Default 12 seeds × 40 steps
  (≈ 4 s: 50 transitions signed, 33 finalised, 17 failed seals, 8 pledges
  dropped, 53 restarts); 80 × 80 (`SIGIL_WALLET_SEEDS`/`SIGIL_WALLET_STEPS`,
  ≈ 70 s): 460 signed, 292 finalised, 168 failed seals, 56 drops, 14
  legitimate re-pledges of one `(s, g)`, 640 restarts, no violation.
* **Mutation tests:** a wallet that drops unexpired pledges, and one whose
  `authorise` forgets earlier pledges, are both caught.
* **Restrictions** (each is a known bug with its own test, §4b): the
  harness does not assert `HeldIsTracked`/`RecoveryLive` (W6, W8), does not
  re-authorise a stale-generation header (W4 — the run found this path
  itself), and does not attack with crafted headers, poisoned dossiers or
  rogue constellations (W1–W5, tested directly).

---

## 4. Bugs found

Both are **fixed** in `sigil/witness.py`, and `tests/test_conformance.py`
(class `RotationRegressionTests`) now holds them as regression tests: each
fails against the old code and passes with the fix. The ADOPT test also covers
the dual scenario below, and fails against the naive one-line patch.

### Bug 1 — ADOPT re-opens a consumed generation (safety: double-spend)

`sigil/witness.py :: Witness.adopt`. When the owner equivocates at one
generation and the **sealed** sibling is later proven dead while an **unsealed**
sibling stays "alive", ADOPT re-binds the unsealed sibling after rotation and
the new charter seals it — a **second seal for one `(sigil, gen)`** and a double
consumption. Reproduced against the real code (all witnesses honest; only the
owner misbehaves; standard `Network.rotate`) and, at the model level, by
`formal/MC_rot_mutant.cfg`.

This is **not a shallow logic slip**: ADOPT decides from `(binds, dead)` — the
set of bindings made and the set of tids proven dead. Two scenarios produce the
**identical** `binds = {(0,Tb),(0,Ta)}, dead = {Tb}` but require **opposite**
safe outcomes:

* *Tb sealed, Ta unsealed, Tb dead* → gen 0 already yielded a seal (Tb) that is
  now dead; it must be **closed**, Ta must not be resurrected. (The double-spend.)
* *Ta sealed, Tb unsealed, Tb dead* → the live seal at gen 0 is Ta; it must be
  **kept**. (`scratchpad` repro `repro_dual.py`; the real code is correct here.)

Since the inputs are identical but the correct outputs differ, **no function of
`(binds, dead)` can be correct** — ADOPT is information-insufficient. A naïve
"drop alive bindings below the floor" patch is therefore wrong (it breaks the
second scenario; `MC_rot` found this).

**Implemented fix.** ADOPT inherits a lone alive binding only if no other tid
was bound at its generation. Otherwise the sigil becomes **contested** with the
alive bindings as candidates, and RELEASE removes each candidate once it is
proven dead (SPEC §5.2, §5.4). This needs no seals in the evidence. A sealed
binding is always in the evidence (quorum intersection), so with siblings at its
generation the new charter never votes there: it waits until every live
candidate is dead. In both scenarios above this is safe: in the first, Tb's seal
proves Ta dead and the owner recovers at generation 1; in the second, nothing
proves Ta dead and s stays consumed by Ta. The cost is liveness for an owner who
equivocated: an unsealed sibling that can never be proven dead keeps the sigil
contested. `formal/MC_rot_sibling*.cfg` checks the rule (`AdoptMode =
"sibling"`); the idealised seal-aware ADOPT below is kept as `MC_rot.cfg`.

**Idealised alternative (verified safe in the model).** ADOPT could key off the **seals**
that formed in the old version, not the raw bindings: the record for `(s,g)` is
whatever tid a quorum *sealed* there (SPEC §8 Lemma 1 ⇒ at most one), advanced
if that tid is dead; an unsealed bind is a mere attempt and is ignored. This
requires FREEZE evidence to carry the seals (or `q` votes per sealed
`(sigil, gen)`), which the current evidence log does not. With this
"seal-aware" ADOPT, `formal/MC_rot.cfg` holds exhaustively (44,746 states);
with the current ADOPT, `MC_rot_mutant.cfg` finds the double-spend. The SPEC §8
"Rotation" paragraph has the matching gap: it argues that *sealed* bindings
carry over, but not what happens to an *unsealed* sibling of a sealed-then-dead
binding at the same generation.

### Bug 2 — FREEZE signs multiple conflicting successor charters (charter fork)

`sigil/witness.py :: Witness.freeze`. A frozen witness will sign **any number**
of different successor charters: it checks only `next_charter.prev` and the
`frozen` flag, never that it already committed to a different successor. So
every honest witness can be made to sign two version-(v+1) charters with
disjoint membership, each reaching a quorum of v and each passing
`charter.verify_chain` — a **charter fork**. A victim that adopts the attacker's
fork has its "current charter" — the one SPEC §9 deep confirmation trusts —
populated with attacker keys, which defeats deep confirmation (an honest witness
was tricked into certifying the attacker's successor). SPEC §3.7 ("v+1 MUST be
signed by a quorum of v") and the whitepaper ("a quorum signs *the* new
charter") both intend a single successor.

**Fixed.** FREEZE binds to one successor: it persists the frozen successor's
`charter_hash` and refuses a later `freeze` of a different `next_charter`
(the same one is signed again). Stores written before the fix hold `true`, so
their successor is unknown and any second freeze is refused. *(Confidence: the double-signing is certainly unintended;
end-to-end exploitation additionally needs the victim to adopt the attacker's
fork, which `verify_chain` currently accepts.)*

### Bugs 3 and 4 — ADOPT re-opened higher generations (found by the unbounded proof)

Found while proving rotation safety for unbounded versions
(`formal/SigilRotProofs.tla`, work in progress), and fixed. Both come from the
first version of the Bug 1 fix, which inherited a lone live binding `(g, t)`
whenever nothing else was bound **at** `g`, and forgot that the evidence, or the
adopter's own votes, already reached a **higher** generation. A later release
then moved the record to `g + 1` only.

* **Bug 3 (double spend).** `Tu` is sealed at `(s, 1)` and later released
  (another input of it is consumed), while `Tb` stays bound at `(s, 0)`. ADOPT
  inherited `Tb` at 0; once `Tb` died, the new charter sealed a second
  transition at `(s, 1)`.
* **Bug 4 (an honest re-used key framed).** A key that voted at `(s, 1)` and
  missed the FREEZE inherited a lone binding at 0, and after its release voted
  a different transition at `(s, 1)`: a valid SPEC §3.8 equivocation proof
  against an honest witness.

**Fixed** (SPEC §5.4, Python and Rust): a lone live binding is inherited only on
top of the evidence (every other binding below `g`, or at most `g` with a valid
seal for it) and when the key's own votes are at most `g`; otherwise the record
is contested, and the contested release moves past every candidate and the
key's own votes. A seal settles a contested record only under the same vote
condition. Reproduced in `tests/test_conformance.py` `RotationOpenBugTests`
(now regression tests), in the golden vectors (`rotation_top`, replayed by the
Rust witness), and at the model level by `formal/MC_rot_sibling_v1_mutant.cfg`
(the first rule, violated); `MC_rot_sibling_top.cfg` checks the fixed rule on
that instance. The bounded configs missed it because their instances had one
transition per higher generation and no re-used honest key.

### Not a bug, now covered

The seal-field override reported by the Rust golden-vector work
(`votes_of_seal` let an entry override the seal's own fields) was fixed upstream
in commit `f14a533` and merged into this branch; the TLAPS proof and all TLC
models assume the fixed semantics (a vote is counted only under the seal's own
`(constellation, version, sigil, gen, tid)`).

---

## 4b. Wallet bugs found (all fixed)

All eleven are fixed in `sigil/wallet.py`, `sigil/wallet_store.py`,
`sigil/validate.py` (`Dossier.merge`), `sigil/cli.py` and, for W9,
`sigil/witness.py`. The twelve reproductions in `tests/test_wallet_findings.py`
were expected failures, each shown to fail by assertion against the old code;
they now run as regression tests. TLA⁺ mutants reproduce W4, W6, W7 and W8 at
the model level, and the fixed design is model-checked (`MC_wallet`,
`MC_wallet_live`). Fixes, in brief:

* **W1, W2.** A wallet's default trust is its home plus the constellations its
  network was configured with (`RemoteNetwork.configured()`: the directory's
  constellations and committees). Before the fix it was every constellation in
  the registry, and `RemoteNetwork` added every chain any witness served. Since
  gossip admits any valid genesis chain, an outsider could plant one on an
  honest witness and have new wallets trust it: one parcel moved there could
  then be "spent" to any number of default wallets (W1b,
  `tests/test_default_trust.py`). A client now learns only the chains of the
  constellations it asks about (`GET /v0/charters/<cid>`). Charters a dossier
  introduces are learned but never trusted unless the owner calls `Wallet.trust`. The policy
  (`trusted`, convicted witnesses) is saved and restored, and a saved policy of
  "trust anything" is refused on load.
* **W3.** `receive` merges only the verified ancestry, and `Dossier.merge`
  never replaces an entry it holds (charters only by extension, never a fork).
* **W3b, W10.** `receive` accepts only addresses the wallet issued (exact
  sigil), and never a second parcel with a sigil it already holds.
* **W4, W5.** `authorise` checks the header commits to the body, that the
  input lists line up, that each own input has its own sigil and current
  generation, and refuses while any live pledge of the sigil names another tid.
* **W6, W7.** Authorised transitions are kept as `pending` (saved with the
  pledge); an `on_pledge` hook saves the wallet before any witness sees an
  authorisation (the CLI uses it). After expiry, `release_expired_pledges`
  drops a pledge that bound nothing, or completes the transition with a fresh
  authorisation of the same tid, or aborts it. `authorise` also refuses when a
  member reports a binding or vote at that generation for a tid it has no
  pledge for (a pledge lost in a crash).
* **W8.** `abort` frees the inputs at `g + 1` as soon as a death proof
  verifies (SPEC §4 rule 2 now says so), releasing every witness still bound.
* **W9.** RELEASE of a CONTESTED record also accepts a valid seal for its one
  remaining candidate and binds to it (SPEC §5.2); the seal is logged so a
  later ADOPT inherits the binding. `deep_confirm` shows such a seal from the
  dossier to any current member that reports the sigil contested. Model-checked
  as `ResolveContested` in `formal/SigilRot.tla` (`MC_rot_sibling*`, with
  non-vacuity config `MC_rot_sibling_witness3`).
* **W12.** RELEASE of a CONTESTED record binds the last candidate left when it is
  the top of the evidence, the wallet presents its death proofs to contested
  records, and a contested STATUS keeps a pledge (issue #85, below).

| # | Severity | Where | Bug | Impact | Test |
|---|---|---|---|---|---|
| W1 | critical | `wallet_store.load` | the trust policy (`trusted`) is not persisted; a reloaded wallet trusts every charter in the registry, and `verify_parcel` adds any chain a dossier carries | counterfeit: one parcel moved to an attacker's one-witness constellation is "spent" to any number of victims | `TrustPolicyTests.test_restarted_wallet_keeps_its_trust_policy` |
| W1b | critical | `Wallet.__init__`, `RemoteNetwork.refresh_charters` | default trust was every constellation in the registry, and the registry learned every chain any witness served, which gossip fills with anyone's genesis chains | as W1, for every wallet created after an outsider gossiped its constellation to one honest witness | `DefaultTrust.test_double_spend_through_a_planted_constellation` |
| W2 | critical | `cli cmd_init` | CLI wallets are created with no trust policy at all | as W1, for every CLI wallet | `TrustPolicyTests.test_cli_wallet_does_not_trust_constellations_named_by_a_payer` |
| W3 | high | `Wallet.receive` → `Dossier.merge` | every entry of a received dossier, verified or not, overwrites the wallet's own transitions and seals | any payer can make the wallet's own coins unprovable: its next payments are consumed but rejected by recipients | `DossierIntegrityTests` |
| W3b | high | `Wallet.receive` | a parcel is accepted if its lock merely *mentions* one of our keys (`any(sig(us), sig(payer))`) | the payer claws the payment back; `balance` counts it | `ReceiveLockTests.test_receive_rejects_a_parcel_the_payer_can_still_spend` |
| W4 | high | `Wallet.authorise` | no check that the header's generation (and sigil) for our input matches the holding; the equivocation guard only covers a pledge at the *same* generation and otherwise overwrites it | a counter-party's header (or the wallet's own stale header after `abort`) makes the wallet sign two tids for one `(s, g)` — SPEC §4 rules 1–2 | `AuthoriseTests.test_authorise_refuses_a_header_at_another_generation`, `MC_wallet_gen_mutant` |
| W5 | high | `Wallet.authorise` / `swap` | no check that `header.body = H(body)` | swap: the counter-party shows a body that pays us and gets our signature on one that does not — paid-without-being-paid (f) | `AuthoriseTests.test_authorise_checks_the_header_commits_to_the_body` |
| W6 | high | `Wallet.transact`, `cli cmd_pay`, `wallet_store` | after `SealFailed` (or a crash mid-seal) the header and body are dropped and never persisted | an input bound at a minority is frozen forever while `balance` shows it; a later-completed payment is lost to both sides | `PendingTransitionTests.test_failed_payment_does_not_freeze_its_input`, `…test_cli_restart_mid_seal_can_finish_the_payment`, `MC_wallet_pending_mutant` |
| W7 | medium | `Wallet.pay`/`transact` (library) | no point to persist the pledge between `authorise` and the first request | a crash, then a restart from the last save, signs a second tid at `(s, g)` | `PendingTransitionTests.test_library_pay_cannot_lose_a_pledge_in_a_crash`, `MC_wallet_crash_mutant` |
| W8 | medium | `Wallet.abort` | drops the pledge only if a quorum *released*; never-bound witnesses do not count, and `unpledge` is then blocked by the released witnesses' vote history | a betrayed swap input bound at fewer than q witnesses is frozen forever (one crash + one silent Byzantine suffice) | `AbortTests`, `MC_wallet_abort_mutant` (liveness) |
| W9 | medium | wallet × witness ADOPT | a pledge legitimately released under SPEC §4 rule 3 plus one Byzantine witness's genuine (expired) bind in its FREEZE evidence makes the sigil CONTESTED after rotation, forever | deep confirmation of the legitimate payment fails forever (or the sigil is frozen if the rotation came first) | `RotationFindings` |
| W10 | low | `Wallet.receive` | two parcels paid to one address share a sigil; both are credited | `balance` overstates; only one is spendable | `ReceiveLockTests.test_two_parcels_on_one_sigil_are_not_both_credited` |
| W11 | high | `Wallet.unpledge_if_unbound` (SPEC §4 rule 3); `Standby.mirror_bind` | a wallet whose registry and directory are a version behind its home asks the members of a version that already handed over; they answer "unbound" from their own records while the successor bound the pledge before it expired. Also (older): a late MIRROR after a clean sweep is inherited by the next version | the wallet releases a pledge a successor quorum voted for, or that a successor later seals, and may sign a second tid at the same generation (rule 1) (issue #81, below) | `tests/test_stale_registry_release.py`, `MC_walletrot_stale_mutant`, `MC_walletrot_mirror_mutant` |
| W12 | medium | witness RELEASE of a CONTESTED record (SPEC §5.2); `Wallet._represent_release`, `unpledge_if_unbound` | a handover that sees an aborted binding at *g* without its release, and the owner's next binding at *g*+1, makes the sigil CONTESTED. The wallet did not present its death proof (it skipped members already at *g*+1), and presenting it left the later binding a lone candidate that could be neither voted nor proven dead. Also: rule 3 read "contested" as "unbound" | the payment stays pending for ever, renewing its authorisation; or, without a committee, the wallet releases a pledge every member still holds as a live candidate (issue #85, below) | `tests/test_contested_recovery.py` |

Also noted: `wallet_store.load` dropped `pledge_ttl` and `max_skew` (now
saved); `finalise` never deletes the pledges of consumed inputs (harmless);
`unpledge_if_unbound` counts answering *witness objects* against the charter
size, so a directory listing one member twice would let it skip a member
(`MC_wallet_status_mutant` shows why every member must answer); and STATUS
answers are unauthenticated, so both rule-3 releases and deep confirmation
are only as strong as the transport.

**W12: a payment contested after a handover (issue #85).** The December 8 chaos
run ended with an ordinary payment pending at generation 1 and all four members
of the succeeded home reporting the sigil contested, with no votes. A coin only
reaches generation 1 when its generation-0 transition A was aborted. If every
member or standby member whose evidence a handover uses missed that release, ADOPT
finds A at 0 and the payment B at 1 both alive and, correctly, does not choose.
Nothing then cleared the record: the wallet held A's death proof but re-presented
it only to members *below* generation 1, and a RELEASE of A left B a lone
candidate, for which no death proof can exist (nothing else is bound there) and no
seal can be made (a contested record never votes). Each settlement pass found B
neither unbound nor dead and re-authorised it, so its expiry moved for ever. The
archive does not name the candidates, so that A and B were these two is an
inference; the state reproduces exactly (`tests/test_contested_recovery.py`,
and over HTTP in `tests/integration/test_succession.py`).

The fix makes the order of evidence irrelevant: after a RELEASE, a last candidate
that is the top of the evidence is bound, which is the record ADOPT makes when it
has the release (`LoneOK`). It is safe for the same reason: every other logged
binding is dead and *below* it, so no generation that may hold a seal is
re-opened, and the own-vote and abstention conditions are ADOPT's. The proved
specs have it as `ResolveLone` in `ResolveContested` (`SigilRotProofs.tla`,
`SigilSuccProofs.tla`, both re-checked); `MC_rotp_lone_mutant` drops the guard
and is caught. The wallet presents all its death proofs of the coin to contested
members, and to the committee again before the next binding is mirrored.
`MC_rotp_lone_sibling_mutant` drops only the strictness at the candidate's own
generation and is caught too.
Rule 3 now counts a contested reply at the pledge's generation or above as a
possible binding (a contested record's generation is never below a candidate's,
so one below it cannot hold the pledge; `SigilWalletRot.tla`, `Clean1`; that model has one generation, so the resolution itself is covered by
the tests, not by it).

A witness upgraded from before this rule may already have released A and hold B as
a lone candidate, which no RELEASE names any more. So the same check runs on every
contested record a witness loads from its store. It cannot touch a record ADOPT
left contested on purpose: with one candidate at *g* alive, ADOPT does that only
for another binding at or above *g*, which is then dead and puts the record's
generation above *g*, or for an own vote above *g*, and both are stored in the
record. The log is unchanged, so FREEZE hands over the same evidence.

*Still stuck:* two live bindings at the *same* generation, neither sealed. An
honest owner gets there only if rule 3 released a pledge a Byzantine member hid
(W9) and the home handed over before the second transition sealed. Also a payment
B that *sealed* before a handover in which every signer missed A's release: B's
seal does not kill A, a candidate at a lower generation, so RELEASE refuses it,
and the payer forgets A's death proof once B is final. Receivers then cannot
deep-confirm B. In a home with a successor committee the payer tells the committee
again before B is mirrored, so for a takeover both that round and the one at the
abort must be lost. Without a committee one outage is enough: a single member that
bound A is down during the abort and the payment, and a rotation follows. No
further witness rule is needed: A's death proof, presented after the handover,
binds B at every member and deep confirmation passes (checked by hand on the
rotation case). The wallet now keeps the proof after B is final (the last 256 spent
sigils) and shows it again before it hands a payment over and when a payee reports a failed
deep confirmation (`Wallet.represent_releases`, `tests/test_represent_releases.py`). What
stays is a payer that is gone or has dropped the proof: the dossier does not carry it.

**W11: release on a stale view of the home (issue #81).** The December 7
nightly chaos run (seed 3, `d85ee10`) reported S6: four distinct honest
version-1 witnesses had voted for `(tid, sigil, gen)`, and the observer held
those votes *before* the wallet started the rule-3 sweep that released the
pledge. Later runs (December 11 seed 60, December 14 seed 39) logged the
sweep itself: the releasing wallet used its **version-0** roster, every member
(and standby member) of that roster answered with no binding or vote, and the
version-1 voters were outside it.

*Root cause.* `unpledge_if_unbound` treated the latest charter in the
wallet's own registry as the home's current charter. A wallet only learns a
new version when its directory and registry are refreshed (the chaos harness
publishes a rotation to one wallet at a time, under that wallet's lock, after
the install; a deferred rotation is published only at the end of the run).
Meanwhile:

1. the home rotates (a quorum of version 0 FREEZEs, version 1 ADOPTs) or is
   taken over (a quorum of the committee fences and signs);
2. before the authorisation expires, someone holding the request delivers it
   to version 1, which binds and votes. The authorisation is a bearer
   instrument. The harness path found in the code is a swap, whose coordinator
   seals *every* input through its own view (`op_swap` → `a.seal`), so a
   coordinator that already received the publication binds the stale
   party's input at version 1 (four distinct version-1 voters, as in the
   alert). The December 7 archive could not be re-read here to confirm which
   operation it was; any relay of the request would do the same;
3. after `expires + skew` the stale wallet sweeps the version-0 members. A
   frozen member still answers STATUS (truthfully, from its own record), and
   after a takeover the old members are not even frozen, only fenced away
   from the committee: none of them saw the version-1 binding, so the sweep
   reads "unbound" and the pledge is released. The wallet may then sign a
   second transition at the same generation, while a version-1 quorum
   already voted for the first. Witness safety still prevents a double spend
   (version 1 refuses the second tid), but the owner breaks SPEC §4 rule 1,
   loses track of the sealed payment and S6 fires.

The expiry condition is not the gap: no witness newly binds after `expires`
anywhere. What the sweep missed are bindings made *before* expiry at a version
it did not ask. `tests/test_stale_registry_release.py` reproduces it
in-process for a rotation, a takeover and the swap path, and over HTTP; on
the old code the wallet then also authorises a second tid at the same
generation while the first is sealed by version 1 (the same tests assert that
this `authorise` is refused). `MC_walletrot_stale_mutant` finds the
same trace (two members freeze, v1 installs and votes, the wallet with a v0
view releases).

*Fix.* STATUS replies now carry the answering process's state: members
`{gen, tid, votes, version, frozen}`, standby members `{bindings, version,
fenced}` (Python and Rust, wire-identical; `vectors.json` regenerated). Rule 3
counts a reply only if it reports exactly the version checked (an integer, and
a boolean flag); a reply of another version, or with only one of the fields or a
malformed one, keeps the pledge (a reply with neither is an older daemon's, for
which the `/v0/info` questions below alone speak, SPEC §5.8). More than *f* distinct member keys reporting `frozen`, or more than
*f*ₖ committee members reporting `fenced`, keep it too, until the wallet learns
the successor. Soundness, without trusting any directory: a binding at v+1
exists only if v+1 was installed before the authorisation expired, so before
the sweep. A rotation is signed by a quorum of v, *n* − *f* distinct keys, of
which at least *n* − 2*f* ≥ *f* + 1 (as *n* ≥ 3*f* + 1) are honest and froze;
a takeover by a quorum of the committee, of which at least *f*ₖ + 1 honest
ones fenced (a rotation of a version with a committee also has its members
freeze). Freezing and fencing are irreversible and persisted, rule 3 already
requires an answer from every member key and every committee member, and an
honest process reports its flag, so more than *f* (*f*ₖ) keys report it. Keys
are counted once: a key the directory lists twice is frozen if any of its
entries says so, and a re-used key whose new process answers reports the new
version, which does not count at all. Up to *f* frozen keys cannot be a
successor's signers: they are left by a rotation that never completed (the
first draft of this fix refused on a single frozen key, which stranded every
pledge of a home after one failed rotation, review finding 2) or claimed by
liars, which could stall a release anyway by not answering.

*How this composes with the other rule-3 checks.* The same release is also
guarded by a `/v0/info` question to every member (`frozen`, `fenced`) and by
release certificates (SPEC §4 rule 3, §5.8; S6 below). For a while these were
stricter than the count: one member that said it was retired kept the pledge,
and a frozen or fenced member signed no certificate, so a rotation that froze at
most *f* members and never completed held releases until somebody completed it.
Now a member that says it is retired blocks only if its STATUS reply had not
said so (a rotation that moved on during the sweep, or an older daemon), and the
counted ones sign their statements without storing the certificate ("A release
while a rotation is incomplete", §1e).

*A late MIRROR (review finding 1; older than #81).* The fix above still
assumed that nothing can be inherited after a clean sweep. That was false for
homes with a committee: MIRROR stored a binding whatever its authorisation's
expiry (SPEC §5.5 "with `now = null`"). Scenario: the request for `T` reaches
nobody; after `E + skew` the wallet sweeps a current, unfrozen, unfenced home
and releases; a delayed or replayed MIRROR of `T` then reaches the standby
members, which store it; a later rotation or takeover hands their mirror logs
to v1, whose members inherit `T` as a lone binding, re-vote it (an existing
binding needs no fresh authorisation) and seal it. Before this round both
`rotate` and `succeed` sealed the released `T`
(`LateMirrorTests`, `MC_walletrot_mirror_mutant`). Fix: MIRROR refuses to
*newly* store a binding once the standby member's clock is past
`unlock.expires` ("authorisation expired"), exactly as SPEND refuses to newly
bind; a binding it already holds is still acknowledged. The skew bound of rule
3 now also covers standby members' clocks.

Why this and not a refusal at ADOPT: inheritance cannot tell when a bind
entry was stored, and a binding stored in time must be inherited however late
the handover is (SPEC §8, the succession argument). Mirror-before-vote stays
intact: a vote is created in the same SPEND call that binds, with acks the
request already carries, so no existing vote depends on a MIRROR that is now
refused; a member that binds before expiry needs acks collected before expiry
(a standby member whose clock runs ahead of the member's can refuse a request
at the edge, which only costs that request, like any refused vote); and a
member re-voting a binding it holds, or inherited at ADOPT, asks its own
version's committee, which holds the binding already (it entered standby with
the same snapshots) and re-acks it. With MIRROR bounded like SPEND, every
honest record and mirror log a later version can inherit was written before
`E`, so before the sweep, and the sweep saw it: rule 3's "no binding"
condition now does mean that `T` can never be sealed.

*Residuals.* Liveness: a wallet that never learns its home's new directory
keeps such pledges until it does (it can still complete or abort them); a
wallet keeps every expired pledge against witnesses too old to send the new
fields (upgrade witnesses first, WIRE.md); a standby member that never entered
standby with the snapshots cannot re-ack an inherited binding after expiry.
The documented rule-3 residual remains: a Byzantine member or standby member
that hides its own binding from STATUS can hand it over as a lone binding
(`SigilWalletRot` takes evidence from honest processes only for that reason).
`authorise`'s lost-pledge check (`_bound_elsewhere`) also asks the known
members only; it is a best-effort crash check, not rule 3.

*Model.* `SigilWalletRot.tla` now also has version 0's committee:
mirror-before-vote, MIRROR of any signed authorisation at any time, the
mirror logs handed to version 1 at the rotation, and rule 3 asking the
committee. `MC_walletrot` (both fixes, at most *F* frozen tolerated) holds;
`MC_walletrot_stale_mutant` (no version check) and `MC_walletrot_mirror_mutant`
(MIRROR without the expiry check: Authorise, expiry, Unpledge, two Freezes,
Mirror, Install, Spend1) find the two bugs. Takeovers and fenced standby
members are covered by the Python tests, not the model.

**What holds (properties (a)–(f)).** With honest header construction:
(a) no self-equivocation and (b) pledges released only when unsealable hold
for the current code under crashes, delays, expiry and a Byzantine witness
(`MC_wallet_code`, conformance); W4 and W7 break (a) under a hostile header
or library use without a save point. (c) Reported payments are complete
(holds); holdings are *not* reliable (W1–W3b, W6, W10). (d) Recovery never
double-spends (holds: `OneComplete`, `AbortSound`), but can fail to recover
(W8). (e) `deep_confirm` requires `f + 1` members of the **current** charter
reporting `(gen, tid)`, as SPEC §9 says (code inspection, `MC_deep`,
`tests/test_deep_confirmation.py`), with the transport and W9 caveats above.
(f) Atomicity holds at the transition level (a transition is valid only if
every input is sealed), but W5 lets a counter-party substitute the body; and
two protocol-level gaps remain (below).

## 4c. Integration tests on real processes (all bugs fixed)

Three suites in `tests/integration/` run the daemons as separate processes
(Rust and Python witnesses and standby members, mixed) and drive them with real
wallets over HTTP. They are not part of the default `unittest discover`; CI's
`integration` job runs all three (with a 180 s soak) as three parallel parts
(`chaos-core`, `chaos-rest`, `e2e`; the split is `tests/ci_parts.py`, and `tests/test_ci_parts.py` fails if a module is in no part or in two), and `chaos.yml` runs a
60-minute seeded chaos run nightly.

* **End-to-end** (`test_*.py`, fixtures `harness.py`): payments, the CLI,
  double spends, gossip, persistence, crash recovery, rotation, succession,
  swaps and admission control, each followed by global end-state invariants.
* **Soak and compatibility** (`test_soak.py`, `test_store_compat.py`,
  `test_wire_compat.py`, `test_daemon_ops.py`): four constellations under
  load with rotations every 60 s and a dead-man takeover mid-run, recording
  memory, file descriptors, store growth and latency (30- and 45-minute runs:
  no leaks, flat witness latency); restarts on SQLite and redb stores, legacy
  store and wallet formats; Rust and Python twins answering the same 470-odd
  wire cases identically for every WIRE.md endpoint; daemon signals and bad
  configurations.
* **Fault injection** (`chaos/`): a fault-injecting proxy in front of every
  process (drops, lost replies, delays past the timeout, duplicates, held
  requests, partitions, SIGKILL before, during and after a request), clock
  skew through an LD_PRELOAD shim, disk-full episodes, Byzantine witnesses
  within *f*, interrupted rotations and successions. Safety invariants are
  checked over every vote seen (no sigil consumed twice, one sealed tid per
  `(sigil, gen)`, no honest equivocation, no vote lost by a restart, no vote
  provably signed between pledge release and renewed authorisation of the same
  transition), plus wallet-level conservation. In about
  2.1 hours of seeded runs (1,660 SIGKILLs, 705,000 proxied requests) there
  was **no safety violation**. Mutated witnesses (Python and Rust: not
  persisting before answering, not checking expiry) and Byzantine faults
  beyond *f* are caught, which shows the invariants are not vacuous.

**Final-head verification (commit 473b4ed, one 4-core machine, one run at a time, `SIGIL_CHAOS_KEEP_FAILED=1`).**

| Group | Runs | Violations | Anomalies | Liveness entries | Other |
|---|---|---|---|---|---|
| plain, seed 3 repeated | 70 | 0 | 0 | `known:swap-unfinishable` 73 entries in 16 runs; `status-sweep-failed` 5 entries in 2 runs | `S6-vote-order-uncertain` 5 entries in 1 run |
| plain, seeds 1 to 50 once | 50 | 0 | 0 | `known:swap-unfinishable` 57 entries in 11 runs | none |
| `--tls`, seeds 1 to 5 | 5 | 0 | 0 | `known:swap-unfinishable` 4 (1 run); `pledge-unsettled` 3 (1 run, seed 4) | none |
| `--stamps`, seeds 1 to 5 | 5 | 0 | 0 | `known:swap-unfinishable` 8 (1 run) | none |
| `--bonds`, seeds 1 to 5 | 5 | 0 | 0 | none | none |
| `--tls --stamps --bonds`, seeds 1 to 10 | 10 | 0 | 0 | `known:swap-unfinishable` 4 (1 run); `bond-unclaimed` 1 (seed 9) | none |
| controls: seed 4 plain; seed 4 `--tls`; seed 9 all modes | 3 | 0 | 0 | seed 9: `bond-unclaimed` again | none |
| seed 9 all modes with the harness fix | 1 | 0 | 0 | none | none |

Plain total: 120 runs, 3,298 SIGKILLs, 5,856 operations, no `S`-class violation. The S6 invariant
(`S6-release-despite-prior-vote`) showed about one hit per 130 plain runs before the fail-closed fix; with none in 120
the chance of that under an unchanged 1-in-130 rate is about 40%, so this **supports but does not establish** that the
rate fell (about 400 clean runs would be needed for 95% confidence). `STAMPS-paid-order-lost` and the 19
`payment-undelivered` of `--bonds` seed 1 did not recur (so no control run of the latter was made). A vote-order
`uncertain` entry (not a violation) appeared once; the evidence in the entry (no vote at any member at the wallet's
sweep, vote first seen after the renewal, one-second clock) is consistent with a legitimate later vote but does not
prove it. Findings: (1) `bond-unclaimed` for seed 9 of the combined mode, 2 of 2 runs, was a **harness gap**: that seed
draws no clock faults, so no shim was loaded and the mode could not warp the auditors' and claimers' clocks past three
claims each signed by one auditor (BOND-4); the shim is now built whenever bonds is on, pinned by
`BondsMode.test_bonds_without_clock_faults_can_still_warp_past_a_blocking_claim`. The fixed rerun passed without needing
a warp. (2) `pledge-unsettled` at `--tls` seed 4 (one of two runs): three pledges of one wallet got no vote from a 5-witness home for over 100 recovery passes after a failed succession and a recovery rotation under rogue certificates; no safety violation. **Root cause: a harness bug** (verified from the code path and the run's own counters: `failed-succession-fenced` 1, `kill-after-succeed` 2, no recovery): two standby members had signed the successor and fenced, fewer than the quorum of three, so the successor never existed and the old home could not collect its acknowledgement quorum; the recovery rotation failed (rogue certificates on the new standby members) and the harness then killed and retired the successor's members, abandoning a successor that SPEC §5.5 says must be completed. The wallet's fail-closed release (a fenced standby member keeps the pledge) was correct. Not a product deadlock: the successor could still be completed. The harness now defers a succession whose standby members signed or cannot be asked, keeps its members, and completes it by cooperative rotation once the faults heal, reporting `succession-unfinished` (a liveness entry) if it cannot; it abandons only when every standby member answered and none is fenced. Reproduced deterministically by `test_chaos.FailedSuccession` (two members really fenced via the daemons; the home cannot seal; after the heal the successor is completed and a payment seals; a mutation test keeps `succession-unfinished` firing). The repeat runs did not reach this state again (the original run's per-process fenced flags were not re-read: its stores are redb files). Product change, text only: `RemoteNetwork.succeed` now says when members signed and fenced and that the same successor must be completed (SPEC §5.5). (3) `status-sweep-failed` (2 of 70 plain seed-3 runs): **harness bug**, two causes. The run that logged "succession gave up: unknown constellation" built its operator client without the verified local chain (`op_rotate` already did), so a partition hiding every home member at the first charter fetch raised `ValueError` (not retried) and left the never-activated successor members running and unretired; reproduced deterministically, it fails on the previous harness. The run with 15 failed attempts retired its successors, but a restart already past its `retired` check (a disk-full episode's `free`) waited for the cluster lock while the operator killed the member and was then granted it: the member was started after its kill and before its retirement (a log shows exactly one extra start of that member, after the others' last; the interleaving is **inferred** from it, and reproduced by `test_retirement_beats_a_racing_restart`, which fails without the fix). Retirement now precedes the kill and `ChaosCluster.restart` refuses a retired process under the lock; the TLS mode's heal no longer restarts retired processes (it could revive them); the final sweep skips retired processes. A member of the published directory that is not active is still reported. Confirmation after the fixes: `--tls` seeds 3 and 4, three runs each, and plain seed 3, 20 runs: 0 violations, 0 anomalies, no `pledge-unsettled`, `status-sweep-failed` or `payment-undelivered`; the only liveness entries are the documented `known:swap-unfinishable` (11 of 26 runs). One run of each of plain seed 3 and `--tls` seed 3 ended its succession without any member signing (abandoned cleanly, nothing swept); no run reached the deferred path, which is covered by the deterministic tests only. Suites: `unittest discover` 917 OK; `discover -s tests/integration -t .` 200
OK, 3 skipped; `tests.integration.chaos.test_chaos` 50 OK, 1 skipped. Everything here is one machine and statistical.

**S6 closed by construction where it can be, and by soak where it cannot (head after bc3c622).**

*Every path that drops, forgets or loses a pledge* (`Wallet.pledged` is only ever shrunk in four places), and what
a witness may already hold then. Deterministic tests in `tests/test_pledge_drop_paths.py` and
`tests/test_pledge_release_currency.py`:

| Path | A witness may already hold a vote? | Verdict |
|---|---|---|
| `unpledge_if_unbound` (called by `release_expired_pledges`, `authorise` for a different tid, `transact`/`refresh`/`unbond`/`pay`/`claim-bond` after a failed seal) | yes, possibly at a version the wallet has not seen | fail-closed: expiry plus skew, the newest charter learned, every current member and standby answered clean, none contested, none retired, registry unchanged; the stale-view, refresh-failure, rotation, succession, contested and liar cases are pinned. **Hole found by reading and fixed:** the pledge was deleted without checking it was still the one judged, so a renewal of the same transition during the sweep (a second thread, a re-entrant call) was deleted with it. `test_a_pledge_renewed_while_the_sweep_runs_is_not_dropped` fails before and passes after |
| `abort` (death proof) | yes, for the dead tid, by design | needs a verified proof (Lemma 2) and a quorum of members free at g + 1; with a proof but a quorum still bound to the rival the pledge stays; with no proof, or a sealed transition, it stays. The same compare-before-delete guard was added |
| `finalise` (the input is spent) | irrelevant: the sigil can never be signed again | pops only the consumed inputs; another coin's pledge is untouched (tested) |
| `wallet_store.load` (older file, legacy two-item pledge, restore) | yes | a restored pledge keeps gating the release, a legacy one (expiry 0) included; only `spent` sigils are dropped. A **stale backup that lacks the pledge** (`cmd_restore`, RESTORE_WARNING) cannot be gated by what it does not know: `authorise` asks the members and refuses once any reachable one shows a binding or vote for another tid (tested), but a vote held only at an unreachable member is invisible, so the wallet can sign a second transition for that coin. Witnesses vote once per generation, so this cannot seal two (S1/S2 hold); it can leave the coin unfinishable. Inherent to restoring an old snapshot, not an S6 release |
| a crash between steps | n/a | after an in-memory release the file still lists the pledge (the safe direction, tested); a failed pledge save raises before any unlock is returned (tested, no vote at any member); `finalise`/`abort` change memory first and are saved by the caller |
| `represent_releases` / `_represent_release` | n/a | they send stored death proofs to witnesses and never write `pledged` (tested); the CLI paths call `unpledge_if_unbound` and nothing else |

*Harness.* The old S6 check used the signed one-second clock with the skew margin and could not order events inside
it, hence `S6-vote-order-uncertain`. Now the fault proxies stamp request arrival and reply end in the same sequence
as the wallets' sweep start, release and renewal (`Observer.mark`, with the monotonic ns kept for logs), and log every
authorisation (`unlock.expires`) and every STATUS answer per witness. A vote first seen after the sweep began is
attributed: the last STATUS read of that witness that did not hold it bounds its creation from below; it is a pass
only if a renewed authorisation (expiry beyond the released one, request arrived after the renewal) reached that
witness in the window, and the vote's signed time is not before the renewal minus the skew; it is a violation if
only the released authorisation could have made it. Where nothing can be attributed (the witness process died
mid-request, no STATUS read after the sweep began) the entry stays `uncertain` and the run directory is kept; it is never a
pass. Mutation tests (`tests/integration/chaos/test_s6_ordering.py`): a vote after release with no renewal, a vote
before the sweep, a renewal that never reached the witness, a vote signed before the renewal existed, a wallet
whose STATUS sweep is blinded on a real cluster, each caught; controls: a legitimate later vote under a renewed
authorisation (also inside one clock second, also first shown by a later STATUS) is neither violation nor
uncertain. Evidence: any `violations` or `uncertain` entry keeps the full run directory regardless of flags,
writes `evidence/ledger.json` (every vote with its sequence numbers, STATUS answers, authorisations, release events)
and the wallets' files, names the directory in the result (`kept_dir`) and on stderr (`SAFETY EVIDENCE KEPT`); tested.

*Soak on this head* (wallet.py changed, so the earlier 120 runs do **not** count): **400 plain runs, 200 of seed 3 and
the rest spread over 121 distinct seeds (seeds 1 to 121), 10,592 SIGKILLs, 20,125 operations, 800 pledge releases, each
ordered by the sharpened check: 0 violations, 0 `uncertain`, no `S`-class entry.** By code version: runs 1 to 103 on
bc3c622; runs 104 to 400 on d332b2a, whose `sigil/` differs from bc3c622 only in two error messages (`network.py`,
`server.py`) and `desk.py` (stamps, not exercised by plain runs); none on efd976a, which later added the payer
seal top-up to `wallet.py` (the soak does not cover it). The harness changed twice during the soak (an earlier payer's
wallet re-presents death proofs on a refused delivery; the seal diagnostic reads each STATUS once), both only in liveness
reporting. Liveness entries: `known:swap-unfinishable` 394; `payment-undelivered` 4 in two runs (below); one harness
anomaly (run 170, below). Arithmetic: at the old rate of 1 in 130 the chance of 0 hits in 400 runs is
(1 - 1/130)^400 = 0.046, so the old rate is rejected at about 95%; a rate of 1 in 400 would still give 0 hits
about 37% of the time (e^-1), so this bounds the rate (upper 95% bound about 1 in 133), it does not prove it is zero.
Combined with the path enumeration (one hole found and closed, the original hit's path not proven) this is
reasoned-plus-statistical evidence, not a proof. Suites: `tests.integration.chaos.test_chaos` +
`test_s6_ordering` on efd976a, run alone: 73 tests OK, 1 skipped.

*Run 43 (seed 3, `payment-undelivered` x2, `InvalidDossier: deep confirmation failed`).* From the kept stores
(not the wallets, which the harness does not keep): the home had taken over to v1 by a dead-man succession; a
swap (fee546, four inputs) died and was aborted, and the release reached only some members. After the takeover three
of four v1 members hold two coins of the payment's ancestry (gen 1) as contested with the dead swap as a gen-0 candidate;
one member holds them bound to the payment's seal. The refusal is correct (SPEC §5.4: a contested record is refused
until someone shows the death proof) and heals only when the wallet that aborted the swap shows its proof. The
harness asked only the current payer; `test_an_intermediate_payer_cannot_help_but_the_original_aborter_can` pins the
mechanism (the payer who merely received the coin returns 0, the aborter's `represent_releases(tid, dossier)` heals it) and
the harness now also asks every other wallet that holds proofs. **Cause: inferred, not proven**: the wallets were gone, so
I could not show which wallet held the proofs or that the aborter's re-presentation would have healed this very run; a
harness limitation plus a documented design property (only the aborter holds the proof), not a safety defect. Seed 86
(run 170): `payment-undelivered` x2, `seal lacks a quorum of valid votes`, with a convicted Byzantine member in the
seal (`convicted_among` 1 of 4): the payee's policy correctly refuses a seal that is short of a quorum without the
convicted member's vote; not diagnosed further. Its harness anomaly (`Unreachable ... malformed STATUS reply` from the
diagnostic itself, a Byzantine member answering differently on a second read) is fixed (one read per member).

**Chaos open items re-examined (head `claude/sleepy-pascal-1p0p3x` at 70047b5 plus the harness commits of this round; one
machine, 4 cores shared with other jobs, at most two chaos loops at a time).** Each item below says what was *reproduced*
(a deterministic test or a kept run) and what is only *inferred*.

*Soak on this code.* Plain: **186 runs** (seed 3 ninety-two times, 91 other seeds, seed 86 four times), 7,413 + 8,093
operations, 5,338 SIGKILLs, 322 pledge releases; **0 violations, 0 `uncertain` (S6) entries, 0 anomalies**. `--stamps`
64 runs (seeds 1 to 40, 101 to 125 partly), `--tls` 63, `--bonds` 52. Of these, on the merged integration head (signed
desk adverts, refunds, the hostname rule): plain 72, `--stamps` 27, `--tls` 27, `--bonds` 16; the rest on the head before the
merge (the sigil/ code of the two heads differs in the stamp desk, TLS names, charter evidence and memo commitments; plain
runs do not exercise the first two). Violations: one `S3-inflation` (`--tls` seed 2: harness accounting, below), three on the
stamps desk (`--stamps` seed 101: two `STAMPS-paid-order-lost` and one `STAMPS-desk-income-mismatch`: below); none else.
This is **not** the 300 plain runs aimed at (186 fit in the time). *What it rules out:* with 0 S6 hits in 186 plain runs
the 95% upper bound on the rate is 3/186, about 1 in 62; the old rate of 1 in 130 would give 0 hits in 186 runs 24% of the
time ((1 - 1/130)^186), so these runs do **not** reject it; 389 clean runs would. Together with the 400 clean runs on the older
head the count is larger but not on this code (the wallet top-up, rule 3a and 3b came after them). So: nothing here
contradicts the earlier fail-closed fix, nothing proves the original hit gone, and **its cause is not found** (it was not
reproduced).

1. **`STAMPS-paid-order-lost`: not reproduced; two real harness defects of the same family found and fixed; the original
   stays unexplained.** `--stamps` seed 101 on the merged head ended with two paid orders unfinished and the desk's
   income short; the desk's log ended without `stopping` (it was not running at the check) and every resume got
   `Remote end closed connection` from its proxy for the five minutes after: **a dead desk through the settle**. Cause
   (reproduced by `test_stamps_settle.DeskArmedAtTheHeal`, with its mutation): a desk restarted armed with a crash point
   (`SIGIL_DESK_CRASH_AT`) before the heal is alive at the heal, reaches the point during the heal's own stamp top-up or a
   resume and exits; `restart_desk` gives up once `stop` is set and `Run.heal` had already restarted what was down, so it
   stayed dead and its buyers' paid orders could not finish (`STAMPS-paid-order-lost` + `STAMPS-buyer-charged-wrongly` +
   `STAMPS-desk-income-mismatch` on that desk, as a lead from the stamps work suggested; confirmed). Fixes: the heal
   restarts armed desks unarmed and starts dead ones (`revive_desks`), a desk kill a proxy hook delays past the heal is
   dropped, and a dead desk is started between settle passes (`KillAfterTheHeal`). Whether seed 101's own desk was killed
   by a late hook or reached an armed point is **inferred** (the return code was not recorded; it now is,
   `desks_dead_at_check`). **Does this explain the original hit (and PAID_STAMPS §13's unfinished order)? Possibly, not
   proven:** that run's evidence was not kept; a dead desk gives all three signatures when the order was paid, and the
   original is recorded as paid-order-lost alone (inferred, "not kept"), so it would have to have been a desk that died
   after serving the rest; on 64 `--stamps` runs the product sweep and chaos found no loss by a *live* desk. A second
   family: `--stamps` seeds 25 and 32 ended `pledge-unsettled` / `final-payment-failed` with every wallet's stamps at 0:
   each recovery pass re-seals each pending payment and costs a stamp per member, and the 64-per-member top-up at the heal
   ran out (reproduced as the counted `stamps_left`, fixed by `settle_tick`; the original seed 25 did not recur in two
   reruns). The check's own `settle` detail (seconds, rounds, load average) now says if the harness gave up early.
2. **`bond-unclaimed` (A-6): not reproduced.** 52 `--bonds` runs (seeds 1 to 40 once each, 101 to 112 once each) and
   twenty earlier ones: 0 `bond-unclaimed`. The entry now carries the last refusal a claimer got, whether the auditors
   ran, the end of each auditor's log and the load, so a recurrence can be read. **Unexplained.** (The documented seed 9
   instance was the missing clock shim, fixed earlier.)
3. **Run 170's short-quorum seal: the mechanism is reproduced; that run's own state is not.** `test_undelivered_class`
   builds it for real (`Network`, one `Equivocator` in four, the third honest member never saw the request): a seal of
   exactly three votes (the Byzantine member's and two honest ones), the payee learns the proof of equivocation, the seal
   has two counted votes of three, the authorisation has expired so the missing member cannot bind, and
   `reinforce_seals` finds no quorum: refused for good. A real plain run showed the same shape (seed 21: a home of seven,
   quorum 5, a seal of exactly 5 votes with the convicted member's, 4 non-convicted members bound, 2 never bound): so
   it is a property of the protocol, not of `--bonds`. Run 170 (plain seed 86; four reruns clean) cannot be read now.
4. **The residual has its own class: `known:seal-short-by-conviction`** (`run.classify_undelivered`). It applies only when
   the payee's refusal is exactly "seal lacks a quorum of valid votes", at least one seal is short for the payee, every
   short seal had a raw quorum that the conviction alone removed, no deep-confirmation row or error string is beside it,
   and fewer than a quorum of non-convicted members are bound to the transition now (so `reinforce_seals` could not have
   succeeded). Anything else stays a failing `payment-undelivered` (11 negative cases in `Classifier`, plus a mutation
   showing why a looser rule would hide them). It fired (13 entries) in 5 of the 186 plain runs, (12 entries) in 4 `--stamps` runs and (147 entries, one run with 143
   payments on one ancestor) in 2 `--tls` runs. The same round fixed the diagnosis
   itself, which raised `KeyError` when a stamp client had pruned the payment from the payer's wallet (stamps seed 111).
   The residual is a **liveness weakness of the protocol**, not only of the harness: one Byzantine member inside the
   fault budget plus a member's absence at sealing time makes a validly sealed payment permanently undeliverable; it
   surfaces in about 3% of plain runs here (5 of 186).
5. **Run 43 ("deep confirmation failed"): proven.** `test_deep_confirmation` builds the state (a swap dies, its abort
   reaches no standby member, the coin is spent to bob, the home dies, the committee takes over) and drives the
   harness's own delivery: the new members hold the coin CONTESTED, carol's refusal is correct (a payee that skips deep
   confirmation would accept), the intermediate payer shows no proof, the aborter's `represent_releases` heals it, and the
   harness delivers when the aborter is among its wallets and reports `payment-undelivered` when not. Still inferred:
   that run 43 *itself* was this state (it showed three of four members contested and one bound, a mixed state this
   construction does not make).
6. **Original S6 hit: not reproduced, cause not found.** See the soak above.
7. **Pick-then-bind port races.** `compat_harness.free_port` now holds the picked port (a bound, non-listening
   `SO_REUSEADDR` socket the daemons bind alongside), `Daemon.start`, the desk fleet and the auditor start in
   `test_bond_claim_daemons` move a first start to a new port on "Address already in use", and the chaos cluster's
   `wait_ready` does the same for a process that exited on a taken port, restarts included (`moved_ports` per run):
   it was a real failure in a `--stamps` run (seed 30: the Byzantine double could not bind: harness anomaly) while two chaos
   loops shared the machine. Tests: `test_port_hold`, `test_port_conflict` (with mutation). Not changed: `bench/common.py`'s
   own `free_port` (used by the bench scripts), `testnet/launcher.py` (excludes duplicates, product-adjacent) and the
   red-team tests that already hold their socket.

**Chaos round 3: a longer soak on one head, two new variants, an audit of the last round's reclassifications.** Product
code (`sigil/`, `rust/`) at `5d8a8c6` (the merge of `claude/sleepy-pascal-1p0p3x`) throughout; only `tests/integration/chaos/` changed
(commits after it on `worktree-agent-af44c384a83a4901a`; the plain loops started on the harness of `5d8a8c6`, the
later ones on the harness of this round, which differs by opt-in variants and the classifier fixes below). One machine, 4
cores, up to three loops at once, SIGKILLs from the harness itself.

| Mode | Runs | Seeds | SIGKILLs | Operations | Pledges released | Violations | `uncertain` (S6) | Anomalies | Liveness entries |
|---|---|---|---|---|---|---|---|---|---|
| plain | **410** (233 + 177, see below) | 219 distinct; seed 3 184 times (45%); seed 50 nine times (a repro, below) | 10,957 | 45,449 | 611 | 0 | 0 | 0 | swap-unfinishable 338, seal-short 41, and 30 `payment-undelivered`, all of seed 50 (below: a classifier fault, none is a real failure) |
| `--stamps` | 41 | 201 to 241 | 2,030 | 2,307 | 31 | 0 | 0 | 0 | swap 44, seal-short 10 |
| `--tls` | 40 | 201 to 240 | 1,355 | 7,006 | 34 | 0 | 0 | 0 | swap 46, seal-short 19 |
| `--bonds` | 40 | 201 to 240 | 987 | 4,729 | 24 | 0 | 0 | 0 | swap 44, seal-short 1; `bond-unclaimed` 0 |
| `--evidence` (new) | 30 | 301 to 330 | 803 | 4,736 | 35 | 0 | 0 | 0 | swap 36, seal-short 4 |
| `--refunds` (new) | 30 | 401 to 430 | 1,447 | 1,976 | 26 | 0 | 0 | 0 | swap 34, seal-short 12 |

Plain runs by harness commit (product code `5d8a8c6` for all): 71 on the harness of `5d8a8c6` (19 on seed 3, 52 on seeds 4 to 55); 162
on the harness of this round's earlier commits (the classifier fixes of `e068040`/`33f5228` and the evidence/refund variants: 63 on seed 3, 8 repeats of
seed 50, 91 other seeds); 177 on the harness of the merge `664c1c4` (102 on seed 3, 75 on seeds 1000 to 1074). The aim, 400 plain runs
(about half on seed 3), is reached: **410**, 184 on seed 3. *What the clean count means for S6 (the hit of about 1 in 130 the old runs
had):* if that rate were still there, 410 runs would show no hit with probability (1 - 1/130)^410 = **4.2%**, so the rate is rejected at
95% (388 clean runs are the exact bound), and the 95% upper bound on the rate after 0 in 410 is 3/410, about 1 in 137. The 184 seed-3
runs alone would stay clean 24% of the time at that rate. One caveat that stays: the original hit was on older code (before the fail-closed
fix and the wallet changes), so this shows the rate on this code is below 1 in 130 with 95% confidence, not that the original cause
is understood. It is **not found** (not reproduced). The open items of the last round, again: (a) no S6 hit; (b) no
`bond-unclaimed` in 40 `--bonds` runs; (c) no `final-payment-failed` in 410 plain runs (184 on seed 3), so the one seed-3 case
stays unexplained; (d) no `STAMPS-paid-order-lost` in 41 `--stamps` and 30 `--refunds` runs (each with desk kills), so none to
attribute to a dead desk. None of the four recurred, so none is explained by this round.

*The one entry that was not `known:` (plain seed 50: 4 runs of 9, reproduced with kept wallets): a harness classifier fault,
not a product failure.* `payment-undelivered` with "seal lacks a quorum of valid votes" in a home of five (quorum 4) with one
Byzantine member. A payment of two inputs had two short seals: one with only 3 of the 4 needed non-convicted members bound
(not repairable, the documented residual) and one with 4 bound (`reinforce_seals` repairs it, but into a copy, and the
payment stays refused because of the first). `classify_undelivered` required every short seal to be unrepairable, so it called the
mixed case a failure. It now requires at least one unrepairable short seal and the shape for all
(`test_undelivered_class`, "unrepairable and one repairable"); the 30 stored entries all reclassify to the known class. The same
round tightened the class: the convicted member must be one the harness runs as Byzantine (`faulty`), else an honest member that
equivocated would be absorbed (a test, with the mutation). In the 15 runs of this round with the class, each had a Byzantine
member and exactly one convicted member (47 entries; none without a Byzantine member).

*Variants.* `--evidence`: genesis charters carry `evidence: true` (`genesis --evidence`), no wallet has `evidence_required`, and
every run has a Byzantine member (all its modes, `fabricate` and `fabricate_bad` among them) in constellation 0. It checks the
flag on every home and the knob on no wallet (`EVIDENCE-charter-flag-missing`, `EVIDENCE-wallet-knob-set`: a run that lost the
flag would only show the older posture working) and records the invalid-evidence reports set aside (94 in 30 runs). Tests
(`test_chaos.StatusEvidence`): fabricated reports freeze nothing under the charter flag alone, the same run without it freezes (so the
pass is the charter's), and the flag and knob checks fire. 12 of an earlier 30 runs without the forced Byzantine member are kept apart
and not counted. `--refunds`: `--stamps` plus two CLI buyers that leave paid orders (SIGKILLed when the wallet records `paid`)
and then ask `refund-stamps`, resume, or both, killed at the refund address; desks killed on a hook before, during and
after `desk/refund` and restarted at each refund crash point. Per paid order `STAMPS-refund-and-stamps` (a refund
and signatures that left the desk, seen at its proxy), `STAMPS-refund-unsettled`, `STAMPS-refund-recorded-without-desk` and
`STAMPS-order-done-desk-not-delivered`; money is the existing charged-wrongly / income checks with refunded orders left out.
340 orders ended refunded and 3,426 delivered, 421 refunds answered, 161 refused, 96 buyers killed after the address was recorded.
Tests (`test_refunds`): a refund after a desk crash, a resume after it, a desk killed at each of the four refund crash points,
a replay of an older order record after delivery (the real desk refuses it; the mutant `refunddelivered` is caught as both), the mutant
`refundnever`, and the `after_sign` case. First runs reported `STAMPS-refund-and-stamps` and `STAMPS-desk-over-issued` in every
run: the harness counted a value the witness signed but the desk never sent (a 503 after a failed `sell_stamp`, or `after_sign`)
as a stamp, and counted refunded orders as delivered stamps; fixed (a refund after signatures that left the desk is still
"both"). Product finding: `refund-stamps` has no `--change-home` and uses the wallet's own home for the refund address, which a
desk that does not trust that home refuses for good (`test_product_defects`, expected failure at the time; fixed since: PAID_STAMPS 15.2, CHANGELOG).

*Audit of the last round's reclassifications.* (i) `known:seal-short-by-conviction`, 147 entries in 2 `--tls` runs: the 143 are
one ancestor's descendants, one entry per refused payment. The detector is right on shape but was **over-broad on two
points** (fixed above: the convicted member must be Byzantine by the harness's own list; and the opposite over-strictness of the
mixed case). **Confirmed correct otherwise**: every one of the 47 entries is in a run with a Byzantine member, with one convicted member. (ii) `S3-inflation`
explained as double counting of an unfinalised swap: **confirmed**. `supply_view` sets aside only a holding that is consumed
at the witnesses and kept pledged to a completed pending transition, and then counts the owed outputs; in 3 of the 30
`--evidence` runs it set aside 2,991 units of such holdings and the supply still closed exactly (a surplus is `S3-inflation`, a
shortfall `S3-value-not-accounted`, neither fired); `test_supply` has the negative controls (a holding credited twice, a stale input the
ledger has not consumed). `--tls` seed 2 three more times: no S3 entry (the state did not recur). (iii) A refused final payment recorded as
undelivered instead of `final-payment-failed`: **confirmed correct**: the wallet did pay (that is what that check asks), the
refused delivery goes to the same list as every undelivered payment and is a failing entry unless `known:` (410 plain runs:
none left over); the old behaviour made the wallet pay again until funds ran out, which hid the cause under "insufficient
funds". (iv) Topping up stamps between passes, restarting desks unarmed: **confirmed not masking a defect, with one observation
for the product**: a wallet's recovery pass sends a stamp with every re-seal request, and the stamp is gone when the request
fails, so a wallet with many pending payments and a flaky home spends its pool fast (seeds 25 and 32); a real user buys more,
as the harness does, but nothing in the wallet warns of or paces it. Restarting an armed desk unarmed is what a supervisor
does after a crash; the armed crash point is a test device, not a state of the product.

*Other harness findings of this soak (all in the harness, none a safety defect).* `S3-inflation` at `--tls` seed 2: a swap
complete at the witnesses (every input sealed) that one party never finalised, while a counterparty finalised and spent its
outputs, so one party's consumed input and the other's gain were both counted (1017 against 1000); the witnesses' ledger summed
to exactly 1000 (60 held, 940 owed). It is the known `known:swap-unfinishable` finding seen through S3;
`supply_view` sets aside only a holding that is consumed and pledged to a completed pending transition, and counts
the owed outputs (`test_supply`; on the kept wallets it gives 60 + 940). A final payment the payee refuses was counted as a
failed final payment and made the wallet pay again until it had no funds (plain seed 65, `--tls` seed 115, `--stamps` seed
32): now an undelivered payment, not a failed final payment. **Unexplained:** one `final-payment-failed` at plain seed 3
(carol, a pledged payment pending 5 s past expiry whose inputs the home had already consumed): 1 in 92 seed-3 runs,
not reproduced; each attempt's error is now kept. The integration test `test_admission.test_open_listener_limits_each_client_separately`
is load-sensitive (a ratio of throttled to served requests): it failed on the base head too when the machine was busy; not
changed.

**Three unreproduced entries tried again (head `2a7a2d8`, product code unchanged by the runs; both witness kinds, as each
seed draws them; one machine, 4 cores shared with other work, load average 15 to 40, up to six chaos loops at once). 59 runs, 25 of them on plain seed 3: far fewer than the earlier rounds, so these add conditions (load, the pinned second), not statistical weight.**
The question added this time: a CI flake had been an authorisation of 2 s that expired when it was signed late in a
wall-clock second (its expiry is a whole second) and a frozen member was waited out twice. A probe (`sitecustomize`
in every process, not in the repository) delayed **every** owner authorisation to 0.92 of a second.

| Runs | Mode | Seeds (times) | Second pinned late | SIGKILLs |
|---:|---|---|---|---:|
| 23 | plain | 3 (15), 2 (4), 4 (4) | no | 1,659 |
| 19 | plain | 3 (10), 2 (5), 4 (4) | yes | 1,725 |
| 7 | `--tls --stamps --bonds` | 1 (3), 9, 29, 10, 101 | no | 2,060 |
| 3 | `--tls --stamps --bonds` | 1, 9, 10 | yes | 479 |
| 3 | `--stamps` | 101, 10, 1 | no | 297 |
| 4 | `--bonds` | 9, 29, 1, 101 | no | 182 |

* **`STAMPS-paid-order-lost` (the original hit): still not reproduced; cause not found.** Seeds 1 (the original), 10 and
  101 (the other two instances of the signature, fixed before). Nothing with that signature. The pinned second is an unlikely
  explanation (inferred): a quote lives 900 s and an unfinished order is resumed again and again.
* **`bond-unclaimed`: still not reproduced.** Seeds 9 and 29 (the two earlier instances with a known cause) and 1 and 101.
  Inferred: a claim that expires is made again by the settle loop, so one short-lived authorisation cannot leave the bond
  unclaimed. The one instance of the rule-3a `--bonds` runs stays unexplained.
* **`final-payment-failed` at plain seed 3: still not reproduced; cause not found.** The workload's authorisations live 4 s
  (skew 3 s), and the final payment is made after every fault is healed, so a member waited out is not expected there
  (inferred); with the second pinned late, nothing changed.
* None of the three is shown to be explained by a later fix. The seeds fix the schedule of faults and operations, not the
  timing of processes, so "same seed" does not replay a run. 0 violations, 0 `uncertain` (S6) entries and 0 anomalies in
  all of these; the liveness entries were `known:` ones.

**The same three once more, a longer campaign** (product and harness at the merge of `claude/sleepy-pascal-1p0p3x` at
4b8a788; one machine, 4 cores shared with other work, load average 3 to 40; two chaos runs at a time at `nice 19`,
`SIGIL_CHAOS_KEEP_FAILED=1`). **302 runs, 14,869 SIGKILLs: none of the three reproduced; 0 violations, 0 `uncertain`
(S6) entries, 0 anomalies, and the only liveness entries were `known:swap-unfinishable` (329).** Their causes stay
unknown.

| Runs | Mode | Seeds (times) | SIGKILLs |
|---:|---|---|---:|
| 152 | plain | 3 (105), 1 (11), 2, 4, 5 (12 each) | 5,283 |
| 40 | `--tls --stamps --bonds` | 1 (12), 2, 9, 10, 11, 28, 29, 30, 100, 101, 102 (2 or 3 each) | 4,884 |
| 40 | `--stamps` | 1 (10), 10, 101 (9 each), 9, 11, 102 (4 each) | 2,683 |
| 70 | `--bonds` | 1, 29 (12 each), 9, 101 (11 each), 2, 10, 28, 30, 100, 102 (4 each) | 2,019 |

One run (`--tls --stamps --bonds` seed 1) was stopped at a limit of 25 minutes with the load near 40 and had printed no
finding; the same seed run again took 254 s, and the other runs of it finished. Starvation is the likely reason
(**inferred**: no stack was taken).

**Opt-in chaos modes** (`chaos/mode_tls.py`, `mode_stamps.py`, `mode_bonds.py`; `--tls`, `--stamps`, `--bonds`,
combinable, default off so every seed of a plain run keeps its meaning; none is drawn by `Config.random`, and each mode
has its own seeded RNG so enabling one does not reshuffle the faults of the others). They add what the plain runs left
out: HTTPS between every process, paid stamps and witness bonds. Every fault and invariant above applies unchanged.

| Mode | Injected | Checked (violation kinds) |
|---|---|---|
| `--tls` | the whole cluster (both daemon kinds, standbys, desks and auditors, wallets and harness clients) on HTTPS under a throwaway CA, with a separate operator listener per process (its own fault proxy); a witness, desk or auditor restarted with a certificate from a second, untrusted CA for a few seconds, then with the good one | `TLS-untrusted-certificate-accepted` (a proxy served a request over the rogue certificate, or a verifying client completed one: the rogue process must look down, payments complete with the rest, and it rejoins: liveness `tls-rogue-did-not-rejoin`); `TLS-operator-call-served-publicly` (an operator call with a valid token on a public listener is never accepted) |
| `--stamps` | the last constellation requires stamps; each of its Rust and Python members has a real `python -m sigil.deskd` process; wallets (in process) and two CLI buyers (`sigil.cli buy-stamps`, SIGKILLed at a random time or when their wallet file shows the order as quoted or paid) buy starter and paid stamps while desks are SIGKILLed at random and on proxy hooks before/during/after `quote`, `purchase`, `starter` (after the quote, after the payment arrived, after the blind signatures were issued but before they were received), desks restarted with `SIGIL_DESK_CRASH_AT` at each of their crash points, stamped witnesses killed on `sell_stamp`, drops, lost replies, delays, duplicates and partitions of the desk proxies | `STAMPS-buyer-charged-wrongly`, `STAMPS-desk-income-mismatch`, `STAMPS-unknown-purchase` (a buyer is charged once per order; desk income equals the buyer's recorded paid orders); `STAMPS-paid-order-lost` (every paid order completes: liveness after the faults stop, all orders are resumed), `STAMPS-desk-lost-payment`; `STAMPS-desk-over-issued` (blind signatures a witness made never exceed paid stamps plus starter allowance granted); `STAMPS-starter-exceeded` (per desk, across restarts); `STAMPS-stamp-redeemed-twice`, `STAMPS-duplicate-stamp-in-wallet` |
| `--bonds` | constellation 0 gets one Byzantine witness (`equivocate,always`) and every member publishes a bond (k = 2 of three real `sigil.auditor` processes with the secure defaults, 100 days) homed at an extra constellation; an adversary double-spends at the bonded constellation, victims (CLI) receive, scan and gossip, third-party claimers (CLI `claim-bond --gossip`) are SIGKILLed at a random time or the moment an auditor answered `audit/sign` and then resumed (`recover-payment`, else a new claim), auditors SIGKILLed at random and on `audit/sign` hooks, delayed, dropped and partitioned; a claim blocked by an unfinished one (BOND-4) is released by moving only the auditors' and claimers' clocks past its expiry plus 120 s (at most three times); forged proofs against honest witnesses, wrong payouts and the operator's early `unbond` are attempted all the time | `BOND-honest-witness-convicted` (no auditor signs a claim, and no wallet keeps a proof, against an honest witness); `BOND-wrong-payout` (every signed claim and receipt pays the policy's split to the policy's beneficiary); `BOND-auditor-second-claim` (by the auditor's own clock, restarts included); `BOND-paid-twice`; `BOND-early-unbond`; `BOND-honest-bond-spent`; `BOND-claim-not-visible` (after a claim every holder sees the bond spent and zero cover for that witness); liveness `bond-unclaimed` (an equivocation an honest wallet observed is claimed once the faults stop) |

Include a mode in a seed sweep by passing its flag (`--tls --stamps --bonds --seeds 1-10`; the nightly's
`--minutes` form takes them too), or `--set tls=true` etc. A mode never ends a run on its own: after the faults
stop it resumes every unfinished purchase and claim (up to a few minutes) and then checks.

Each new invariant has a mutation test in `chaos/test_chaos.py` (classes `TlsMode`, `StampsMode`, `BondsMode`; a
deliberately broken component the invariant must catch, and a control where the real component is not reported):

| Invariant | Mutant (what is broken) | Test |
|---|---|---|
| `TLS-untrusted-certificate-accepted` | a client that skips certificate verification (`tls_client_context` unverified) | `test_mutant_client_that_skips_certificate_verification_is_caught` |
| `TLS-operator-call-served-publicly` | a witness without its operator listener | `test_mutant_operator_calls_on_the_public_listener_are_caught` |
| `STAMPS-starter-exceeded` | desk that never uses up the starter allowance (`desk_mutant.py nostarterquota`) | `test_mutant_desk_without_starter_quota_is_caught` |
| `STAMPS-desk-over-issued` | desk that has the witness sign one more value than paid (`freesign`) | `test_mutant_desk_that_signs_more_than_was_paid_for_is_caught` |
| `STAMPS-paid-order-lost` | desk that forgets a paid order after a crash (`forgetpaid`) | `test_mutant_desk_that_forgets_a_paid_order_is_caught` |
| `STAMPS-desk-lost-payment` | desk that marks paid before keeping the payment (`nowalletsave`) | `test_mutant_desk_that_marks_paid_before_keeping_the_payment_is_caught` |
| `STAMPS-buyer-charged-wrongly` | client that decides its payment died and pays again | `test_mutant_client_that_decides_its_payment_died_pays_twice_and_is_caught` |
| `STAMPS-duplicate-stamp-in-wallet` | client that keeps delivered stamps twice | `test_mutant_client_that_keeps_stamps_twice_is_caught` |
| `STAMPS-stamp-redeemed-twice` | witness that forgets a redeemed stamp (`mutant.py nostampmemory`) | `test_mutant_witness_that_forgets_redeemed_stamps_is_caught` |
| `BOND-auditor-second-claim` | auditor that signs a second claim (`auditor_mutant.py secondclaim`); auditor whose signed table is lost on restart (`forget`) | `test_mutant_auditor_that_signs_a_second_claim_is_caught`, `test_mutant_auditor_that_loses_its_state_on_restart_is_caught` |
| `BOND-honest-witness-convicted` | auditor that accepts any proof (`anyproof`); wallet that does not verify a proof | `test_mutant_auditor_that_accepts_any_proof_is_caught`, `test_mutant_wallet_that_accepts_a_forged_proof_is_caught` |
| `BOND-wrong-payout` | auditor that ignores the payout policy (`nopolicy`) | `test_mutant_auditor_that_ignores_the_payout_policy_is_caught` |
| `BOND-early-unbond` | bond-home witnesses that ignore the unbond time (`mutant.py noafter`) | `test_mutant_bond_home_that_ignores_the_unbond_time_is_caught` |
| `BOND-paid-twice` | two completed claims injected into the ledger (the Y witnesses' own double vote is S1) | `test_two_completed_claims_are_reported_as_paid_twice` |

Each mode also has a deterministic smoke test (`test_smoke_*`, under a minute of fault-free driving plus the
crash points or kills the test names).

Finding of the new modes (fixed, regression test `tests/test_bonds_cli.py::BondCliTlsAuditorTests`): with HTTPS
auditors under a private CA, `claim-bond` built its auditor clients without the directory's CA and reported "no
reachable auditor of this bond", so no bond could be claimed over TLS; it now passes the wallet network's CA. No
other product defect was found by the modes.

**`STAMPS-paid-order-lost`, one hit, root cause not found (open; see "Chaos open items re-examined" above for a dead-desk cause of the same signature found since, not proven to be this one).** One `--tls --stamps --bonds` run (seed 1, code
before the final head) ended with a CLI buyer's paid order unfinished after the faults stopped and every order was
resumed; it did not recur in 3 reruns, nor in 15 later runs. What was done about it, and what is and is not known:

* The buyer's and the desk's durable state at every step of quote, payment, purchase and delivery is written down
  with a verdict per crash point in `docs/design/PAID_STAMPS.md` section 9.1. Reading found no window in which a paid
  order is unrecoverable and no way to be charged twice.
* `tests/test_stamp_crash_sweep.py` makes that a test (`tests/stamp_sweep.py` injects the faults): the real `sigil.cli
  buy-stamps` against real desk servers; the buyer is killed at **every** event of a whole run (each atomic wallet
  write, including between `dossier.json` and `state.json`; each desk request before it leaves and after the desk
  answered it; each witness seal request before and after; 40 events for two desks, 27 for one, 53 for three), with
  plain and encrypted wallets, with the clock then moved past the quote and the pledge; each desk is killed at each
  of its crash points (a new one, `after_sign`: signed, not yet recorded) and before **each** of its wallet-file and
  database writes; every desk and seal request is lost once; a payment is bound at only some witnesses and finished
  after the pledge expired; three orders at one desk are paid by one transition; and 300 random fault sequences from a
  seed (25 in the default run). After each fault the killed side is rebuilt from its files alone and `--resume` runs.
  Required each time: no paid order unfinished, the buyer charged exactly the price of the stamps it holds, each
  desk's income equal to what it signed for this buyer, every stamp valid. **Result: no failure**, so the sweep found
  no defect and does not explain the hit. Two mutants show it can fail (a buyer that treats its recorded payment as
  dead and pays again; the desk mutant `forgetpaid`), next to the chaos mutants above.
* The ledger was audited. An order whose payment never sealed cannot be reported as paid-and-lost on its own: the
  coin is still held, so `STAMPS-buyer-charged-wrongly` fires with it (so, if the original run reported only
  `STAMPS-paid-order-lost`, which is inferred and not kept, the payment was final and the desk had its row, else
  `STAMPS-desk-income-mismatch` would have fired too). A buyer killed in the final resume is run again: the loop
  attempts a resume every few seconds, at least five times, and ends 60 s after the pledge-settle bound of 150 s,
  about 200 s; a clean settle took about 3 s in 12 of 12 combined runs. An order that legitimately expired unpaid is
  dropped by the client and carries no payment. Gaps closed: a CLI buyer's driver thread could start one more run just
  after healing began (a window of microseconds; now refused under a lock, with a test); a CLI buyer's delivered
  stamps are now checked against its finished orders (`STAMPS-delivered-stamps-mismatch`, with a mutation test); the
  violation now carries the buyer's record of the order and its payment (pending, completed, in the dossier, pledges),
  each desk's row for the purchase, and 12 kB of the client's log, so a recurrence shows where the order stopped. The
  paid-order check itself is unchanged and still caught by the `forgetpaid` mutant (the test also reads the new detail).
* Chaos on this head: `--tls --stamps --bonds` seed 1 twelve times, `--stamps` seeds 1 to 10, and `--tls --stamps
  --bonds` seeds 2 to 7 at twice the fault rate (`--set chaos_rate=2`): **0 violations and 0 anomalies of any kind in
  28 runs** (CLI buyer runs 984, 384 and 612, of which 585, 213 and 375 were SIGKILLed, 763 at the moment an order was
  `paid` and 269 when one was `quoted`; 672 desk SIGKILLs and 110 desk crash points in the first 22 runs; every settle
  ended with 0 orders left, in about 3 s). Liveness entries: `known:swap-unfinishable` only, plus 28
  `payment-undelivered` in one combined run (workload wallets at the bonded constellation, `seal lacks a quorum of
  valid votes`; not a stamps payment: diagnosed below). With one hit in the 19 earlier runs, 28 clean runs would
  be expected about 20% of the time even if the cause were still there.
* **`payment-undelivered` with `seal lacks a quorum of valid votes` on the bonded constellation (`--bonds` seed 1 and
  the combined mode): diagnosed, mitigated, residual stays.** The kept run directory shows it. The bonded home has
  four members, one of them the Byzantine `equivocate,always` double: quorum 3. One transition (three inputs) was sealed
  at 20:30:05 by the Byzantine member and two honest ones while the third honest member, a Rust witness, was being
  restarted by the harness (its log restarts at 20:30:05; its store holds no binding of any of the three sigils, the
  other three members' do). The pledge life in the harness is 4 s, so that member could never bind them afterwards (SPEC
  §5.1). When the payee learnt of the equivocation (the bond claim's proof), the seal held two counted votes of three, and
  every later payment of that coin's descendants (28 payments, one ancestor) was refused: the documented residual
  (OPERATOR_TESTNET, "A payment the payee keeps refusing"), which the remedy there, a rotation, cannot clear because the
  harness never rotates the bonded constellation (a bond names its members). Product or harness: product, a known limit
  of the strict rule, not a different-validity-rule bug (payer and payee apply the same `verify_seal` with their own
  convicted sets) and not a stale dossier. A relaxed payee rule (accept `q - c` votes for `c` convicted members, sound if at
  most `f` members are faulty in all) was rejected: it would accept a seal without a quorum of members not convicted
  (SPEC §3.6, defence in depth when the bound is broken) and would flip what `tests/test_seal_reinforcement.py` pins.
  Mitigation (`Wallet.top_up_seals`, `tests/test_seal_topup.py`): a payer keeps a seal that lacks a member's vote and asks
  the missing members again while the authorisation is live (at its next payment and in `release_expired_pledges`), so a
  member that was only restarting adds its vote and the seal then survives a conviction. (On a home with a successor
  committee the top-up added no vote until it also collected mirror acks: the witness refused the stored request, SPEC §5.5;
  tests `HomeWithACommittee`, `tests/integration/test_top_up_daemons.py`.) A member away for longer than the
  authorisation lives still leaves the residual. Chaos on this head: `--bonds` seed 1:
  `final-payment-failed` (a wallet refused its last payment: `refusing to equivocate: sigil is already bound to another
  transition`, no pledge held). Attributed, not to the top-up: in the two kept runs with the harness diagnostic the only
  trace on the coin is a single vote of the Byzantine member for an abandoned transition (no honest member holds a
  binding), every such run had a `delayed_expiry:ValueError`, and the scenario reproduces deterministically without any
  top-up (`tests/test_byzantine_late_vote.py`): the held requests are delivered after the pledge was released, the
  `equivocate` member votes whatever the expiry, and `Wallet._bound_elsewhere` refuses the coin on that one report. A
  lone vote can never form a seal, so this was safe but one faulty member could freeze a coin. **Partly resolved by SPEC §4
  rule 3a** (see "Wallet rule 3a" below): a report of a transition the wallet itself released is set aside, under the same
  charter, when the members that reported plus those that did not answer are at most `f`; every other report still blocks. The top-up is also limited to the
  authorisation's life with no skew margin and to a held pledge or a completed transition (tests in
  `tests/test_seal_topup.py`, `Interleavings`). Counts: the final rule 20 `--bonds` seed 1 runs (two in parallel): 0 `payment-undelivered`, 0 violations, 0 S6 entries, 2
  `final-payment-failed` and one `bond-unclaimed` (not examined); earlier forms of the change 34 runs: 2
  `final-payment-failed`; 10 control runs on the previous code: none. That is not enough to tell the rates apart; the combined mode seed 1 ten times: 0
  `payment-undelivered`, 0 violations, 0 anomalies (`known:swap-unfinishable` in four). A control on the previous code
  (`--bonds` seed 1 ten times) also had none, so **these counts do not show the mitigation changed the chaos rate**: the
  event was 1 run in 12 before. The unit test shows the mechanism only.
  **Wallet rule 3a (SPEC §4), the change that answers the late vote.** `Wallet._bound_elsewhere` sets a report aside only for a
  transition the wallet itself released (`unpledge_if_unbound`: every member answered "not bound", and the authorisation had
  expired with margin), under the charter that was current at the release, when the members that reported anything plus those
  that did not answer are at most `f`; any other report, a contested record, a charter change since, or more than `f`
  reports/silences blocks as before. Evidence: `tests/test_byzantine_late_vote.py` (the late vote no longer freezes the coin,
  and a payment then completes; a save and load keep the record, a malformed record is forgotten; each case that must still
  block: a live pledge, a transition with no record, a backup older than the authorisation, more than `f` reports, `f`
  reports and one silent member, a second unrecorded transition, a release made under an earlier charter, a contested
  record; a wrong record cannot hide a sealed transition; real witness objects with `f` Byzantine members at n = 4, 7 and 10
  and late delivery never give two seals), and the wallet model (`MC_wallet_guard`, `_cli`, `_swap` hold; the three mutants and
  the residual are caught). Chaos on this head: `--bonds` seed 1 twenty times, plain seed 3 twenty times and plain seeds 1 to
  20 once: 0 violations, 0 uncertain (S6) entries, 0 `final-payment-failed`, 0 occurrences of "already bound to another
  transition", and no `delayed_expiry:ValueError` in the twenty `--bonds` runs (the signature of the late vote before); the
  only liveness entries were the known `swap-unfinishable` (8, 5 and 17 runs of the three groups). That is a negative result
  from 60 runs against a rate of about 1 in 12 before: it is evidence, not proof, and the unit test is the mechanism. **Not
  fixed by 3a:** a faulty member that answers STATUS with a binding or vote for a transition the wallet *never signed* still
  blocked the coin, because a lone report of an unknown transition may come from an honest member bound by an authorisation the
  wallet lost (SPEC §4 rule 3a, step 5). A report of a released transition after a rotation or succession also blocks, as does
  `f` reports with one silent member.
  **Wallet rule 3b (SPEC §4, §5.3), STATUS evidence.** A witness now returns, with a STATUS for a generation (`{sigil, gen}`),
  the owner authorisation that bound each transition it shows there: the `bind` entry its record log has always held
  (so no store schema or migration; a checkpointed record has no log and reports none, never an invented one). The wallet
  verifies it as a witness would at binding. A report with valid evidence blocks as before; one whose evidence does not
  verify is dropped and kept in `Wallet.false_reports` (proof of a faulty member); one with no evidence blocks by default and,
  for a home the owner declares evidence-required (`cli evidence --require`, `Wallet.evidence_required`), is set aside under
  rule 3a's count. The argument, with its assumptions, is in SPEC §4 rule 3b. Evidence: `tests/test_status_evidence.py`
  (fabricated binding and vote, with none, bad-signature, wrong-tid, wrong-generation and another coin's evidence, no longer
  freeze a coin and a payment completes; a genuine lost pledge still blocks in every posture, also with one honest member
  bound among f fabricators for n = 4 and 7; invalid evidence is never counted; evidence-less blocks until required; replay
  of a returned authorisation before and after a release; wire cases, an older-format reply, a Python store restarted and a
  legacy record without a log), `tests/integration/chaos/test_chaos.py::StatusEvidence` (real Rust and Python daemons, a
  Byzantine double that fabricates STATUS, a genuinely lost pledge on real daemons), Rust `tests/status_evidence.rs` (the
  stored authorisation, restart, legacy record, bad `gen`, cap and scan bound), golden vectors regenerated with STATUS cases
  (a binding, a released vote, contested candidates, an ADOPTed record, a checkpointed record, bad `gen`) and 17 wire cases
  twin-compared, the differential fuzzer and the `witness_ops` fuzz checker (every returned authorisation is valid for what it
  names), and the wallet model (`MC_wallet_evid*`, table above). **Residual, stated plainly:** at the default posture a faulty
  member that claims "unavailable" still freezes the coin (an honest older witness has no evidence either), so closing the
  freeze needs the owner to require evidence of a home once all of its members run the new build; an evidence-required home with
  an honest member that has not been upgraded can have a live binding set aside (the wallet may then sign a second transition
  while the first may still seal: no second seal, Lemma 1, but possibly neither completes until a death proof). The standby
  members' STATUS (`bindings`, rule 3's check before releasing a pledge) carries no evidence and is unchanged.
  Chaos on this head (real Rust and Python daemons, the Byzantine double now also `fabricate` / `fabricate_bad` in the default
  modes, wallets with every home evidence-required): `--bonds` seed 1 twenty times, plain seed 3 twenty times and plain seeds 1
  to 20 once: **0 violations, 0 uncertain (S6), 0 anomalies** in all 60 runs, no `final-payment-failed` and no "already bound
  to another transition"; the only liveness entries were the known `swap-unfinishable` (36 entries in the seed 3 runs, 13
  in seeds 1 to 20) and, in one `--bonds` run, `payment-undelivered` (`InvalidDossier: seal lacks a quorum of valid votes`, the
  documented residual above). The seed 3 and seeds 1 to 20 logs hold 96 lines of a wallet dropping a report whose evidence did
  not verify, so the fabricating member was really answering. Not a proof: a negative result from 60 runs.

The honest reading: the hit is **not explained**. The windows that can lose a paid order in the product are covered and
none loses one; the remaining candidates are outside what a one-machine unit sweep reaches (the concurrency of real
desk and witness processes under network faults, TLS, Rust witnesses) or a one-off of the harness that the added detail
will show if it returns.

Observations of the modes that are not defects of the code under test (kept so they are not rediscovered):
a wallet in a stamped constellation spends a stamp on every request to a witness, re-seals of a pending payment
(the wallet's recovery) included, so a wallet whose pool ran dry cannot settle its pledges until it buys more
(`pledge-unsettled` and `final-payment-failed` in stamps runs with an empty pool; the mode now tops the workload
wallets up when the faults stop, as a user would, and reports the lowest pool as `pool-min-at-heal`); the
client's `buy_stamps` prunes the wallet's history of spent payments, so a library user that still owes a payee a
payment (the CLI writes the payment file first) must keep the dossier (`ChaosRun.kept`); a claimer killed after
the auditors signed leaves an unfinished claim that blocks every different claim for 12 minutes (BOND-4), which is
by design and which the mode shortens by moving the auditors' and claimers' clocks.

They found twenty-three bugs (and a second round eight more, below), none of them a safety violation of the witness
protocol; each was pinned as an expected failure, shown to fail on the old
code, and now runs as a regression test.

| Suite | Bug | Fix |
|---|---|---|
| e2e | `abort` dropped a pledge when no witness had released | gossips the proof's charters first; frees the input only once a quorum answers unbound at ≤ *g*+1 |
| e2e | a spent payment was re-credited while most of its home was down | `receive` fails closed: a quorum must answer, and a parcel the dossier shows consumed is refused |
| e2e | the CLI could not spend in a home with a committee, or buy stamps | the directory takes a `committees` map; `buy-stamps` command |
| e2e | a payment completed by a retry was never handed out | `pay` writes its payment file and lists it under `completed` |
| e2e | an abort was lost across a succession when the committee missed the release | the wallet keeps the death proof and presents it again to members still bound below the new generation (and, since issue #85, to contested ones and to the committee) |
| e2e | `address --home` accepted untrusted constellations | refused; `trust` command |
| soak | FREEZE froze for good for a malformed successor body | FREEZE checks the body can become a valid version *v*+1 (Python and Rust) |
| soak | the Rust daemons answered `GET /v0/<name>` with an empty 405 | a JSON 404 `bad_request` |
| soak | a negative or NaN `--rate-limit` turned admission control off | refused at argument parsing (0 still disables it) |
| soak | the Python daemon reported bad configurations with a traceback | one line naming the problem |
| soak | a wallet saved before `issued` existed rejected payments to addresses it gave out earlier | on legacy load, `sig(pk)` for a key no parcel uses yet is accepted once |
| soak | every swap left a new one-unit kill-switch asset behind | the unit a swap returns is the next kill switch |
| soak | a wallet's dossier kept the history of everything it ever spent | `Wallet.prune` after a payment is handed over; consumed sigils are remembered in `spent` |
| chaos | a malformed STATUS reply from one Byzantine witness crashed honest wallets | `RemoteWitness.status` checks the shape; a bad reply counts as no answer |
| chaos | every other reply was trusted too: a junk INFO, SPEND, charters, FREEZE, mirror ack, error reply, deeply nested JSON or a signed vote with a non-integer `version` crashed wallets, rotations and successions; a junk member blinded a standby member's whole probe round (so a live version could look dead); replies were read without a size cap or deadline | every client call checks its reply's shape (`tests/test_byzantine_replies.py`, a junk proxy per method); replies are capped and must arrive within 4 timeouts (Python and the Rust prober); the chaos runs now include garbage replies |
| chaos | a pledge released under §4 rule 3 came back after a succession (the committee had mirrored it) | rule 3 also asks every standby member (new `POST /v0/status` on standby members); the pledge stays and the wallet completes the transition |
| chaos | a swap interrupted after its kill switches were released never settled | each party keeps the others' unlocks (`Wallet.cosign`); a kill switch already pledged to the same tid is re-signed; a settling transition is retried with the unlocks held |
| chaos | a failed succession attempt fenced a minority and halted a live home | two-phase succession: `dead` in standby info is read first, SUCCEED sent only once a quorum agrees |
| chaos | seed 1 often ended with `final-payment-failed`: a Python witness stopped voting for good once its write-ahead log had filled its small store volume (SQLite's 1000-page checkpoint threshold is 4 MiB; a checkpoint must grow the database file, so no space was left to ever shrink the log); a failed COMMIT could also leave the connection inside a transaction | the store checkpoints every 128 pages and rolls back whatever fails (`tests/test_store_full.py`: a full disk injected at every write point of SPEND, RELEASE, FREEZE, SETTLE and ADOPT; a 1 MiB tmpfs; `tests/integration/test_disk_full.py`: both daemons on a real tmpfs). The harness's store volumes are 8 MiB and a store that outgrew its volume is reported (`store-volume-exhausted`) |
| chaos | seed 3 ended in about one run in seven with `payment-undelivered`, `final-payment-failed` or `pledge-unsettled`: a quorum seal that included a later-convicted member's vote lost its quorum and the payee refused it for good | `receive` asks the current members to vote the held binding again (`Wallet.reinforce_seals`; `tests/test_seal_reinforcement.py`) |
| chaos | after a dead-man succession whose release was never mirrored, the record stayed CONTESTED and deep confirmation failed for good; the payer had dropped the death proof when it spent | the payer keeps the proof, bounded, and shows it again before paying (`Wallet.represent_releases`; `tests/test_represent_releases.py`) |
| chaos | a contested record whose old candidate the proof had killed, with one unsealed candidate left, rejected every spend, so that payment never sealed (`pledge-unsettled`) | a witness binds to the lone survivor under the ADOPT rule (Python and Rust; SPEC §5.2; golden vectors) |
| chaos | `S6-release-despite-prior-vote` (once in about 130 runs): a wallet freed a pledge although an honest witness had voted for the transition at a later charter version than the one the wallet used. **Pre-existing** (the deterministic stale-view test fails on be10176) and **the first fix was incomplete**: the charter refresh closed only the plain stale-registry case. Open until now: a refresh that fails, raises or is a no-op (it was swallowed); a rotation completing between the refresh and the sweep; a succession (the members are not frozen and the committee is fenced, so nothing showed the version was over); a record held CONTESTED (STATUS shows the candidate as `tid = contested` and no vote, so the pledge was freed under a candidate that could later be bound and voted). The original run's evidence was lost, so which path it took is **not proven**; the stale-charter and the contested path both fit | `unpledge_if_unbound` fails closed: the refresh must succeed or it errors out; every member and standby is asked `/v0/info` (`frozen`, `fenced`, already on the wire) and any that is retired, or that cannot say, keeps the pledge; a contested STATUS keeps it (`tests/test_pledge_release_currency.py`, 14 tests, 9 fail on be10176). A forged or older charter never changes the registry, and a lying member can only keep a pledge |
| red team | a payee accepted a never-sealed transition: `Verifier._check_spend` did not require `seal.tid = tid` and `seal.sigil = s`, so a valid seal of T2 filed under the key `(s, T')` made `T'` acceptable (`tests/test_seal_redteam.py`; SPEC §6 rule 4). A payer double-spend against payees that do not deep-confirm (the default) | the validator refuses a seal for another sigil or transition. Python only: the Rust code has no holder verifier |

Compaction (SPEC §5.7, §6.1) added `tests/test_compaction.py` (settlement, forged and
partial certificates, the signer rules, forged checkpoint sets at ADOPT, a lying predecessor
handing over evidence for a checkpointed sigil or omitting a settled one, the extension rule
at FREEZE and SUCCEED, standby restarts, delta dossiers and a hostile copy of a held
transition), SETTLE/SETTLED cases in the wire-compatibility suite (both twins answer
identically), a `compaction` golden-vector script, and handover, checkpoint and delta-dossier
measurements in the soak (docs/BENCHMARKS.md). The first 600 s soak with it failed once at the
takeover with a duplicate witness key in the successor charter: the harness picked ports with
`free_port`, which only asks the OS, so two members could be assigned one port and answer with
one key; `Cluster` now never hands out a port another member was given.

A second round extended the suites to adversaries the first did not cover:
Byzantine standby members (`chaos/byzantine_standby.py`: acking without storing,
lying on STATUS and on `dead`, signing any successor, junk and forged SUCCEED
snapshots, refusing `note_release`, malformed replies; `chaos/test_byzantine_standby.py`,
within *f*ₖ and, as the non-vacuity check, beyond it, where the lost binding is
reported as two seals at one generation), malicious ADOPT and STANDBY handovers sent
to Rust/Python twins (`test_handover_adversary.py`), admission control under a
multi-threaded flood, connection caps and stamps with restarts
(`test_admission_load.py`), and wallet crashes at every crash point of pay, receive,
consolidate, both swap flows, abort and pledge release (`tests/test_wallet_crash.py`,
in process, every witness call before and after it is served and every file write;
`test_wallet_kill.py`, the CLI process killed with `os._exit` against real daemons).
It found eight more bugs, none a safety violation of the witness protocol:

| Suite | Bug | Fix |
|---|---|---|
| handover | one Byzantine predecessor's snapshot holding NaN, a >128-bit integer, a lone surrogate or deep nesting made every Rust adopter refuse the whole handover | both daemons refuse non-portable bodies identically (WIRE.md "Portable JSON"); the client drops non-portable snapshot entries |
| handover | Python bound SPENDs the Rust witness cannot parse (expires ≥ 2¹²⁷) and authorised generations ≥ 2⁶², so the two inherited different records | Python refuses non-portable requests and generations ≥ 2⁶², as Rust |
| handover | ADOPT made an empty record for every made-up sigil key, carried forward by every FREEZE | no record for a sigil with no verifiable evidence (Python and Rust) |
| handover | STANDBY kept every junk entry and handed it to every later committee | STANDBY keeps only verifiable evidence (shared `classify_evidence`) |
| byz standby | a member or witness answering `{}`, `[]` or a wrongly shaped info / FREEZE / SUCCEED / stamp reply crashed every client in the home | malformed replies count as no answer |
| wallet crash | `release_expired_pledges` dropped a transition's pending entry when one input (a kill switch that never reached a witness) was released, stranding its other, bound inputs | the pending entry stays while any input is pledged to it |
| wallet crash | a swap interrupted when one party's crash lost the other's kill-switch unlock could never settle | a party lacking another's unlock never signs or binds for the transition again, so its kill switch expires unbound and becomes the death proof both abort with; a party holding every unlock may complete first and hand the swap over (`Wallet.accept_completed`); `seal` binds every input it can before failing |
| wallet crash | `sigil pay` killed after sealing but before (or while) writing the payment file lost the payment (or left a truncated file) | the payment is listed as completed until its file is written, atomically |

The last two chaos fixes make the code stricter than the models (rule 3 asks
more members before releasing; succession asks before signing), so the
verified properties still cover it.

## 4d. Durability and validator-limit evidence (tests, not proofs)

**Crash consistency of the Python store** (`tests/test_crash_sweep.py`, `tests/crash_sweep.py`,
`tests/test_durability_platform.py`). For SPEND, RELEASE, FREEZE, SETTLE, ADOPT and stamp redemption a
child process runs the operations against a SQLite connection that counts write statements (BEGIN, DELETE,
INSERT, COMMIT) and calls `os._exit` just before or just after the K-th one, for every K and both phases
(96 crash points: 12, 8, 4, 4, 4 statements for the first five scenarios and 16 for the stamp scenario,
times two). The store is reopened and must be exactly the state before the interrupted operation (crash
before COMMIT) or exactly the state after it (crash after COMMIT), compared with a deterministic baseline
run; every answered vote must still be in STATUS and re-askable, a conflicting request must raise
`Conflict` carrying that vote, and no `(sigil, gen)` may end with two tids. The stamp scenario pays with a
valid stamp, replays it, pays with it for a conflicting request, pays with a forged stamp and then with a
second valid one; after every crash the burn and the vote must be both present or both absent, a stamp
never redeems twice, and a retry with the same stamp is served when the crash came first. A torn-WAL test
truncates the write-ahead log at about 100 offsets around every commit frame and checks each prefix opens
to the state after the last commit wholly inside it. The SPEND, SETTLE and stamp sweeps are also run on a
store in the `journal_mode=DELETE`, `synchronous=EXTRA` fallback (`SIGIL_CRASH_JOURNAL=delete`). Nine
in-memory mutants (`MUTANTS` in `crash_sweep.py`: records never persisted, answer before commit, a skipped
release, freeze or settle write, ADOPT writing membership before records, a non-atomic batch, a stamp burned
before the vote, a stamp burn never written) are each caught.

**Crash consistency of the Rust store** (`rust/sigil-witness/tests/crash_sweep.rs`, `crash_sweep_init.rs`,
`src/failpoint.rs`). Named failpoints, compiled in only with the non-default `failpoints` Cargo feature (a
self dev-dependency, so `cargo test` and `clippy --all-targets` have them and `cargo build` does not),
sit at every store write and commit: before and after a batch is queued, at the start of a commit, after
each batch is inserted, immediately before and after `txn.commit()`, after the writer publishes
durability, after the handler's wait, when a stamp is redeemed in memory, and at each step of `init-store`,
`keygen` and the stamp-key sidecar. The sweep re-executes the test binary as a child that runs one golden
script from `tests/vectors.json` (rotation, compaction, succession, gossip, limits and stamps: 16
witnesses under test, covering SPEND, RELEASE, FREEZE, SETTLE, ADOPT, rotation and succession steps,
standby operations and stamp redemption) through the real routers and aborts the process at the N-th hit
of a failpoint, for every point. Three crash models: **kill** (process abort; the OS keeps what was
written), **lose** (a `StorageBackend` wrapper holds redb's writes until `sync_data`, and at the crash drops
everything not synced: a power cut) and **random** (as lose, but a seeded, partly torn, 512-byte-granular
subset of the unsynced writes survives; two seeds). redb 2.6 here commits in one phase: the new commit slot
is chosen by checksum, so a crash inside the commit leaves the previous slot valid, and an `fdatasync` per
commit (macOS: `F_FULLFSYNC` through `File::sync_data`) makes it durable; lose and random mimic exactly that
contract, with failpoints also inside the backend (`backend:write`, `before_sync`, `after_sync`). After
each crash the store is reopened and must (1) equal the fold of the first K whole submitted batches (no
partial multi-row update, nothing out of order), (2) have K at least the sequence number of the last reply
the client received (no answered vote lost, so no reply before durability), (3) accept the rest of the
script with the reference's answers, and (4) end equal to an uninterrupted run. Result: kill 1,078 crash
points over the 16 witnesses, lose 1,027 over 6 (one per script), random 2,054 (two seeds), all legal
(about 300 s on one core for the three sweeps; `SIGIL_CRASH_FULL=1` runs lose and random over every
witness). `init-store` (witness, stamps, adopt, standby, standby with wait) and `keygen` are crashed at
103 points plus the keygen points through the real binary: the store is built in a temporary path and renamed,
the directory is flushed, and every outcome is either no store (refused, rerun) or a complete one. Eight
mutants are each caught: `reply_before_commit` (the handler skips the wait), `nopersist_records`,
`none_durability` (`Durability::None`), `skip_fsync` (sync is a no-op, lose model: redb reports a corrupt file),
`two_txns` (a batch split in two transactions), `skip_freeze_write`, `stamp_split` (burn in its own batch
before the vote) and `stamp_not_persisted`; the init sweep catches `init_in_place` and `key_not_atomic`
(key written in place). `release_build_has_no_failpoints` builds the daemon without the feature and
fails if any failpoint name or `SIGIL_FP_` is in the binary.
Two faults of the harness itself, found while looking into one failure of the random sweep under heavy load
(whose output was not kept, so which of them it was, if either, is not known): an abort on the writer thread
could cut the child's record of its replies in half, which the check then failed to parse (Linux ends a
write early when the process is killed under it: measured, 4 of 300 aborts during 600-byte appends), and the
simulated power cut left the other threads running, so a commit under way could still write and sync after
it. A failpoint now waits for the record being written, and nothing reaches the file after the cut
(`an_abort_waits_for_the_answer_being_logged`, `nothing_reaches_the_disk_after_the_power_is_cut`). Audit result: no handler answers before the
commit is durable (every wire handler waits for the last queued sequence); only `GET /v0/info`, `/v0/charters`
and `/v0/proofs` read memory without waiting, and they carry no votes. The sweep found, and both
implementations now fix, a stamp burned in a separate commit from the vote it paid for (a crash between
them burned the stamp without serving the request), and key and sidecar files with no directory flush or
a half-written window.

**The stamp promise.** At most once: a stamp is burned in the same transaction as the vote it pays for (or
alone when the request is refused: a refused request still pays, docs/WIRE.md), so it can never be redeemed
twice across a crash and a crash before the commit leaves it unspent for a retry with the same stamp. It is
not exactly once: a stamp whose reply is lost, or whose request was refused, is gone (the wallet spends
stamps before sending).

**SIGKILL bursts against the real binaries** (`tests/integration/test_crash_burst.py`). The Rust
`sigil-witness` and the Python `witnessd` are each SIGKILLed at a random moment during eight
concurrent threads sending two conflicting SPENDs per sigil, restarted on the same store, for several
seeds and kill cycles (`SIGIL_CRASH_SEEDS`, `SIGIL_CRASH_CYCLES`). Every vote a client received must
still be in STATUS byte for byte, and asking again yields exactly one vote per sigil. This sharpens
the chaos harness's S5 (which kills on a schedule under a wallet workload). The Python `nopersist`
mutant is caught by default; the Rust `nopersist` and `noawait` (reply before commit) mutants with
`SIGIL_CHAOS_RUST_MUTANTS=1`.

**What this does not establish.** Kill sweeps leave the operating system's page cache intact; the
lose and random models are an emulation of the storage contract, not a drive: they show that redb and
SQLite are used correctly given honest `fsync` semantics, not that a filesystem or drive honours them.
The Python torn-WAL test emulates losing an unsynced tail. SQLite is not run on a lossy file layer;
its durability rests on `journal_mode=WAL` with `synchronous=FULL` (or the DELETE and EXTRA fallback),
which `sigil/durability.py` now reads back at open and refuses to start without. macOS: the code issues
`F_FULLFSYNC` (Python `fcntl`, redb through std) and sets `PRAGMA fullfsync`. The Python branches are pinned with mocked `sys.platform`
and `fcntl` (`tests/test_durability_platform.py`) and the unmocked primitives are tested by `tests/test_durability_darwin.py` and
`rust/sigil-witness/tests/file_flush.rs`, which run in the `macos` job of `.github/workflows/test.yml` (store, durability and TLS-name
tests of both languages on `macos-latest`). That job could not be run where this was written (Linux only), so **no result exists yet**; what
was checked by reading: std's `File::sync_all` and `sync_data` are `fcntl(F_FULLFSYNC)` on Apple targets and redb 2.6.4 calls `File::sync_data`
for `Durability::Immediate` (it uses `F_BARRIERFSYNC` only for `Eventual`, which the store never uses). Production witnesses are Linux only
(docs/OPERATOR_TESTNET.md). Multi-witness behaviour is not swept.

**Validator limits** (`tests/test_validator_limits.py`, `tests/test_fuzz_validate.py`): each limit in
docs/V1_SCOPE.md 5.1 is checked on real dossiers (and that it fires before signature work), and
adversarial shapes run on synthetic dossiers with real ids: a 960-node wide diamond (32**30 paths) is
verified once per node, a chain past Python's recursion limit is walked iteratively, duplicated
references and a 100,000-deep nested body give `InvalidDossier`. The fuzzer now also inflates
dossiers (many inputs, outputs, votes, junk transitions, charter chains) under tight limits.

## 4e. Desk advertisements, order commitments and refunds (tests, not proofs)

Evidence for PAID_STAMPS section 15; none of it is a formal model.

* **Signed advertisement** (`tests/test_desk_advert.py`, 17 tests): a man in the middle proxy rewrites `GET /v0/info` between the buyer and a real witness
  server. Refused, with nothing sent to the attacker's desk and the other witness bought from as usual: a swapped desk under the
  genuine signature, a swapped stamp key, a lengthened validity, an advertisement signed by a stranger's key, one witness's advertisement
  shown as another's, five malformed `desk_auth` values, a witness the charter does not name, a capture replayed after `expires`,
  a future date, an over-long validity, and a stripped signature on plain http off loopback. The unsigned cases that are taken (https, loopback,
  `--allow-unsigned-desk`) are tested too, and a bad signature is shown not to be excused by any of them. The Rust witness signs the same bytes:
  `tests/vectors.json` `desk_advert` (Rust `desk_advert_signatures_match_reference`) and the four-witness mixed Rust and Python flow of
  `tests/integration/test_stamp_desk.py`, where the Python buyer verifies the Rust signature.
* **Commitments** (`tests/test_desk_commit.py`): every variant of an attacker's purchase (own blinded values with no, the buyer's, reversed or
  forged `commitments`) is refused before the desk binds anything, and the buyer's own purchase then succeeds.
* **Refunds** (`tests/test_desk_refund.py`, 16 tests): a paid purchase whose witness is down is refunded in full and signs nothing afterwards; the
  refund is idempotent, goes only to the first address and needs the bound blinded list; a delivered purchase is not refunded and still re-delivers;
  a payment shown after the grace period is taken and refunded; bad addresses; a crash at **each** of the four `REFUND_CRASH_POINTS` (the desk restarted on
  its files, the payer asks again) leaves the payer paid back exactly once, the desk with nothing, and the purchase unable to sign; recovery alone finishes a bound
  refund; old refunds release their history; schema 1 databases are upgraded; the buyer (`refund-stamps`) refunds one desk of two while the other
  delivers, repeats a lost reply with the same address, and recovers a payment two desks never saw in time.
* **Mutants** (`tests/mutants.py`, run by `tests/test_mutants.py`): `advert1` (signature not checked), `advert2` (unsigned always taken), `advert3` (expiry
  ignored), `commit1` (memo not checked), `refund1` (a delivered purchase refundable), `refund2` (a refunded purchase still signs), `refund3` (a second address
  accepted); each makes its test fail.
* **TLS host names** (`tests/tls_name_cases.json`: 57 cases and a `server_names` table of 18 hosts, run by `tests/test_tls_names.py` and
  `rust/sigil-witness/tests/tls_names.rs`): no row carries an `expect_py` or `expect_rust` override any more.

* **Chaos on this head** (`--stamps`, seeds 1 to 10, then seed 10 alone and seed 2 twice more; `--tls`, seeds 1 to 10): `--tls` 10 of 10 with no violation (the known `swap-unfinishable`
  liveness entries only). `--stamps`: the first run of seeds 1 to 10, made while the buyer re-read every witness's `/v0/info` before each run, ended seed 10 with
  `STAMPS-paid-order-lost`: a faulty witness endpoint made the buyer skip that witness's desk and so not resume a paid order. That was a defect of this change, fixed by reading the
  advertisement again only when its signature is within 60 s of lapsing and otherwise judging the one held (`advert_needs_refresh`; two tests). The rerun (seeds 1 to 10) ended 9 of 10
  clean; seed 2 had `STAMPS-paid-order-lost`, `STAMPS-buyer-charged-wrongly` and `STAMPS-desk-income-mismatch` for one desk whose requests all ended "Remote end closed connection" through the
  final settle rounds. The fault counters show a desk killed and restarted armed with a crash point (`after_quote_insert`) that died at it after the harness's `chaos_tick` had stopped
  restarting desks (`heal_begin` sets `stop`; nothing in `settle` or `heal_begin` restarts a desk that is dead), so the desk was dead for the whole settle. **This is a reading of the counters, not a
  proof**: the process was not inspected before it was killed. It is a harness gap (`tests/integration/chaos/mode_stamps.py`, not edited here): `heal_begin` should restart every desk that is not running, with an empty
  environment. It would also explain the one unexplained unfinished order recorded in PAID_STAMPS section 13 (`--tls --stamps --bonds`, seed 1). Seed 2 alone twice more: clean both times. The literal command
  of the task, `--seeds 10 --stamps` (seed 10 only), and `--seeds 10 --tls`: clean.

What this does not show: a refund from a dishonest or dead desk (impossible); that two honest desks and a buyer agree under concurrent refunds and purchases
for one `purchase_id` beyond the per-purchase lock (the sweep is single-threaded, as the existing desk sweeps are); chaos runs with refunds (the chaos stamps mode does not call
`refund-stamps`).

### 4f. Late bind on the evidence of a seal: the chaos residual closed (SPEC §5.1 step 4a)

**The weakness.** A seal with exactly a quorum, one vote of it from a member later convicted of equivocation, loses its quorum
for a holder that discounts the convict (SPEC §3.6, `InvalidDossier: seal lacks a quorum of valid votes`). The honest members
that never saw the request could not bind it once the owner's authorisation had expired (§5.1 step 4), so neither the payee's
`reinforce_seals` nor the payer's `top_up_seals` could repair it: value validly sealed was undeliverable for good (chaos class
`known:seal-short-by-conviction`; every chaos mode; 41 entries in the 410 plain runs of "Chaos round 3").

**Candidates, evaluated.** *A, late votes for a bound transition, with evidence (chosen, in the form "an unbound member binds
on a seal of exactly this binding").* A re-vote of an *existing* binding after the expiry was always allowed; what was missing
is a member that holds nothing. *B, count the convict's vote for this seal* (rejected): Lemma 1 would still hold (two seals
overlap in at least *f* + 1 members, one honest, whatever is counted), so it is sound under at most *f* faulty members, but it
gives up what the discount is for: when the bound is exceeded (a home with *f* + 1 faulty members double-seals), the proofs of
equivocation that the double seal itself creates invalidate both seals at every holder that learns them. A rule that counts the
convicts' votes only when "the proof does not show a vote at this generation" is no better: the proof is about another
generation, and an undiscovered second vote is exactly the case. *C, rotate the convict out and re-seal* (rejected as the
fix): it needs the home to rotate (a bonded home cannot, a bond names its members), the authority's quorum, and it repairs
only after the fact; it still works where it is available, and the new members adopt the binding. *D, collect more than a
bare quorum before treating a payment as sent* (kept, `top_up_seals`): necessary at best, not sufficient (the member may be away
for longer than the authorisation). *E, the payer re-authorises the same transition with a later `expires`* (rule 1 allows it;
not chosen): it works only while the payer is online and holds the keys, and the payee cannot ask it to.

**What it is.** SPEC §5.1 step 4a: a SPEND request may carry `seal`; a member with no binding for the sigil binds, and votes for,
exactly the transition that a valid seal of its own constellation and version (at least *q* distinct members, no one discounted)
shows sealed at that input, whatever `unlock.expires` says. `Wallet.reinforce_seals` (which `receive` runs) sends the seal it
is replacing as that evidence.

**Safety argument and what backs each step.**

| Step | Claim | Backed by |
|---|---|---|
| 1 | Lemmas 1 and 2 and the theorem do not depend on expiry: they use only "an honest witness votes at most once per `(s, g)` and leaves a binding only by a death proof". | The models `Sigil.tla`, `SigilProofs.tla` (TLAPS), `SigilRotProofs.tla`, `SigilSuccProofs.tla` let an honest witness receive any authorised spend at any time: the late bind is one of their `Spend` steps with an extra guard. **TLAPS** for rotation and succession (`LateRefines`, §1e); `SigilLate.tla` (TLC, `MC_late`, `MC_late_big`) re-checks the `Sigil.tla` invariants with the authorisation's life explicit. |
| 2 | A late bind adds a vote for the one transition with a seal, never for a rival. | Lemma 1. Tests: `test_late_bind` (a second transition cannot use the first's seal; fresh authorisations of a rival give it fewer than *q* votes). |
| 3 | Rule 3's pledge release still holds: within the version it was decided in, a transition released by expiry has no honest holder and is never sealed; the late bind alone brings it back in no version. (A later version's ADOPT can revive it, §1e.) | **TLAPS**: `SigilWalletProofs.tla`, 354 obligations, `LateBind` added to the machine, `Inv` preserved for every *n*, *f* (one version; with ADOPT, `SpecRot`, only the two guard theorems); `SigilLateRotProofs.tla` (§1e) across versions, for the releasing version and earlier, and `SigilLateRotAll.tla` (§1e) for every later version too, under the guards listed there (a faulty member's forged evidence excepted); **TLC**: `SigilLateRot.tla` (`ReleasedVoteRevived`), `SigilLate.tla` (`ReleasedFree`, `ReleasedNotSealed`), `SigilExpiry.tla` with drifting clocks (`WalletClaim`, 152,999 states), `SigilWallet.tla` (`MC_wallet*` still hold). |
| 4 | The guard is tight: each clause is needed. | TLC mutants refuted: evidence of one Byzantine vote (`MC_late_thin_mutant`, `MC_expiry_late_mutant`, `MC_walletp_late_byz_mutant`), none (`MC_late_noguard_mutant`, `MC_walletp_late_any_mutant`), a seal of another transition (`MC_late_anytid_mutant`). *f* + 1 votes is sound too (`MC_late_fplus1`); *q* is the rule because it means "complete at this input". The seal's own fields (home, version, sigil, generation, tid) are tested one by one (`test_late_bind`, `late_bind.rs`, the vectors). |
| 5 | The stuck state exists and is escapable only with the rule. | TLC probes: `MC_late_witness_stuck` (reachable), `MC_late_nolate` (never repaired without the rule), `MC_late_witness` (repaired with it); real code: `test_undelivered_class` (the construction of the chaos entries, red on the old code, green now), `test_late_bind_daemons` (mixed home, real daemons). |
| 6 | Python and Rust agree byte for byte. | `vectors.json` `witness` script (21 late-bind steps replayed by `vectors.rs`), `late_bind.rs`, the daemons test with either implementation the member that was away. |
| 7 | The Rust state machine still refines the TLA+ one. | Proofs crate: `model_rust::spend_core` takes `sealed`; the Kani harness `spend_refines_tla_and_preserves_invariant` has it free; the breadth-first refinement search has a sealed expired SPEND in its alphabet (`refinement_bfs`); `mutants.py`: `late-bind-no-evidence` and `late-bind-seal-ignored` killed, `expiry-ignored` still killed. |

**What can still be stuck, and why.** A seal that fewer than *q* members the holder does not discount can still carry: an owner
that signed another transition or a later generation at members that held nothing (SPEC §4 rules 1 and 2 forbid it; the
wallet never does), so those members cannot vote for this transition; this is the one state in which a validly sealed
payment stays undeliverable for good, and it needs a faulty owner, not only a faulty member. Members that never come back (the model assumes eventual delivery), a lock `before t` that has
passed (the witness evaluates time locks at its own clock), and a stamped home whose payee has no stamps left. The harness names
the first as `known:seal-short-no-binder` (`run.classify_undelivered`: refusal exactly "seal lacks a quorum", every short seal had a raw
quorum that the conviction alone removed, every member answered STATUS, fewer than *q* non-convicted members bound to the
transition or unbound at a generation not above it, the convicted member a Byzantine one of the run); everything else is a failing
`payment-undelivered`. Against a home of witnesses from before this rule the request key is ignored: nothing is worse, a rotation
still repairs it (WIRE.md "Late bind evidence").

**Chaos, before and after** (product head: this change; one 4-core machine; `SIGIL_CHAOS_KEEP_FAILED=1`; before = the documented counts
of "Chaos round 3"). The old class `known:seal-short-by-conviction` fired in 5 of 186 plain runs (13 entries), 4 `--stamps` runs and
2 `--tls` runs (147 entries) of the earlier soak, and 41 entries over its 410 plain runs.

| Mode | Runs | `known:seal-short-*` or `payment-undelivered` | Late binds (harness-verified seal) | Other |
|---|---|---|---|---|
| plain, sweep 1 (seeds 21, 50, 86, 1 to 20, 22 to 30, 31 to 42, and seed 3 twenty times) | 63 | **0** | not counted yet (harness not taught) | 7 `S6b-bound-after-expiry` in 3 runs (seeds 50, 9, 41), see below; 65 `known:swap-unfinishable` |
| `--tls`, sweep 1 (seeds 1 to 20) | 20 | **0** | n/a | 2 `S6b` in 1 run (seed 8); 20 `known:swap-unfinishable` |
| `--stamps`, sweep 1 (seeds 1 to 20) | 20 | **0** | n/a | 4 `S6b` in 2 runs (seeds 8, 16); 3 `STAMPS-paid-order-lost` and 2 `STAMPS-desk-income-mismatch` in seed 10, see below; 24 `known:swap-unfinishable` |
| `--bonds`, sweep 1 (seeds 1 to 20) | 20 | **0** | 0 | none; 16 `known:swap-unfinishable` |
| plain, sweep 2 (new harness; seeds 21, 50, 86, 9, 41, seed 3 ten times, 1 to 17 except 3 and 9) | 30 | **0** | **6 in 3 runs** (seeds 50, 8, 10) | 8 `pledge-unsettled` (seed 11, see below); 45 `known:swap-unfinishable` |
| plain, sweep 3 (new harness, idle machine; seeds 21, 50, 86, 100 to 108, seed 3 nine times, 109 to 111) | 24 | **0** | **1** (seed 108) | 28 `known:swap-unfinishable` |
| reruns of the sweep 1 hits with the new harness: plain 50, 9, 41; `--tls` 8; `--stamps` 10, 8, 16; plain 11 three times | 10 | **0** | 2 (plain 50) | none |

*The `S6b` entries are the harness, not the product.* S6b (`invariants.py`: no honest founding member votes after the latest `expires`
any request for that binding carried) is the harness's reading of SPEC §5.1 step 4 and did not know step 4a. Every late bind is a
vote after the expiry, so the sweep 1 runs flagged each run in which a stuck payment was repaired (3 of its 63 plain runs). S6b now excuses a vote only if a request that reached
that member for that binding carried a seal that the harness itself verifies (`verify_seal`, against the final charter chains) as a seal of exactly
that `(sigil, gen, tid)`, constellation and version (`Observer.seal_log`, four self-tests in `test_undelivered_class.LateBindInvariant`);
the counter `late-binds` is in each run's `ops`. The mutants `noexpiry` (Python and Rust, with the guard patched in; since §5.8's veto it patches that out too) and the new
`lateanyseal` (any `seal` key is taken as evidence) are still caught by S6b (`NonVacuity`). The sweep 1 runs were not
replayable (a rerun of a seed is another schedule): their seeds, rerun with the new harness, were clean, and sweeps 2 and 3 (54 runs) and the reruns saw 9 late binds in 5 runs, every one backed by a valid seal.
*`STAMPS-paid-order-lost`, `STAMPS-desk-income-mismatch` (stamps seed 10): not the product.* The entry's own detail reads `loadavg: [8.9, 17.6, 22.1]`,
`settle-seconds: 210`, `settle-left: 4`: the harness gave up on a desk-side settle while a proof run and a test suite shared the machine; seeds 10, 8 and
16 rerun on an idle machine were clean. *`pledge-unsettled` (plain sweep 2 seed 11, 337 s):* the run overlapped a TLC sweep and a `cargo test`; the wallet had
re-authorised on every recovery pass (`now_minus_expiry: -1`) while the home's committee changed hands (dead-man period 4 s under load); three idle reruns of seed 11
(95 s, 84 s, 226 s) were clean of it. Neither reproduces, neither involves a seal. Not examined further.

Counts: the old class, 0 in 123 plain and 60 mode runs after, against about one run in 37 (13 entries in 5 of 186) before. What this shows: that
the repair runs and succeeds in the schedules the harness makes (9 late binds in 5 of the 60 plain runs with the new harness), and that no stuck payment of that shape appeared. What it does
not show: that the rate fell to zero (0 in 123 only bounds the rate below 2.4% at 95%); the old class showed in 2.7% of plain runs, so 123 runs would
have shown it with probability about 97%.

### 4g. The unexplained chaos entries re-examined: what the harness's own clock and loop can report

The entries: `STAMPS-paid-order-lost` (3) with `STAMPS-desk-income-mismatch` (2) at `--stamps` seed 10 (load average about 22)
and an older `STAMPS-paid-order-lost`; `pledge-unsettled` (8) at plain seed 11 (337 s run); one `bond-unclaimed`; one
`final-payment-failed` at plain seed 3; the original S6 hit. A seed does not fix the schedule, so none can be replayed. What was
done instead: list every place where the harness stops waiting, force each one, and soak with a run directory kept on failure.
No product code changed: nothing found here is a product defect.

**Where the harness gave up.** Each liveness class of the settle phase meant "not done when the harness looked": the pledge and
delivery passes stop at `liveness_bound` (150 s), the final payments 30 s later, the stamp resumes after `max(deadline, now) + 60 s`
and five rounds, the claim after 240 s; all with the fault phase's 1.5 s client timeout.

| Class | Forced how | Result |
|---|---|---|
| `STAMPS-paid-order-lost` + `STAMPS-desk-income-mismatch` | the first resume round given no time (client timeouts 0.02 s and 0.3 s), `--stamps` seeds 10 and 8, the second window switched off | both classes together (11 lost + 7 mismatches, 8 + 6): the mismatch is the same event, an order with a recorded payment that its desk has not been shown |
| the same, second window on | the same runs | 0 violations; 12 `harness:settle-gave-up`, `settle-left` 0 |
| `pledge-unsettled` | `--set liveness_bound=0.5` | plain seed 3 ended `pledge-unsettled` + `S3-value-not-accounted` with every member unbound past the expiry margin and no recovery attempt: one more pass frees it. With the second window: `harness:settle-gave-up` |
| `bond-unclaimed` | found by the soak (`--bonds` seed 29, run kept) | a harness defect that needs no load: below |

**`bond-unclaimed`: the settle loop stopped at the first "bond already spent".** A claimer is killed after the bond's home bound its
claim and before it finalised; its wallet keeps the claim as pending, and only that wallet can finish it (`recover-payment`). The
settle loop asked the three claimers in turn but stopped at the first that answered "bond already spent". In the kept run the
auditors had signed claim `8edcbb85` twice (k = 2), claimer `cl-2` held it pending with its pledge, and the loop asked `cl-1`.
Fixed: the loop asks every claimer before it stops. `test_chaos.BondsMode.test_a_claim_sealed_by_a_killed_claimer_is_recovered_at_the_settle`
builds that state on a real cluster; with the old `break` it fails with `bond already spent` and two settle steps. Whether the earlier
single `bond-unclaimed` was this state cannot be known (its run was not kept).

**The second window (`tests/integration/chaos/gaveup.py`).** After its normal time each settle step gets one more, patient window
(client timeout 10 s, `settle_extra` = 60 s times the load factor of up to four, at least ten passes or attempts; for claims five more
warps). Still wrong after it: the same class as before, a failure, now with the passes made and the
load. Done in it: `harness:settle-gave-up` with the class it would have been, counted in the summary and printed. It is excused from the
exit status only when the load average per CPU was at least 1.5; on an idle machine it fails the run, so a product that has become
slow is not hidden. Safety invariants are untouched. What it cannot tell apart: a product slowness that only shows under load from a
slow machine. Self-tests: `test_settle_gave_up` (fake wallets, fixed pass counts).

Also fixed: `op_mallory` crashed (`IndexError`, reported as an anomaly) when no member of the home answered.

**Soak** (one 4-core machine shared with other work, so "idle" was not idle: load average 5 to 30). It ran on the product code of
`5536ece`, with a second window of `liveness_bound` times the load factor, later shortened to `settle_extra`; no run entered it:

| Mode | Runs | Failures | `harness:settle-gave-up` |
|---|---|---|---|
| plain (seeds 1 to 52, 3 and 11 four more times each) | 60 | 0 | 0 |
| `--stamps` (1 to 30) | 30 | 0 | 0 |
| `--bonds` (1 to 30, before the claimer fix) | 30 | 1 `bond-unclaimed` (seed 29, above) | 0 |
| `--bonds` (29 and 1 to 29, after it) | 30 | 0 | 0 |
| plain under load (CPU burners, four runs at once, load average 18 to 70) | 20 | 0 | 0 |
| `--stamps` under the same load | 20 | 0 | 0 |

After the shorter window and the merge of the stamps and late-bind changes that followed: seeds 10, 8 and 29 plain, `--stamps` and
`--bonds`, 9 runs, no failure. The only other liveness entries were `known:swap-unfinishable`. No `S`-class violation or `uncertain` entry in any of them. Before the
change, about 30 more runs at load average 50 to 80 (plain, `--stamps`, `--bonds`) also showed none of the classes: load alone did not
reproduce them on this machine; only a shortened budget did.

**What is explained and what is not.** The `--stamps` seed 10 entries and the seed 11 `pledge-unsettled` fit the harness giving up
(the first says so in its own detail: 210 s, 4 orders left, load 22), and both are produced on demand by a short budget; the original
run directories are gone, so that each was this and not a stuck state is **inferred**. The older `STAMPS-paid-order-lost`: unexplained
(the dead-desk cause above and this one both give its signature). `final-payment-failed` at seed 3: **not reproduced**; its error was not
kept; a second window now separates a slow case from a refusal. The original S6 hit: **not reproduced, cause not found**; no timeout
of the harness can produce it (it compares the order of events, not their timing).

---

### 4h. Bounded handover evidence (SPEC §5.3, §5.4; tests, not proofs)

Padding in the unsigned parts of a handed-over authorisation pushed an honest member's STATUS reply past the 256 KiB a
client reads; a wallet that had lost its pledge then signed a second transition over the live one (shown on Python,
Rust and mixed daemons before the fix, `tests/integration/test_status_bounds.py`, which also compares the entry both
implementations keep byte for byte). ADOPT and STANDBY now store one entry per meaning in bounded form.
`tests/test_evidence_bounds.py` covers the minimal form, the reduction per kind, records stored by an earlier build,
and pins the two limits that remain (SPEC §4 rule 3b (c), (e)). Golden vectors: a padded handover to ADOPT and STANDBY,
and the minimal form of a multi-signature, hash and equivocation lock. Not covered: the Kani proofs and the TLA+ models
say nothing about this reduction (`classify_entry` and `select_evidence` are unchanged and run before it).

## 5. What is **not** verified (the honest gaps)

* **One seal per sigil under release certificates** is not proved as one theorem (SPEC §5.8, §1e): the veto and the history rule's two theorems are proved, their composition with rotation and succession is argued and model-checked on small instances. Members on builds without the history rule or the version condition, and final certificates stored before an upgrade, remain exposed. Three safety defects have been found in this rule; each was outside what the models and proofs of that time stated.
The results above concern the **witness protocol and its abstract model** under
**idealised cryptography**. None of the following is verified:

* **Rotation and succession are proved, but on abstract models.**
  `SigilRotProofs.tla` and `SigilSuccProofs.tla` prove safety for unbounded
  versions and sizes (§1b, §1c); the code is linked to them by conformance
  tests and golden vectors, not by a proof of the code itself. The liveness of
  succession (SPEC §5.5 L1–L3: the committee gates progress, no premature
  takeover under the stated timing, recovery after death) is argued, tested
  (`tests/test_succession.py`, `bench/interop.py`) and not proved.
* **Release certificates** (§1e): that a stored certificate is never followed by a seal is proved for all sizes; that no certificate names a sealed transition is proved for all sizes under the history rule; that the whole drop rule keeps one seal per coin is argued and checked on small instances only; a witness or standby member on a build without receipts still drops on a bare certificate and can be led to two seals.
* **A released pledge** is not revived in any later version (§1e, all sizes), given that the release left a certificate
  (SPEC §5.8), that every honest member of the later versions reads certificates, and that every honest standby member
  runs the MIRROR expiry check (WIRE.md "MIRROR expiry: mixed builds", "Release certificates: mixed builds").
* **Wallet logic** is model-checked on small instances (one parcel,
  ≤ 4 transitions, generations ≤ 2, `SigilWallet.tla`) and conformance-tested
  (§3b). **Only the guard** of SPEC §4 rules 3a/3b is proved for all sizes
  (§1d, `SigilWalletProofs.tla`, under the stated `Faithful` assumptions, also
  across a rotation or succession); the rest of the wallet (pledges, abort,
  crash recovery) is not, and is not composed with rotation in a model (W9 was
  found by a targeted test, not by a model; the release record's survival
  across a charter change is argued and proved only as a property of the count,
  and tested in `tests/test_byzantine_late_vote.py`). `select`/change computation,
  `issue`/`mint`, stamps, the HTTP `RemoteNetwork` and multi-parcel
  bookkeeping are only covered by the existing unit tests.
* **Swaps between two processes** (experimental, excluded from v1; `atomic_swap` warns). `swap.atomic_swap` runs both parties in one
  process. A real exchange also needs: checking exactly which of our inputs a
  proposed body consumes and that our change comes back (`_pays` checks only
  that we are paid); getting the counter-party's unlocks *before* releasing
  ours (otherwise a completed swap can be withheld: without them we cannot
  build a valid dossier for our output); and a way out when the counter-party
  never seals nor spends its own input — our sealed input is then held
  hostage indefinitely (fair exchange; no death proof ever exists). None of
  this is specified or implemented.
* **Cryptographic primitives**: BLAKE2b, Ed25519, RSA-FDH stamps, and canonical
  JSON encoding are assumed collision-free / unforgeable / unambiguous. The
  proof replaces them with opaque identifiers. (`mypy` on the core modules
  surfaces only `Optional`-narrowing noise, no new finding.)
* **Persistence / durability** (`sigil/store.py`): the SPEC §5 "durable before
  you answer" requirement is inspected by hand and tested (§4d: crash injection at
  every write point, SIGKILL bursts), not model-checked; SQLite and redb semantics
  and the disk's honouring of fsync are assumed, not verified.
* **Networking, the server, concurrency** (`sigil/server.py`, `sigil/gossip.py`,
  `witnessd.py`, the testnet): out of scope. The models deliver messages
  atomically as honest-witness actions.
* **The Rust witness and standby member** (`rust/`): **partly** checked against the
  formal model, and not proved as a whole ([VERIFY_RUST.md](VERIFY_RUST.md)). Kani proves that
  a *transcription* of the SPEND and RELEASE record logic refines the TLA+ steps; an exhaustive
  search of a small world checks that the shipped code behaves like it; harnesses on pure parts of
  the shipped code check the contested RELEASE and lone-survivor rules against the TLA+ guards,
  `verify_seal` by composition, and the JSON parser step by step and its loop (input of any length up
  to 2^40 bytes, with loop contracts; the values it builds, `from_utf8` and the pairing of the callee
  models with their harnesses are outside). FREEZE, ADOPT, stamps, gossip, the standby member, the server and
  persistence are checked only by tests: Rust tests, golden vectors and interop runs against the
  Python reference, and fuzzing of the parsers and record operations.
* **Liveness / availability**: only *safety* is addressed. Nothing here proves
  the protocol makes progress, resists censorship, or recovers funds in bounded
  time.
* **Bounds are bounds**: the TLC results hold only up to the instance sizes in
  the table; only the TLAPS theorems (§1, §1b, §1c) are size-free, and they
  are about abstract models of the witness and standby protocols.

"Bug-free" is therefore **not** claimed for any code. What is established is: the
single-version witness protocol's core safety theorem holds for all sizes under
the stated assumptions (machine-checked); several rotation/expiry/confirmation
properties hold on small instances (machine-checked, with mutation tests); the
real witness code refines the proved model on non-rotation schedules (tested);
two concrete safety-relevant bugs in the reference witness were found,
reproduced and fixed, with the fixed ADOPT model-checked; and the wallet's
pledge discipline is model-checked and conformance-tested, with ten wallet
bugs reproduced and fixed (§4b).

---

## 6. Reproducing

```sh
# TLAPS unbounded proof + all bounded TLC models with mutation tests (~8 min):
formal/check.sh
# The six opt-in modes below run only their own proofs and instances, none of the default run's.
# the rotation proof and its instances (~40 min), the succession proof and its instances (~20 min):
SIGIL_ROT_PROOF=1 formal/check.sh
SIGIL_SUCC_PROOF=1 formal/check.sh
# the late bind with rotation and succession, and release certificates (SigilLateRotProofs.tla, SigilLateRotAll.tla,
# SigilCertVeto.tla, SigilCertHistory.tla, SigilCertBlock.tla, MC_lrot*, MC_lrotp* and MC_lrotc*; ~20 min); its slow instances are opt-in:
SIGIL_LATE_PROOF=1 formal/check.sh
SIGIL_LATE_PROOF=1 SIGIL_TLC_EXTRA="MC_lrot_forge.cfg MC_lrot_promote.cfg MC_lrot_witness_revived.cfg MC_lrotp_2t.cfg" formal/check.sh
# further release-certificate instances, TLC only (MC_lrote*, MC_lrotf*, MC_lrotg*, MC_lrotm*, MC_lroth*, MC_certh*):
SIGIL_CERT_CHECK=1 formal/check.sh
# one seal per sigil with release certificates (SigilCertSafety.tla, MC_certsafe*):
SIGIL_CERT_PROOF=1 formal/check.sh
# the wallet-guard proof (SigilWalletProofs.tla, 354 obligations) and its instances (~10 min):
SIGIL_WALLET_PROOF=1 formal/check.sh
# just the proof:
formal/check.sh            # (TLAPS runs only with no config args)
SIGIL_SKIP_TLAPS=1 formal/check.sh MC_rot.cfg MC_rot_mutant.cfg   # one TLC pair
SIGIL_TLC_EXTRA=MC_proofs.cfg formal/check.sh                    # + the 5-min non-vacuity run
SIGIL_SKIP_TLAPS=1 formal/check.sh MC_wallet.cfg MC_wallet_gen_mutant.cfg   # wallet model + a bug
SIGIL_TLC_EXTRA=MC_wallet_big.cfg formal/check.sh                # + the 5-min larger wallet instance

# conformance of the real witness, and the rotation regression tests:
python -m unittest tests.test_conformance
# succession: conformance of the real Witness/Standby/Network, unit and adversarial tests
python -m unittest tests.test_succession_conformance tests.test_succession tests.test_succession_wire
SIGIL_SUCC_SEEDS=60 SIGIL_SUCC_STEPS=80 python -m unittest tests.test_succession_conformance
SIGIL_CONFORMANCE_SEEDS=120 SIGIL_CONFORMANCE_STEPS=150 \
    python -m unittest tests.test_conformance.ConformanceTests

# the wallet: conformance of the real Wallet, and the open bugs (expected failures)
python -m unittest tests.test_wallet_conformance tests.test_wallet_findings
SIGIL_WALLET_SEEDS=80 SIGIL_WALLET_STEPS=80 python -m unittest tests.test_wallet_conformance

python3 -m unittest tests.test_crash_sweep tests.test_validator_limits

# integration suites on real processes (needs the Rust binary; ~20 min with the 180 s soak):
cargo build --release --locked --manifest-path rust/Cargo.toml
python -m unittest discover -s tests/integration -t .
SIGIL_SOAK_SECONDS=1800 python -m unittest tests.integration.test_soak     # a long soak
python -m tests.integration.chaos.run --seeds 1-70                        # a long chaos run
```

Tooling: TLAPS (tlapm 1.6.0-pre, bundling Zenon/Z3/Isabelle) and TLC
(tla2tools 1.7.4), both downloaded on first use into `~/.cache/sigil-tla`,
pinned and SHA-256-verified, over TLS. Linux x86_64 for the proof; TLC needs
only Java ≥ 11.

**Why tlapm is vendored, and how to re-vendor it.** tla2tools 1.7.4 is an
immutable upstream release (its jar still hashes to the pinned value), so it is
fetched from upstream. tlapm has no immutable release that can check these
proofs: `1.6.0-pre` is a rolling pre-release whose tarball upstream rebuilds in
place under the same URL (it has changed hash repeatedly, which broke
every machine without CI's cache). This repository therefore **vendors** one
exact build: a byte-for-byte copy of the upstream tarball is attached as a
release asset of this repository, and `formal/check.sh` pins it by SHA-256
(`TLAPM_SHA256`). `check.sh` tries the sources in `TLAPM_URLS` in order — the
vendored asset first, the upstream rolling URL second — and accepts a download
only if it matches the pinned hash; a mismatch is discarded and the next source
tried. If no source serves the pinned bytes, `check.sh` reports `TLAPS: FAIL`
and exits non-zero, so nothing unverified ever runs. On Linux x86_64 (the
platform CI runs on) a missing or mismatched prover is always a failure, never
a skip, so a green CI run always means the proofs were machine-checked by the
pinned build. Only an explicit `SIGIL_SKIP_TLAPS=1`, or a platform tlapm does
not support, skips the proofs, and the latter says so. CI's `actions/cache`
entry keeps the verified tarball between runs; the hash check runs on every
download regardless.

The vendored build is the one every proof in this repository was checked
with (CI's `formal`, `rotation-proof` and `succession-proof` jobs; §1b says
which later proof edits were checked only with a rebuilt tarball):

| | |
|---|---|
| upstream URL | `https://github.com/tlaplus/tlapm/releases/download/1.6.0-pre/tlapm-1.6.0-pre-x86_64-linux-gnu.tar.gz` |
| fetched | 2026-11-21 (pinned in commit `c31536c`); upstream no longer serves it |
| SHA-256 | `99db29f119cb6f43ffed653b212ba2d005e5bf8e242c53468876cb0d08da6bcc` |
| vendored as | release `tlapm-1.6.0-pre-99db29f119cb`, asset `tlapm-1.6.0-pre-x86_64-linux-gnu.tar.gz`, an unmodified copy of the tarball CI cached under key `tla2tools-1.7.4-tlapm-1.6.0-pre-99db29f119cb` |
| proves | SigilProofs 842, SigilRotProofs 3467, SigilSuccProofs 4208 obligations, all (the proofs as of vendoring; they have grown since, §1b and §1c) |

**Later upstream builds do not check these proofs yet.** The build upstream
served on 2026-12-29 (SHA-256
`0054c2791f2821bb7fab3707642a1939f4f4364687be174838cdc144edb633bb`, upstream
commit `7f1d135`) proves SigilProofs (842/842) and every TLC config of the
three `check.sh` runs behaves as expected with its libraries, but it fails
5–6 of the 3467 SigilRotProofs obligations and 8 of the 4208 SigilSuccProofs
obligations (still 3 with `--stretch 5`). Every failure is a `TypeOK'`
step that a nested `EXCEPT` update keeps a function in its type, e.g.
`lg' \in [Honest -> [Sigils -> SUBSET (Nat \X Tids)]]` (SigilRotProofs lines
1257, 1550, 1553, 1697, 1853; SigilSuccProofs lines 1550, 1856, 1859, 2008,
2009, 2169, 2967, 3068). Moving to a newer build means first splitting those
steps until the new prover checks them (strengthening, never weakening, the
proof), then re-vendoring as below.

To re-vendor (to take a newer build; never needed just because upstream
rebuilt, since the vendored copy stays):

1. Download the upstream tarball into an empty directory, record its
   SHA-256 (`sha256sum`), the date, the `Last-Modified` header, and the
   upstream commit (`tlapm/bin/tlapm --version`, and `git ls-remote --tags
   https://github.com/tlaplus/tlapm 1.6.0-pre`).
2. Set `TLAPM_SHA256` in `formal/check.sh` (and `TLAPM_VERSION` /
   `TLAPM_ASSET` if upstream renamed them). The vendor tag is derived as
   `tlapm-<version>-<first 12 hex digits of the hash>`.
3. Re-prove every proof module with the new build (`TLA_CACHE=<fresh dir>`
   so the old build cannot be reused): `formal/check.sh` (SigilProofs),
   `SIGIL_LATE_PROOF=1 formal/check.sh` (the late-bind modules),
   `SIGIL_ROT_PROOF=1 formal/check.sh`, `SIGIL_SUCC_PROOF=1 formal/check.sh`
   and `SIGIL_WALLET_PROOF=1 formal/check.sh`. All must check
   with no failed obligation and every TLC config as expected; a prover change
   that fails one is a finding to investigate, never a reason to weaken a
   proof.
4. Create a release of this repository with that tag and upload the exact
   tarball, unmodified, under the asset name (e.g. `gh release create
   tlapm-1.6.0-pre-<hash12> <tarball> --prerelease`), then check that
   downloading the asset URL yields the same SHA-256. Never delete an older
   vendor release: old commits pin it.
5. Update the cache key in `.github/workflows/test.yml` (every
   `tla2tools-…-tlapm-…-<hash12>` key, one per formal job), update the table
   above, and commit the hash, the keys and the table together.
