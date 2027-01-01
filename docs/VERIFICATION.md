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
witnesses per version, sigils, transitions and generations: **3,468 proof
obligations, all checked by tlapm 1.6.0-pre with `--strict`**, none omitted.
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
(W9) or the top of the evidence (W12), FREEZE
and ADOPT with own-vote abstention. ADOPT reads the union of the snapshots of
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
candidate's own generation), or using the first sibling rule, is caught.

### 1c. Safety under constellation succession, unbounded (`formal/SigilSuccProofs.tla`)

`SigilSuccProofs.tla` proves the same safety theorems under rotation **and
constellation succession** (dead-man takeover, [SPEC §5.5](SPEC.md)), for any
number of charter versions, witnesses per version, successor-committee members,
sigils, transitions and generations, with keys re-used across versions and
committees: **4,209 proof obligations, all checked by tlapm 1.6.0-pre with
`--strict`**, none omitted, in about 16 minutes (970–994 s) from an empty
fingerprint cache on 4 cores; the whole `SIGIL_SUCC_PROOF=1 formal/check.sh`
run, with the base proof and the TLC instances, takes about 19 minutes.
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

---

## 2. What is model-checked exhaustively (TLC)

Each model is checked on a small instance; `*mutant*` / `*witness*` configs
**must** report a violation (so we know the checks have teeth). State counts are
from TLC 1.8.0 on 4 cores. All of these run from `formal/check.sh`.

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
| `MC_expiry` | `SigilExpiry.tla` | **owner-signed expiry** + the wallet unpledge rule: with drifting clocks and arbitrarily delayed requests, once the wallet drops a pledge the tid can never be sealed | n=4 q=3, skew 1, `max_skew` 2, time 0..7 | hold | 113,030 |
| `MC_expiry_mutant`, `MC_expiry_skew_mutant` | `SigilExpiry.tla` | witness ignores expiry / wallet margin `max_skew < 2·skew` | same | **violated (expected)** | — |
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
| `MC_wallet_witness`, `…_witness2` | `SigilWallet.tla` | non-vacuity: a payment completes after an abort / after an expired pledge is dropped | as `MC_wallet` | **violated (expected)** | — |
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
(W9) and the home handed over before the second transition sealed.

**W12, the payer's side (issue #85).** A payment B that *sealed* before a handover
in which every signer missed A's release was stuck too: B's seal does not kill A, a
candidate at a lower generation, so RELEASE refuses it, and the payer forgot A's
death proof once B was final. Receivers then could not deep-confirm B, nor any
payment built on it. With a committee both rounds of telling it (at the abort and
before B is mirrored) must be lost; without one a single outage is enough: a member
that bound A is down during the abort and the payment, and a rotation follows.

The wallet now keeps the death proofs of spent coins (`Wallet.retained`, apart from
`aborted`, which is about coins it holds; SPEC §4 rule 9) and presents them when it
hands a payment over: `Wallet.hand_over` for the first time (only for coins whose
home changed version since) and, with `again=True`, for a resend. Once the history is
pruned (`Wallet.handed_over`, which `pay` calls once the payee accepted),
`Wallet.present_releases` (CLI: `resend PAYMENT_FILE`) takes the payment file,
which may be that of a later holder's payment. `deep_confirm` presents the
confirming wallet's own proofs, which covers a coin that comes back to its spender
and `accept_completed`. A swap party can also resend before it accepted the swap that
the other party completed: the proof is then still in `aborted`, and the file shows that
the coin is spent (`Wallet.kept_proofs`). No witness or standby rule, and no format on the wire or in
the dossier, changed. Tests: `tests/test_retained_proofs.py`; over HTTP with Rust
and Python members in `tests/integration/test_rotation.py` and `test_succession.py`.

A proof is never dropped. An earlier version of this change dropped it once a quorum of
the members (and of the committee) had shown that they hold A's release. Review found
that unsound: RELEASE accepts any death proof from anyone, so a counterparty can release
A with evidence from *its* home. The members then hold a release, but not one that
adopters can verify if they do not know that home's charters; they drop it, and the coin is
contested again (`test_a_counterpartys_proof_at_the_members_is_not_ours`). STATUS does not
show which proof a member holds. That every member is bound to B, or holds it settled, is no
better a reason (`test_a_settled_record_is_no_reason_to_drop`). A checkpoint that holds the
coin would be, but no public call shows its set.

*Limits.* (1) The payer must be online, and willing, after the handover: nobody else
holds the proof. A payee who passed the coin on must ask whoever paid it, and the
payment file it passes back shows that payer all later history. (2) Coins that a wallet
from before this change finalised have lost their proofs; if contested, they stay so. An
older wallet that opens and saves a newer wallet directory drops them as well. (3) What is
kept grows without a cap: one entry for each of the wallet's own aborts of a coin it later
spent, never for a payment without an abort. An entry is 2 to 3 KB for four members (the
proof is at most 128 KiB) and a coin has at most 15. `state.json` holds them all and is
rewritten on every save. (4) Presenting proofs is bounded per process, not overall. One call
(`hand_over`, `present_releases`, or a `deep_confirm` of the wallet's own coins) begins no
further exchange with a member or standby member that did not answer a STATUS or has used up
10 s (`PRESENT_BUDGET`). An exchange takes at most 20 s at the default timeout, so each slow
process costs at most 30 s, for any number of coins: 60 s for one member and one standby
member. A process here is an address the directory lists, whatever key it claims (one
listed under two addresses counts twice). It cannot use up the time of the others. Not
included: connecting, once per call, to listed processes that were not reached before,
and the STATUS calls of `deep_confirm` itself (one per coin and member, as before),
which have no overall bound. The price: a RELEASE is sent only if the STATUS and the
gossip of the charters before it took less than 10 s together, so a process that always
needs 5 s or more for an exchange is never given a proof. One just below that gets one
proof per call. Coins not confirmed yet go first, the order is otherwise random (also of
the proofs of one coin), and the charters are sent once per call, so repeating a resend
gets every proof to every faster process in time, but with no fixed number of calls.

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
a boolean flag); a reply of another version, or one without the fields, keeps
the pledge. More than *f* distinct member keys reporting `frozen`, or more than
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
`integration` job runs all three (with a 180 s soak), and `chaos.yml` runs a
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

They found nineteen bugs (and a second round eight more, below), none of them a safety violation of the witness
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

## 5. What is **not** verified (the honest gaps)

The results above concern the **witness protocol and its abstract model** under
**idealised cryptography**. None of the following is verified:

* **Rotation and succession are proved, but on abstract models.**
  `SigilRotProofs.tla` and `SigilSuccProofs.tla` prove safety for unbounded
  versions and sizes (§1b, §1c); the code is linked to them by conformance
  tests and golden vectors, not by a proof of the code itself. The liveness of
  succession (SPEC §5.5 L1–L3: the committee gates progress, no premature
  takeover under the stated timing, recovery after death) is argued, tested
  (`tests/test_succession.py`, `bench/interop.py`) and not proved.
* **Wallet logic** is now model-checked on small instances (one parcel,
  ≤ 4 transitions, generations ≤ 2, `SigilWallet.tla`) and conformance-tested
  (§3b) — not proved for all sizes, and not composed with rotation (W9 was
  found by a targeted test, not by a model). `select`/change computation,
  `issue`/`mint`, stamps, the HTTP `RemoteNetwork` and multi-parcel
  bookkeeping are only covered by the existing unit tests.
* **Swaps between two processes.** `swap.atomic_swap` runs both parties in one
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
  you answer" requirement is inspected by hand, not model-checked; crash/restart
  interleavings and SQLite semantics are not verified.
* **Networking, the server, concurrency** (`sigil/server.py`, `sigil/gossip.py`,
  `witnessd.py`, the testnet): out of scope. The models deliver messages
  atomically as honest-witness actions.
* **The Rust witness and standby member** (`rust/`): checked only against the
  Python reference by golden vectors and interop runs in their own CI job, not
  against the formal model.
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
pledge discipline is model-checked and conformance-tested, with ten open
wallet bugs reproduced (§4b).

---

## 6. Reproducing

```sh
# TLAPS unbounded proof + all bounded TLC models with mutation tests (~8 min):
formal/check.sh
# + the rotation proof and its instances (~40 min), the succession proof and its instances (~20 min):
SIGIL_ROT_PROOF=1 formal/check.sh
SIGIL_SUCC_PROOF=1 formal/check.sh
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
with (CI's `formal`, `rotation-proof` and `succession-proof` jobs):

| | |
|---|---|
| upstream URL | `https://github.com/tlaplus/tlapm/releases/download/1.6.0-pre/tlapm-1.6.0-pre-x86_64-linux-gnu.tar.gz` |
| fetched | 2026-11-21 (pinned in commit `c31536c`); upstream no longer serves it |
| SHA-256 | `99db29f119cb6f43ffed653b212ba2d005e5bf8e242c53468876cb0d08da6bcc` |
| vendored as | release `tlapm-1.6.0-pre-99db29f119cb`, asset `tlapm-1.6.0-pre-x86_64-linux-gnu.tar.gz`, an unmodified copy of the tarball CI cached under key `tla2tools-1.7.4-tlapm-1.6.0-pre-99db29f119cb` |
| proves | SigilProofs 842, SigilRotProofs 3467, SigilSuccProofs 4208 obligations, all |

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
   so the old build cannot be reused): `formal/check.sh`, `SIGIL_ROT_PROOF=1
   formal/check.sh` and `SIGIL_SUCC_PROOF=1 formal/check.sh`. All must check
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
