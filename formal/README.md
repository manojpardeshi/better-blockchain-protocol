# Formal model of the Sigil witness protocol

`Sigil.tla` is a TLA+ specification of the witness protocol (docs/SPEC.md §3.9, §5.1, §5.2) over one or more constellations, including attacker-run ones. TLC exhaustively checks bounded instances of its §8 safety invariant. `SigilProofs.tla` supplies the separate unbounded TLAPS proof of the safety theorem and its lemmas. The runner also checks models of rotation, succession, checkpoint compaction, expiry, deep confirmation and the wallet.

```
formal/check.sh                         # base TLAPS proof and all default TLC configs
formal/check.sh MC.cfg                  # one TLC config; no TLAPS proof
SIGIL_SKIP_TLAPS=1 formal/check.sh      # default TLC configs without the proof
SIGIL_ROT_PROOF=1 formal/check.sh       # rotation proof and its TLC instances only
SIGIL_SUCC_PROOF=1 formal/check.sh      # succession proof and its TLC instances only
SIGIL_WALLET_PROOF=1 formal/check.sh    # wallet-guard proof and its TLC instances only
SIGIL_LATE_PROOF=1 formal/check.sh      # late bind under rotation and certificates: proofs and their TLC instances only
SIGIL_CERT_CHECK=1 formal/check.sh      # further release-certificate TLC instances only (no proof)
SIGIL_CERT_PROOF=1 formal/check.sh      # one seal per sigil with certificates: the proof and its TLC instances only
```

Run these commands from the repository root. `check.sh` downloads `tla2tools.jar` v1.7.4 and, when needed, the pinned `tlapm` 1.6.0-pre build into `~/.cache/sigil-tla/` (override with `TLA_CACHE`). Both downloads are checked against SHA-256 hashes; neither is committed. It needs Java 11 or later and curl, and it verifies TLS using the system CA bundle. The proof runner supports Linux x86_64; on other platforms the default command reports that it skipped TLAPS, so a successful TLC run there does not establish that the proof was checked. Some TLC configs use the TLAPS standard library and may still download the `tlapm` archive when the proof is skipped. The opt-in modes do not repeat the default proofs or configs. CI runs the default command in the `formal` job and the six opt-in modes each in its own job (`rotation-proof`, `succession-proof`, `wallet-proof`, `late-bind-proof`, `certificate-check`, `certificate-proof`) in `.github/workflows/test.yml`; only all seven together are the whole check. Each run ends with the time every step took, longest first.

The runner selects each TLC module by config prefix: `MC_multi*` uses `MC_multi.tla`, `MC_proofs*` uses `MC_proofs.tla`, `MC_rot*` uses the rotation modules, `MC_ckpt*` uses `MC_ckpt.tla`, `MC_succ*` uses the succession modules, `MC_expiry*` uses `SigilExpiry.tla`, `MC_late*` uses `MC_late.tla` (`SigilLate.tla`), `MC_lrote*`, `MC_lrotf*`, `MC_lrotg*` and `MC_lrotm*` use their own modules, other `MC_lrot*` use `SigilLateRot.tla` or the modules named below, `MC_deep*` uses `SigilDeep.tla`, `MC_certsafe*` uses `MC_certsafe.tla`, `MC_walletp*` uses `MC_walletp.tla` (the wallet-guard proof), `MC_walletrot*` uses `MC_walletrot.tla` and `MC_wallet*` uses `MC_wallet.tla`; unmatched configs use `MC.tla`. See `module_for` in `check.sh` for the precise mapping, including witness and three-version variants. Configs named `*mutant*` or `*witness*` must find an expected counterexample; the other configs must pass.

The next two sections describe the original `Sigil.tla` model specifically. The other models and proofs cover additional rules and assumptions.

## What is modelled

| Element | Model |
|---|---|
| Constellations | a set `Cons`. `Members[c]` is c's charter (one version, disjoint across constellations), `Quorum[c]` its q. Every witness is `Honest` or `Byz`. A constellation may be entirely Byzantine: a **rogue** constellation that the attacker created and that sits in the registry |
| Homes | `Home[s]` is a fixed constant. The sigil id commits to its home (§3.2), so nobody can make a sigil appear to have another home. Every home must satisfy the fault bound (`q = n − f`, at most f Byzantine members), as §8 assumes. Rogue constellations home no sigil of the model |
| Sigils / transitions | finite sets. `header[t]` is a non-empty set of `<<sigil, gen>>` with distinct sigils. A header may mix sigils of different homes. It is chosen in `Init` from `HeaderSpace` and stays fixed afterwards |
| Owners | fully adversarial. Every owner authorises every transition, so any spend request can reach any honest witness at any time, in any order |
| Honest record | `gen[w][s]`, `bound[w][s]` (Record.gen / Record.tid) |
| Votes | the tuple `<<c, w, s, g, t>>`, carrying its constellation c (w ∈ `Members[c]`), in a global, monotone set `votes`. It is public, as with STATUS (§5.3) |
| Seals | `SealedBy(c, s, g, t)`: ≥ `Quorum[c]` members of c voted. Any constellation, a rogue one included, can produce such a seal for any sigil. Holders accept only `Sealed(s, g, t) = SealedBy(Home[s], s, g, t)` (§6 rule 4), and *complete* is defined with it |
| `Spend(w,s,t)` | exactly §5.1 step 4, plus step 2: w serves only sigils homed at its own constellation. Stale `g < gen` is rejected; `g > gen` while bound is rejected; `g > gen` while unbound jumps and binds; `g = gen` while bound elsewhere is a Conflict; otherwise bind and vote. A rejection or Conflict changes no state, so it is modelled as the action being disabled |
| `Release(w,s)` | §5.2. It needs a bound tid and a **valid death proof** (§3.9) for that tid on **any** input `[s', g]` of its header (not necessarily `s`, and possibly homed at another constellation than w's). The proof is either kind `seal` (a seal for one other tid at `(s', g)`) or kind `votes` (≥ q distinct members of one constellation voting for other tids at `(s', g)`). **The seal or votes must come from `Home[s']`**: the fixed rule, where the proof carries the target's `{home, lock, salt}` and the witness checks `sigil_of(...) = s'` and the constellation. Byzantine votes count |
| Byzantine witnesses | sign any vote for themselves, under their own constellation, for any sigil, never for others (crypto is abstracted to unforgeability) |

**Mutation flags** (each must be caught by TLC):

* `AnyProof`: Release needs no death proof at all.
* `AnyConstellationProof`: a death proof's seal or votes may come from **any** constellation in the registry, not only from the home of the sigil it names. This is the behaviour of the implementation before the fix, and it allowed a real double spend (see below).

**Invariants checked:**

* `Safety` (the §8 theorem): for `t1 ≠ t2` that are both *complete* (every `[s,g]` in the header has a home seal for that tid at `g`), `SigilsOf(t1) ∩ SigilsOf(t2) = {}`.
* `HonestNoEquivocation`: an honest witness never votes for two tids at the same `(s, g)`, and only votes on sigils homed at its own constellation.
* `OneSealPerGen` (Lemma 1, home seals) and `DeathProofsSound` (Lemma 2: a transition with an acceptable death proof is never complete).
* `TypeOK`.

### Eager vs. lazy Byzantine votes

With `ByzEager = TRUE`, every vote a Byzantine witness could sign (rogue members included) exists from the initial state. This is the strongest adversary and is a sound reduction. `Spend` never reads `votes`, and the `Release` guard and `Complete` are monotone in `votes`. So every behaviour in which Byzantine votes are added lazily is matched step for step by the eager one, with a superset of votes, and any Safety violation carries over. `MC_lazy.cfg` cross-checks this: on a smaller instance, it runs the explicit `ByzVote` action, where Byzantine witnesses add votes one at a time.

## What is abstracted away

* **Cryptography:** hashes, Ed25519 and tids are replaced by identifiers, and signatures by "only `w` can create `w`'s vote". The binding of a sigil id to its home (`sigil = H(home, lock, salt)`) is the constant map `Home`.
* **Locks, unlocks, stamps and time:** §5.1 steps 1 and 3. The owner is adversarial and signs everything, so for safety these checks only remove behaviours.
* **Rotation:** `Sigil.tla` does not model FREEZE/ADOPT (§5.4), multiple charter versions or the contested state; each constellation has a single charter version in this model. Separate rotation and succession proofs and TLC instances cover these rules (see below).
* **Holder validation (§6):** conservation, the outputs and the body are not modelled. *Complete* is defined directly on home seals, as in §8.
* **Network:** messages are delivered atomically, as an honest witness's action. Loss, delay and reordering are covered because any action may fire at any time or never.
* **Bounded generations:** headers use `0..MaxGen`. A release at `MaxGen` moves to `MaxGen+1`, where nothing can bind any more.

## Historical `Sigil.tla` instances and results

These measurements cover the original seven TLC configs only. They were recorded with TLC v1.8.0 on 4 cores, Java 21 and `-workers auto`; the current runner pins TLC v1.7.4 and runs many more default configs plus the base TLAPS proof. Treat the state counts and times below as historical, not expected output or duration for a current `formal/check.sh` run.

Single constellation: N = 4 (3 honest + 1 Byzantine), q = 3, so f = 1. Multi-constellation (`MC_multi.tla`): C = {h1, h2, h3, z1} (q = 3, f = 1), D = {h4} (q = 1, f = 0), and a rogue R = {r1}, all Byzantine, which can produce an R seal for any `(s, g, t)`.

| Config | Instance | Result | Distinct states | Generated | Depth | Time |
|---|---|---|---|---|---|---|
| `MC.cfg` | 3 sigils, 4 hand-picked transitions (`MC.tla`: same-generation conflict, multi-input death proof, release to generation 1, jump to generation 2), gens 0..2, eager Byzantine votes | **all invariants hold** | 46,932 | 609,739 | 21 | ~40 s |
| `MC_all.cfg` | 2 sigils, 3 transitions, **every** header assignment (15³ = 3375 maps), gens 0..2, eager Byzantine votes, symmetry on witnesses, sigils and tids | **all invariants hold** | 687,546 | 5,984,259 | 25 | ~175 s |
| `MC_lazy.cfg` | 2 sigils, 2 transitions, every header assignment, gens 0..1, **explicit `ByzVote`** | **all invariants hold** | 516,656 | 6,091,024 | 22 | ~60 s |
| `MC_mutant.cfg` | `MC.cfg` with `AnyProof = TRUE` (Release accepts any proof) | **Safety violated** (expected) | ~60–90k when found | ~0.4M | 8–10 | ~8 s |
| `MC_multi.cfg` | constellations C, D, R. The `MC.tla` transitions with a, b homed at C and c homed at D, so t3 and t4 span two constellations; gens 0..2, eager Byzantine votes (z1 and r1) | **all invariants hold** | 3,662 | 36,861 | 15 | ~5 s |
| `MC_multi_all.cfg` | constellations C, D, R; s1 homed at C, s2 at D, 3 transitions, **every** header assignment (3375 maps), gens 0..2, eager Byzantine votes, symmetry on C's honest witnesses and tids | **all invariants hold** | 60,240 | 363,168 | 17 | ~20 s |
| `MC_multi_mutant.cfg` | `MC_multi.cfg` with `AnyConstellationProof = TRUE` | **Safety violated** (expected) | ~8–9k when found | ~0.12M | 8–9 | ~4 s |

The historical seven-config run took 5 min 11 s wall clock on a loaded 4-core container. On the same machine the pre-constellation model needed ~130 s for `MC_all`, so the generalisation cost about 30% per state in that experiment; state counts of the single-constellation configs were unchanged. A 3-sigil version of `MC_all` (gens 0..1, 26³ header maps) did not finish within 10 minutes, so it is not included. `MC_multi.cfg` has fewer states than `MC.cfg` because sigil c is served by a single witness. As a sanity check, temporary probe invariants confirmed that under the fixed rule the cross-constellation paths are live: h4 releases c at D using C's seal on `(b,0)` as death proof for t3, and t4 (a at C, c at D) can become complete.

### Mutation counterexample (`MC_mutant.cfg`)

TLC finds the following 7-step trace. z1 is Byzantine and has signed everything.

1. h1 and h2 vote `t2 = {(a,0)}`. With z1, `t2` is **complete**.
2. h3 jumps `a` to generation 1 and votes `t4 = {(a,1),(c,2)}`.
3. h1 and h2 jump `c` to generation 2 and vote `t4`. With z1, `(c,2)` is sealed for `t4`.
4. h1 **releases `a` without a valid proof** (the mutation): `t2` has no death proof, because it is sealed. h1 then votes `t4` at `(a,1)`.
5. `t4` is now complete as well, so sigil `a` is consumed by both `t2` and `t4`.

Under the real Release rule, step 4 is impossible: no death proof for `t2` can exist, because `(a,0)` has only z1 voting against `t2`. This is the honest-intersection argument of §8, case g₁ < g₂.

### Rogue-constellation counterexample (`MC_multi_mutant.cfg`)

This is the real double spend that the single-constellation model could not express. TLC finds a 6-step trace (the exact interleaving can vary between runs with several workers):

1. h1 and h2 vote `t2 = {(a,0)}` at C. With z1, `t2` is **completely sealed by a's home**.
2. h4 jumps `c` to generation 2 and votes `t4 = {(a,1),(c,2)}`. D's quorum is 1, so `(c,2)` is sealed for `t4`.
3. h3 jumps `a` to generation 1 and votes `t4`.
4. h1 **releases `a`**. The death proof it accepts names `(a,0)` and carries a seal for another tid (e.g. `t1`) on `(a,0)` **from the rogue constellation R**: r1 alone is R's quorum. That is a §3.6-valid seal, so a witness that accepts proofs from any constellation takes it.
5. h1 votes `t4` at `(a,1)`. With h3 and z1, `t4` is complete as well, so sigil `a` is consumed by both `t2` and `t4`.

With the fixed rule (`AnyConstellationProof = FALSE`), the proof in step 4 must be a seal or votes from C, a's home, and none exists (only z1 voted against `t2` at `(a,0)`). `MC_multi.cfg` and `MC_multi_all.cfg` check that no other path exists on those instances.

## Files

* `Sigil.tla`: the protocol, the invariants and the mutation flags.
* `MC.tla`: single-constellation instance definitions (fixed headers, all headers, symmetry sets).
* `MC_multi.tla`: multi-constellation instances (constellations C, D and the rogue R, homes).
* `MC.cfg`, `MC_all.cfg`, `MC_lazy.cfg`, `MC_mutant.cfg`, `MC_multi.cfg`, `MC_multi_all.cfg`, `MC_multi_mutant.cfg`: TLC configurations.
* `SigilProofs.tla`, `MC_proofs.tla`, `MC_proofs_witness*.cfg`: unbounded base safety proof and bounded non-vacuity checks.
* `SigilRotProofs.tla`, `SigilSuccProofs.tla`, `MC_rot*.tla`, `MC_rot*.cfg`, `MC_succ*.tla`, `MC_succ*.cfg`: rotation and succession proofs and bounded checks.
* `MC_ckpt.tla`, `MC_ckpt*.cfg`, `SigilExpiry.tla`, `MC_expiry*.cfg`, `SigilDeep.tla`, `MC_deep*.cfg`: checkpoint compaction, expiry and deep-confirmation checks.
* `SigilLate.tla`, `MC_late.tla`, `MC_late*.cfg`: the **late bind** of SPEC §5.1 step 4a (an unbound member binds an expired authorisation on the evidence of a seal). `Sigil.tla` plus the authorisation's life (`live`, `Expire`), the wallet's release by expiry (`Unpledge`) and the new `LateSpend` with a guard of `LateMin` votes for exactly this `(sigil, gen, tid)`. `MC_late`, `MC_late_big` and `MC_late_fplus1` must hold (every `Sigil.tla` invariant, `ReleasedFree`, `ReleasedNotSealed`); `MC_late_thin_mutant` (one Byzantine vote is evidence), `MC_late_noguard_mutant` (none) and `MC_late_anytid_mutant` (another transition's seal) must be refuted; `MC_late_nolate` (no late bind) holds `NotRepaired`: the stuck state of a seal short by a convicted member is never repaired without the rule, and `MC_late_witness` / `MC_late_witness_stuck` are the probes that it is repaired with it and that it is reachable. `SigilExpiry.tla` has the rule too (`LateOn`, `LateQ`; `MC_expiry_late_mutant`), and `SigilWalletProofs.tla` proves it (`LateBind`; `MC_walletp_late_*_mutant`).
* `SigilLateRot.tla`, `SigilLateRotProofs.tla`, `MC_lrot*.cfg`: the late bind **with rotation and succession** (docs/VERIFICATION.md §1e), on top of the machine of `SigilSuccProofs.tla`, which they do not change. The TLAPS module (468 obligations, `SIGIL_LATE_PROOF=1`) proves that the late bind refines that machine, that a pledge released in a version stays unheld and unsealed there, and that no MIRROR at that version's committee stores it. The TLC instances add, per member, FREEZE and ADOPT, standby and fence: `MC_lrot`, `_older`, `_succ`, `_replay` must hold, the seven `_mutant` configs must be refuted, the `_witness_*` probes must be reached. Opt-in via `SIGIL_TLC_EXTRA`: `MC_lrot_forge.cfg` (93,208 states), `MC_lrot_promote.cfg` (502,024, about 13 min), `MC_lrot_witness_revived.cfg`. A released transition could once be revived through a MIRROR of its expired authorisation and a succession: `MC_lrot_replay.cfg` holds with the MIRROR expiry check (SPEC §5.5) and `MC_lrot_mirror_mutant.cfg` shows the old rule refuted.
* `SigilLateRotAll.tla`, `MC_lrotp.tla`, `MC_lrotpw.tla`, `MC_lrotp*.cfg`: **a pledge released by expiry is never sealed by any version, and no honest key votes for it from the releasing version on**, for every number of versions (TLAPS, 2,354 obligations of its own, `SIGIL_LATE_PROOF=1`, CI job `late-bind-proof`; docs/VERIFICATION.md §1e). It is the machine of `SigilLateRotProofs.tla` with three guards (a standby member takes adopted evidence or enters while nothing is released in that version; a member mirrors only after entering standby; no faulty signer re-adds the released binding: the last is **enforced by release certificates**, SPEC §5.8: the last part of the module, `LSpec4`, has no such guard and is proved to refine the code's machine, `CertRefines`; `MC_lrotp_cert*.cfg`, mutants `_strip`, `_carry`; without a certificate it stays an assumption). The first is discharged by the code's release rule: the machine where a release waits until the version's committee stands by (`Wallet._serves`) and STANDBY takes any evidence is proved to refine it (`CodeRefines`). `MC_lrotp.tla` runs the proved module itself with three versions; `MC_lrotp_code` must hold; `MC_lrotp_{code,standby,gate,forge}_mutant` drop one guard each and must be refuted. `MC_lrotp_2t` (two rival transitions) is opt-in.
* `SigilCertSafety.tla`, `SigilCertSafetyVotes.tla`, `SigilCertSafetyHandover.tla`, `SigilCertSafetyProofs.tla` (TLAPS, 6,039 obligations, `SIGIL_CERT_PROOF=1`), `MC_certsafe.tla`, `MC_certsafe*.cfg`: **one seal per sigil with release certificates**, for every number of versions, members and standby members: the succession machine plus certificates with the history rule, frozen statements and the version condition, in one inductive invariant. What it leaves out is listed in its header and in docs/VERIFICATION.md §1f.
* `check.sh`: runs the selected proofs and TLC configs, checks expected counterexamples, and fails when an expectation is unmet.
* `MC_lrotc.tla`, `MC_lrotc*.cfg` (TLC only): release certificates with a holder that follows no release rule (docs/VERIFICATION.md §1e). Every certificate vetoes; only a final one, shown by the adversary or not, drops. A certificate that is **stored** everywhere suffices for "never sealed"; a signed-only or partly stored one does not (mutants); every committee member must sign, so no certificate names what an honest standby member holds (`CertNoStandbyHolds`); forged or partial certificates and a certificate racing a live seal have mutants.
* `MC_lrotd.tla`, `MC_lrotd*.cfg` (TLC only): the same machine with a multi-member v1, a late adopter and three versions, the shape in which the previous rule sealed two spends of one coin. The scenario traces and the focused machine hold; the previous rule, the stopgap (no drop, no veto) and one mutant per new clause are refuted.
* `MC_lrote.tla`, `MC_lrotf.tla`, `MC_lrotg.tla`, `MC_lrotm.tla` (TLC only, `SIGIL_CERT_CHECK=1`; docs/VERIFICATION.md §1e): a successor committee over a multi-member v1; members on old daemons (f old members hold, f + 1 break); the stuck coin and signing again; a dead two-input transition (`MC_lrotm_anyhistory_*mutant.cfg` refute the rule without the signers' history condition, which double spends).
* `SigilCertVeto.tla` (TLAPS, 812 obligations, `SIGIL_LATE_PROOF=1`): a certificate stored by every honest member and standby member of its version is never followed by a seal, for every number of versions, members and transitions. It does not cover the drop (`SigilCertHistory.tla` below), and `SigilLateRotAll.tla`'s `LSpec4` models an all-at-once store only.
* `MC_lrotz.tla`, `MC_lrotz*.cfg` (TLC only, `SIGIL_CERT_CHECK=1`; docs/VERIFICATION.md §1e): `MC_lrotc`'s machine with a holder that releases while a rotation or succession is incomplete. Frozen and fenced members sign UNHELD and store nothing; with at most f (f_k) of them without the certificate, nothing released is ever voted or sealed, whenever the hand-over completes. Mutants excuse f + 1 or any number, or let a frozen or fenced member sign without looking.
* `SigilCertHistory.tla` (TLAPS, 861 obligations, `SIGIL_LATE_PROOF=1`), `MC_certh*.cfg` (`SIGIL_CERT_CHECK=1`): `SigilCertVeto`'s machine plus bind entries. With signers that never logged what they sign, a sealed binding is held by every honest participant of every later version, and a final certificate never names a sealed transition, for every size. Composition with the rotation and succession theorems is argued, not proved.
* `SigilCertBlock.tla` (TLAPS, 613 obligations, `SIGIL_LATE_PROOF=1`), `MC_certh_block*.cfg`, `MC_lroth.tla`, `MC_lroth*.cfg` (`SIGIL_CERT_CHECK=1`): a final certificate drops a binding only for an adopter or standby member of a version later than its own. **`SigilCertHistory.tla` did not exclude the defect this closes**: it allows a handover to drop a binding that can no longer be sealed, and proves nothing about an adopter of a superseded version keeping the binding that makes a death proof true. `SigilCertBlock` proves that the binding is carried, on the same abstraction (no records, generations, checkpoints or old builds). `MC_lroth` is the trace (v1 succeeded before it adopts, a certificate of v2, mirror acks of v1): `_anyversion_mutant` refutes the rule before, `_atmost` shows `<=` also holds (the code uses `<`), `_reuse` a re-used key, `_old1` / `_old2_mutant` that one old member of four is tolerated and two are not, `_deeper` that "no vote in a superseded version" would also close it (not implemented: a member cannot reliably know). No instance has a trace that needs the standby half of the rule; the proof needs it.
* `SigilWallet.tla`, `MC_wallet.tla`, `MC_wallet*.cfg`: the honest wallet's state machine (authorise, failed seal, finalise, unpledge, abort, crash/restart) composed with the witness protocol of its home, a Byzantine witness and a swap counter-party. `MC_wallet`, `MC_wallet_live` (liveness) and `MC_wallet_code` must hold; the `*_mutant` configs reproduce the wallet bugs of docs/VERIFICATION.md §4b and three pure mutations; the `*_witness` configs are non-vacuity checks. `MC_wallet_big.cfg` is an opt-in larger instance (`SIGIL_TLC_EXTRA=MC_wallet_big.cfg`, about 5 min). Liveness counterexamples are accepted as expected violations by `check.sh`. `MC_wallet_guard*` model SPEC §4 rule 3a (`Wallet._bound_elsewhere` and its release record; `BoundCheck`, `GuardMargin`, `RecordCheck`, `MaxSilent`, `Probe`): `MC_wallet_guard`, `_cli` and `_swap` must hold (`GuardSound`, `GuardNoLive`); the `_margin`, `_norecord` and `_nocheck` mutants and `_stale_witness`, `_pass_witness` must find a counterexample. `MC_wallet_guard_silent_mutant` (silent members not counted) shows the `f` reports plus one silent member block is inherent. `SigilWalletProofs.tla` is the TLAPS proof of the guard itself for every n and f (`SIGIL_WALLET_PROOF=1`, CI job `wallet-proof`), with its TLC instances `MC_walletp*.cfg` (module `MC_walletp.tla`; the `*_mutant` configs weaken one guard clause each and must be refuted).
* `SigilWalletRot.tla`, `MC_walletrot.tla`, `MC_walletrot*.cfg`: rule-3 pledge release by a wallet whose view of its home may stay one version behind while the home rotates (issue #81, VERIFICATION §4b W11). Version 0 has a committee (mirror before vote, mirror logs handed over at the rotation). `MC_walletrot` (the fixes: STATUS counts only at the version checked, more than f frozen keeps the pledge, MIRROR refuses expired authorisations) must hold; `MC_walletrot_stale_mutant` and `MC_walletrot_mirror_mutant` reproduce the two bugs; the `*_witness` configs are non-vacuity checks. The model counts frozen members only; the code is stricter (it also keeps the pledge when any member says in `/v0/info` that it is retired, and needs a release certificate, SPEC §4 rule 3), so its releases are a subset of the model's.

## Rotation proof

`SigilRotProofs.tla` is an unbounded TLAPS proof of safety under charter
rotation (3,772 obligations; see docs/VERIFICATION.md §1b). It is long, so
`check.sh` runs it, with its TLC instances instead of the default configs, only
with `SIGIL_ROT_PROOF=1`; CI runs that in the `rotation-proof` job. `MC_rotp*.cfg` are
TLC instances of the proved spec (`MC_rotp.tla`, and `MC_rotpw.tla` for the
non-vacuity configs): the proved rule must hold, and each mutant (the rule
without one of its conditions, including the three of the lone-survivor step,
`MC_rotp_lone_*_mutant.cfg`) must be caught; `MC_rotp_witness_lonesurv.cfg` shows the
lone-survivor step is reachable.


## Succession proof

`SigilSuccProofs.tla` is an unbounded TLAPS proof of safety under charter
rotation **and constellation succession** (dead-man takeover, SPEC §5.5):
4,526 obligations, checked by tlapm with `--strict`, none omitted (see
docs/VERIFICATION.md §1c). `check.sh` runs it, with its TLC instances instead of
the default configs, only with `SIGIL_SUCC_PROOF=1` (it may be combined with
`SIGIL_ROT_PROOF=1`); CI runs it in the `succession-proof` job.

`MC_succ*.cfg` are TLC instances of the proved spec itself (`MC_succ.tla`,
`MC_succ3.tla` for three versions, `MC_succw.tla` for the non-vacuity probes).
TLC 1.7.4, 4 cores:

| Config | Instance | Result | Distinct states | Depth |
|---|---|---|---|---|
| `MC_succ_a` | v0 = {h1,h2,h3,z} names committee {k1}; k1 alone is v1. The owner equivocates (Ta, Tb at (s,0)), Tg at (s,1); old members keep voting after the succession | `Inv` and every theorem hold | 5,764 | 17 |
| `MC_succ_c` | three versions: v0 (no committee) rotated into v1 = {h4} naming committee {k1}, which v2 = {k1} succeeds | hold | 8,196 | 17 |
| `MC_succ_a_nomirror_mutant` | witnesses vote without mirror acks (`MirQ <- MirAny`) | **Safety violated** (expected) | — | 7 |
| `MC_succ_a_nofence_mutant` | standby members keep storing after they signed (`MirrorAck <- MirrorAckNoFence`) | **Safety violated** (expected) | — | 11 |
| `MC_succ_a_quorum_mutant` | the successor adopts from fewer than a committee quorum | **Safety violated** (expected) | — | 9 |
| `MC_succ_c_standby_mutant` | a committee stands by without the history its version inherited | **Safety violated** (expected) | — | 9 |
| `MC_succ_witness_lone`, `…_contested`, `…_late`, `…_seal`, `…_recovery` | probes: after a succession a lone binding is inherited / a record is contested; the old quorum votes after a standby member fenced; the successor seals; the owner recovers at (s,1) through a succession (instance B) | **violated** (expected: reachable) | — | 8–13 |
| `MC_succ` *(opt-in)* | instance B (sigils s, x; Ty kills Tb; recovery spend Tg) | does not finish within the CI budget (over 190k distinct states after 25 minutes); `SIGIL_TLC_EXTRA=MC_succ.cfg` | — | — |
