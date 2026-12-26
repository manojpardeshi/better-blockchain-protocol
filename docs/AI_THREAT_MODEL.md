# Sigil against an AI-scale adversary

This document asks whether Sigil is **"AI proof"**: safe against an adversary that
is tireless, automated, and far better and faster than humans at finding bugs,
forging and spamming at machine scale, social-engineering operators, coordinating
collusion, and exploiting timing and cryptanalysis. It is a companion to
[VERIFICATION.md](VERIFICATION.md) (what is machine-checked) and
[VERIFY_RUST.md](VERIFY_RUST.md) (the Rust witness).

The honest conclusion first:

> **What rests on mathematics, a smarter attacker cannot beat.** Quorum
> intersection, signature unforgeability, hash collision-resistance and the
> machine-checked safety theorem (TLAPS, [VERIFICATION §1](VERIFICATION.md#1-what-is-proven-with-no-size-bounds-tlaps))
> hold no matter how capable the adversary is. A super-human attacker gets
> *nothing* extra against the core double-spend theorem.
>
> **What rests on assumptions, a smarter attacker attacks the assumption, not the
> math.** Every Sigil guarantee is conditioned on: at most *f* Byzantine
> witnesses per constellation it relies on; honest **operators** of those
> witnesses; **secret keys**; **unbroken** Ed25519 / RSA-FDH / BLAKE2b; and
> **honestly backed-up dossiers**. An AI adversary is dangerous precisely because
> it is better at *breaking assumptions at scale*: manufacturing Sybil witnesses,
> phishing operators, finding the one implementation bug, and racing timing
> windows. The residual risk is almost entirely here.

The original review found **six defects** and a later resource pass a seventh (BUG-7);
all seven are listed in [§3](#3-findings) and all are **fixed** on `main`. After the
review, BUG-1 (critical: a counterfeit through the holder's verifier cache),
BUG-3 and BUG-4 were fixed, along with the `sig`/`multi` CPU amplification
(`MAX_KEYS`); their tests are now regression tests in
`tests/redteam/test_redteam.py`. BUG-5 (swap hostage) and BUG-6 (bond self-claim) were then fixed by design changes (kill switches; auditor co-signed bonds). The sixth, BUG-2, was fixed upstream in
parallel and is now a regression test. Three more attack hypotheses tested here
(dossier merge poisoning, the default trust policy accepting a payer's rogue home,
and shared-control locks accepted as payment) were also fixed by that wallet work.
The original review itself changed nothing in `sigil/`; the fixes came afterwards.

A later pass closed the denial-of-service gaps of [§2.6](#26-resource-exhaustion-t5)
in both witnesses: admission control by default on open listeners, bounds on what
one request can make a witness store, charter size caps in gossip, and connection
caps; it also found and fixed BUG-7 (rotation multiplied evidence logs). Each is a
regression test (`tests/test_limits.py`, `tests/redteam/test_redteam.py::Resources`,
`rust/sigil-witness/tests/limits.rs`) and a golden vector.

**Current-status note.** BUG-1 through BUG-7 in this document are historical
findings with regression tests, not known open exploits on `main`. The attack
walkthroughs below explain how they worked before their fixes. Remaining risks
include unaudited code, unspecified stamp and bond parameters, optional deep
confirmation, counter-party and network liveness, and unbounded dossier ancestry.
The separate [verification status](VERIFICATION.md#5-what-is-not-verified-the-honest-gaps)
records which paths are covered by models and which are not.

---

## 1. The math / assumption split

| Guarantee | Rests on | Can a super-human attacker beat it? |
|---|---|---|
| No sigil consumed by two complete transitions (SPEC §8 Theorem) | Quorum intersection + Ed25519 unforgeability + `≤ f` Byzantine per home | **No**, given the assumptions. TLAPS-proved for all sizes, single version ([VERIFICATION §1](VERIFICATION.md#1-what-is-proven-with-no-size-bounds-tlaps)) |
| At most one seal per `(sigil, gen)` (Lemma 1) | Quorum intersection | **No** (proved) |
| Death proofs are sound (Lemma 2) | Quorum intersection, home-bound evidence (§3.9) | **No** (proved) |
| Honest witness never equivocates (`HonestNoEquiv`) | Local record + durable store | **No** (proved; store inspected by hand) |
| Witnesses cannot steal (SPEC §8) | Holder re-checks the owner's unlock (validate §6.4) | **No**: even an all-Byzantine quorum cannot forge the owner's signature |
| Witnesses cannot inflate | Holder checks conservation (validate §6.5) | **Conditional on correct holder code**: BUG-1 was a cache defect that broke this property and is now fixed ([§3](#3-findings)) |
| Fees cannot censor; witness cannot discriminate | Blind RSA-FDH stamps | Only by breaking RSA-FDH or the blinding |
| Safety holds across rotation and succession | ADOPT + evidence logs; mirror before vote + fence; `≤ f_k` Byzantine per committee | **No** (TLAPS-proved for all sizes on abstract models, [VERIFICATION §1b, §1c](VERIFICATION.md#1b-safety-under-charter-rotation-unbounded-formalsigilrotproofstla)); see [§2.11](#211-rotation-and-succession-t3t4-at-the-seam) |
| Liveness / recovery / deep confirmation | **Honest-majority of current operators, honest STATUS answers, cooperative counter-parties** | **Yes, at the assumption**: BUG-2, BUG-4 and BUG-5 are fixed, but the remaining timing and counter-party limits are described in [§2.5](#25-timing-partitions-and-gossip-withholding-t4) and [§2.8](#28-multi-party-swaps-and-counter-party-attacks-t10) |
| Slashing deters a corrupt quorum | Bond economics + independent auditors on the equivocation branch | **Not established**: BUG-6's self-claim path is fixed, while bond sizing and enforcement remain unspecified ([§2.9](#29-economic-attacks-stamp-pricing-bond-sizing-griefing-t9)) |

The rest of this document walks each AI-relevant capability, cites the existing
defence and why it works, and gives the residual risk and a concrete mitigation
with a priority (**P0** = before any real value; **P1** = before public testnet;
**P2** = before v1 / audit; **P3** = research).

---

## 2. Threats

### Ranked summary (top risks first)

Threat ids (T1–T10) are stable labels used in the section headings; the first
column is the rank.

| Rank | Threat | Property at stake | Rests on | Residual risk | Priority |
|---|---|---|---|---|---|
| 1 (T1) | **Implementation bugs** (the AI finds the one flaw) | all | correct code | **High**: BUG-1 is fixed, but code remains unaudited and model coverage is incomplete | **P0** |
| 2 (T2) | **Key theft via agent subversion** (prompt injection) | no theft | key secrecy | **High** for AI-held wallets | **P0** |
| 3 (T9) | **Economic attacks** (stamp pricing, bond sizing) | slashing economics, availability | lock design + unspecified params | **High**: BUG-6's self-claim path is fixed; economic parameters remain unspecified | **P1** |
| 4 (T3) | **Operator compromise ≥ f per constellation** (phish / bribe / Sybil) | double-spend safety of that home | `≤ f` honest operators | **High**; AI scales phishing and Sybil | **P1** |
| 5 (T10) | **Protocol-level attacks** on recovery / swaps | liveness, atomicity | cooperative counter-party | **Medium–High**: BUG-5's indefinite hostage is fixed; fair exchange and pathological splits remain open ([§2.8](#28-multi-party-swaps-and-counter-party-attacks-t10)) | **P1** |
| 6 (T5) | **Resource exhaustion** (CPU / memory / storage amplification) | availability | per-client rate limit (default off loopback), stamps, size caps | **Low–Medium**: bounded per request and per address; many-address floods remain ([§2.6](#26-resource-exhaustion-t5)) | **P2** |
| 7 (T6) | **Long-range forgery** by retired keys | safety of old history | long unbonding + deep confirmation | **Medium**: BUG-4's per-parcel bypass is fixed; deep confirmation remains optional and bond policy unspecified | **P1** |
| 8 (T7) | **Deanonymisation from dossiers** | privacy | nothing today (ancestry is in the clear) | **High** for privacy, no loss of funds | **P2/P3** |
| 9 (T4) | **Griefing via lying STATUS / partitions** | liveness | honest STATUS, honest majority | **Low–Medium** (BUG-2 fixed; induced owner equivocation remains) | **P2** |
| 10 (T8) | **Quantum / cryptanalysis** | everything | unbroken Ed25519 / RSA-2048 | **Low now, catastrophic later** | **P2 plan, P3 implementation** |

Every `BUG-n` named in the table above is fixed on `main` and has a regression test
([§3](#3-findings)). The residual-risk column describes what remains after those fixes,
not open exploits.

---

### 2.1 Finding implementation bugs and protocol-level attacks (T1)

**Property at stake:** everything. A single bug in `sigil/` or `rust/` can defeat a
theorem that is otherwise airtight — the math is only as good as its transcription.

**What defends it, and why.** This is Sigil's strongest area *on paper*: the core
theorem is TLAPS-proved for all sizes ([VERIFICATION §1](VERIFICATION.md#1-what-is-proven-with-no-size-bounds-tlaps), 842
obligations); rotation, expiry and deep confirmation are TLC-model-checked with
mutation tests ([§2](VERIFICATION.md#2-what-is-model-checked-exhaustively-tlc)); the real Python witness is conformance-
tested against the proved model ([§3](VERIFICATION.md#3-code-to-model-conformance-the-real-python-witness)); and the Rust witness is
Kani-proved, exhaustively bounded-checked, fuzzed (65 M execs) and differentially
tested, finding six bugs now fixed ([VERIFY_RUST.md](VERIFY_RUST.md)). An AI
adversary that is good at finding bugs is exactly what this machinery is built to
pre-empt.

**Residual risk — High.** The verification is scoped to the **witness protocol
under idealised crypto**. It explicitly does **not** cover the **wallet**, the
**holder-side validator**, persistence, networking, the server, or liveness
([VERIFICATION §5](VERIFICATION.md#5-what-is-not-verified-the-honest-gaps)). That is where the value actually is to a
holder — and it is where this review found **BUG-1**, a critical counterfeit in
`sigil/validate.py`'s verifier cache (see [§3](#3-findings)). The validator is the
party "with a real incentive to check" (whitepaper §3); a bug there breaks
conservation for everyone, with no witness or key needed. The code is unaudited
(README "Status").

**Mitigation (P0):**
1. Extend formal/fuzz coverage to the **holder-side validator** and the **wallet**
   (selection, pledge bookkeeping, recovery, deep-confirmation orchestration). The
   new `tests/redteam/conserve.py` fuzzer is a start; a TLA+/property model of
   `Verifier` with a mutation test for the cache would have caught BUG-1.
2. Treat the verifier cache as security-critical: cache identity must bind
   `tid → (header, body)`, re-checked on every hit (BUG-1 fix).
3. Keep the red-team harness ([§4](#4-the-red-team-harness)) in CI; it is designed to
   be re-run at length by an automated attacker's budget.

---

### 2.2 Spam / Sybil identities at machine scale (T3 ingest, T5)

**Property at stake:** availability of witnesses and of gossip; integrity of the
charter registry.

**What defends it, and why.** Three deliberate choke points:
* **Stamps** (`sigil/stamps.py`): a SPEND can be made to require a blind RSA-FDH
  stamp the witness sold in advance. Spam then costs money, and because the stamp
  is blind the witness still cannot discriminate (whitepaper §9). This is the
  intended anti-spam primitive.
* **Gossip caps** (`sigil/gossip.py`, [WIRE.md Caps](WIRE.md)): ≤ 64 chains, 1024
  versions, 64 proofs, 16 forks per message; ≤ 10 000 new constellations per store;
  proofs against keys outside a known charter are refused, so throwaway keys cannot
  grow the store. Every item is verified before storage.
* **Permissionless but self-verifying charters:** anyone can mint a constellation,
  but a holder's **trust policy** (`sigil/validate.py::TrustPolicy`) decides which
  to accept, so Sybil constellations are inert unless someone trusts them.

**Residual risk — Medium.**
* **Stamps are opt-in (rate limit fixed).** Stamps still default to off in
  `Network`, `sigil.witnessd` and `sigil-witness`, and `/v0/sell_stamp` is an
  operator call that only the stamp desk (which takes a Sigil payment first) or the
  operator can use. But a witness
  listening on a non-loopback address now limits each client (IPv4 address or
  IPv6 /64) to 20 requests/s, bursts of 100, in both daemons (SPEC §5.6, WIRE.md
  "Admission control"); a refused request is HTTP 429 `rejected` and never reaches
  the witness. Measured: 600 back-to-back requests from one client, before: 600
  served; after: 113 served, 487 refused (`rate_limit_burst`). What remains is an
  attacker with many addresses, which only stamps with real payment price out.
* **Charter size (fixed).** The gossip constellation cap (10 000) bounded *count*,
  not *size*: one ~1 MiB message registered a charter listing 14 000 witnesses (or
  a 900 KiB name, or 800 KiB of ignored signatures). A charter now names at most
  128 witnesses and encodes to at most 64 KiB, in `verify_chain` of both
  implementations, so in gossip admission and registry files too (SPEC §3.7).
  Measured: all three messages dropped; the largest charter one message can
  register is 64 KiB (`gossip_store_growth`).
* Sybil *trust* is a social problem: an AI that manufactures plausible
  constellation reputations could get a holder to trust a home it controls → then
  [§2.3](#23-corrupting-a-constellation-collusion--bribery--f-t3) applies directly.

**Fixed on main (relevant here).** Wallets no longer trust every constellation they
hear about: by default a wallet trusts only the constellations known when it was
created plus its home, and charters learned from a payer's dossier are used to
verify seals but never trusted unless the owner calls `trust` (`91269ff`). This
review confirmed the earlier hole: a payer could home its coin in a one-member
constellation it runs, seal a double spend there, and both payees accepted. That
attack now fails with "untrusted constellation".

**Mitigation:**
* ~~**P1:** make stamps (or an equivalent proof-of-work / rate limit) the default for
  any witness exposed to the open network~~ **done** (per-client rate limit by
  default); `/v0/sell_stamp` is now operator-only and sold through the stamp desk (PAID_STAMPS.md); a deployment still has to run the desk and set a price.
* **P2:** bound gossip by *total bytes and total witnesses*, not just item counts.
  Per charter: **done**. Per store: still open (10 000 constellations × 1024
  versions × 64 KiB is a bound, not a small one); the rate limit bounds how fast it
  fills.
* **P2:** a reputation/stake floor for trust-policy admission, so an AI cannot
  cheaply manufacture a trustworthy-looking home.

---

### 2.3 Corrupting a constellation: collusion & bribery ≥ f (T3)

**Property at stake:** the double-spend safety of parcels homed in that
constellation.

**What defends it, and why.** The theorem assumes `≤ f = ⌊(n−1)/3⌋` Byzantine
members. **Below f**, the explorer and TLAPS show nothing can seal a double-spend,
block a spend, or see value (SPEC §7 table). **At or above f**, two things still
hold and are the real defence:
1. **Witnesses still cannot steal or inflate** — holders re-check the owner's
   unlock and conservation (validate §6.4–6.5), proven in SPEC §8 "Holders cannot
   be robbed". A corrupt quorum can only double-spend a parcel *whose own owner
   colludes*, and doing so **leaves equivocation proofs** against its keys, so its
   votes stop counting for every holder who learns them. (Those proofs are meant to
   slash its bonds too; BUG-6's self-claim path was fixed by requiring independent
   auditors on that branch of the bond lock.)
2. **Per-holder trust and per-parcel homes** contain the blast radius: a corrupt
   home affects only parcels homed there, and holders can demand stronger homes for
   large value (SPEC §9 "Payment size").

**Residual risk — High against the assumption.** An AI adversary is *better than
humans at reaching `f`*: it can phish or bribe operators continuously, and — more
cheaply — **stand up its own constellation** and persuade holders to trust it (then
it owns the quorum outright). Quorum intersection is a theorem; "`≤ f` of them are
honest" is a bet on people. The red-team `beyond_f` mode confirms the cliff: with
`b = f+1` the explorer finds a double-spend within tens of seeds
(`test_beyond_fault_bound_breaks_safety`) — the protection is the assumption, not
luck.

**Mitigation:**
* **P1:** independence requirements for operators (jurisdiction, org, hosting)
  recorded in charters so holders can judge correlation; an AI colluder is hardest
  when the `n` operators genuinely cannot coordinate.
* **P2:** size bonds so that a double-spend's expected loss (slashed bonds, via the
  equivocation proofs it necessarily emits) exceeds its gain — see
  [§2.9](#29-economic-attacks-stamp-pricing-bond-sizing-griefing-t9).
* **P2:** deep confirmation against the current charter for high value (already in
  the wallet) narrows the window for a *retired* corrupt quorum ([§2.7](#27-long-range-forgery-with-retired-keys-t6)).

---

### 2.4 Social engineering / phishing of key holders & operators (T2, T3)

**Property at stake:** key secrecy (holders) and operator honesty (witnesses) —
both **assumptions**, not math.

**What defends it, and why.** Very little in-protocol, by design: Sigil assumes
keys are secret and operators honest. The one structural help is that **witness
compromise alone cannot steal** (§2.3), so phishing an *operator* is far less
rewarding than phishing a *holder's* signing key — there is no "validator key that
moves funds". Equivocation by a bribed operator is self-incriminating (SPEC §7),
though practical slashing still depends on independent auditors and bond policy
(§2.9).

Two wallet fixes on main (`91269ff`) close phishing-adjacent holes this review also
reproduced: a wallet now accepts a payment only into an address it **issued**,
exactly (home, lock and salt), so a payer can no longer credit it with a parcel
locked `any(sig(victim), sig(payer))` that the payer can claw back; and `receive`
merges only the **verified ancestry** of what it accepts, never over entries it
already holds, so a payer can no longer overwrite the victim's own history with
garbage and make its coins unprovable. The witness rotation calls `/v0/freeze`
and `/v0/adopt` on the Rust witness now need an admin token, which removes an
unauthenticated way to freeze a witness.

**Residual risk — High.** This is the classic place a super-human social engineer
wins, and Sigil offers no magic. An AI that phishes a **holder's** key spends that
holder's parcels outright (indistinguishable from the owner). An AI that phishes a
**dossier backup** can impersonate the holder to a recipient only if it also has
keys, but can **destroy** the holder's money by deleting the only copy (the dossier
*is* the money; README, `wallet_store.py`).

**Mitigation:**
* **P0 for AI-held wallets:** the agent-policy locks of [§5](#5-protecting-ai-agents-that-hold-wallets-t2)
  (`sigil/agent_policy.py`): co-signing, a delay that requires owner consent for
  early agent spends, and a separately predeclared owner-only claw-back path.
  Choose the lock before delegation; a delay alone does not give the owner a
  recovery path.
* **P1:** hardware-key and threshold-signing guidance for high-value holders.
  **Partly done:** wallet keys are encrypted at rest (scrypt and ChaCha20-Poly1305,
  README "Wallet safety"), a replaced `keys.json` is refused (WAL-5), and `cli backup`
  and `restore` archive the wallet with digests. Not done: redundant off-site backup
  is the operator's job, decrypted seeds still live in process memory, and
  restoring an old backup can make a wallet sign a conflicting transition.
* **P2:** operator key hygiene, HSM-backed witness keys, and short witness terms
  with long bond unbonding so a compromised operator key ages out quickly.

---

### 2.5 Timing, partitions and gossip withholding (T4)

**Property at stake:** liveness and recovery, and (via BUG-2, now fixed) the
spendability of an *honest third party's* funds.

**What defends it, and why.** Safety is **timing-independent**: a network attacker
can delay but not reorder or double-seal (SPEC §7 "network attacker"), because
there is no ordering to attack and seals are monotone. Recovery from a stuck
multi-party transition uses **death proofs** (SPEC §5.2), which are timeless facts.
The **expiry + clock-skew** rule (SPEC §4 rule 3, model-checked `MC_expiry`) stops a
delayed in-flight request from binding a coin after the owner has given up; its one exception, a **late bind on the evidence of a seal** (SPEC §5.1 step 4a: an unbound member binds an expired authorisation only when the request carries a valid seal of exactly that `(sigil, gen, tid)` from its own charter version), cannot help an adversary: the seal is a fact about votes already cast, a second transition at the generation cannot have one (Lemma 1), and a pledge the owner released had no honest holder, so a seal of it cannot exist (TLAPS `SigilWalletProofs.tla` with the `LateBind` action; TLC `SigilLate.tla` refutes evidence weaker than a quorum or taken from another transition). The exception removes a liveness trap that a faulty member inside *f* could set (seal short by its later-convicted vote, honest members that never bound, authorisation expired: the payee refused for good); what it adds to the attack surface is up to 128 signature checks per request to an unbound member with an expired authorisation, behind admission control (SPEC §5.6, 64 KiB cap). Gossip
**withholding** is tolerated as long as one honest relay path exists; every item
self-verifies ([WIRE.md Threats](WIRE.md)).

**Residual risk — Low–Medium (was Medium; BUG-2 is now fixed).** The pledge-release
rule 3 **trusts STATUS answers**. A Byzantine witness within *f* that lies on STATUS
("I hold no binding") during a partition can induce an honest owner, following the
spec exactly, to sign a second transition at the same generation. Before the merged
fix, the next rotation then turned the **honestly sealed** coin CONTESTED and deep
confirmation failed for an innocent recipient (BUG-2, [§3](#3-findings)): safety
held, but "only the equivocator loses" did not. Main now lets `deep_confirm`
present the seal it holds, and the witness settles a CONTESTED record onto the
sealed candidate (SPEC §8 Lemma 1), so the third party is no longer stranded. What
remains is that a liar can still *induce* a second owner signature; it is harmless
today because the first one can never reach a quorum, but it is a standing reason
not to treat STATUS as evidence. An AI adversary is ideal for this kind of attack:
it can hold exactly the right lie across exactly the right partition and rotation.

The open "pathological split" problem (whitepaper §10.8) is the same family: if
votes split without any quorum and some witnesses are unreachable forever, no death
proof exists and the honest party's input stays locked. An AI that controls network
timing maximises how often this happens.

**Mitigation:**
* **Done on main:** seal settlement of CONTESTED records (the BUG-2 fix proposed
  here and landed independently in `91269ff`/`eca6edd`, Python and Rust).
* **Done (SPEC §4 rules 3a and 3b):** the wallet no longer takes a STATUS *report* of a binding or vote at face value.
  A witness returns the owner-signed authorisation behind what it shows (`STATUS {sigil, gen}` adds `auths`), the wallet
  verifies its own signature, a fabricated report cannot carry valid evidence and is dropped (and kept as
  `Wallet.false_reports`), and a report of a transition the wallet released itself is set aside under a count of at most
  *f*. This answers a lying STATUS that *invents* a binding. It does not make STATUS authoritative about what is *not* bound
  (the release check of rule 3 still needs every member), and at the default posture a faulty member that claims "no
  evidence" still blocks a coin until the owner requires evidence of that home (`cli evidence --require`).
* **P2:** do not treat STATUS as authoritative for liveness decisions. For rule 3,
  prefer re-authorising the *same* tid over signing a new one, and keep the pledge
  unless the owner holds signed evidence (a death proof).
* **P2:** bond counter-parties and retry swaps against fresh witnesses to shrink the
  pathological-split window (whitepaper §10.8); a formal treatment is open.

---

### 2.6 Resource exhaustion (T5)

**Property at stake:** availability (CPU, memory, disk per request) and the cost
asymmetry between attacker and victim.

**What defends it, and why.** A per-client token bucket (default on any
non-loopback listener; SPEC §5.6) bounds the request rate of one address, and stamps
price requests when a deployment takes payment; the 1 MiB body cap bounds any single
request, and the caps below bound what it can make a witness store; gossip caps
bound a message and the charter caps one charter; connection caps and idle timeouts
bound what silent clients hold; lock evaluation is total and linear; and the
equivocation-proof memoisation fix (Rust/Python bug 4 of
[VERIFY_RUST §6](VERIFY_RUST.md)) plus the **64-proof cap** per unlock
(`MAX_EQUIVOCATIONS`) and the 64-key cap (`MAX_KEYS`) bound the CPU of one SPEND.
Every bound is a refusal (a clean `Rejected`, no state change), and refusing to vote
or release is always safe (abstention), so none of them can affect safety; ADOPT,
which must not lose evidence, keeps every verifiable entry whatever its size.

**Status**, measured by `tests/redteam/resources.py` (before → after; every row is
an assertion in `tests/redteam/test_redteam.py::Resources` and in `tests/test_limits.py`
/ `rust/sigil-witness/tests/limits.rs`, and the Rust witness replays the reference's
verdicts from the golden vectors):

| Probe | Before | After | Fix (Python and Rust) |
|---|---|---|---|
| CPU per SPEND (`spend_cpu_amplification`) | ~3,780 Ed25519 checks per 272 KiB | ≤ 64 | `MAX_KEYS` (fixed after the review) |
| Requests one client gets through an open witness (`rate_limit_burst`, 600 back to back) | 600 served | 113 served, 487 × 429 | token bucket, 20/s, bursts of 100, default off loopback (`sigil/ratelimit.py`, `ratelimit.rs`) |
| Storage one SPEND pins (`storage_per_spend`, ~800 KiB salt) | 802 KB (ratio 1.0) | refused, 0 bytes; the largest accepted SPEND pins 34 KB | `enc(auth)` ≤ `MAX_AUTH_BYTES` = 32 KiB (SPEC §5.1) |
| One sigil's record after 40 bind/release cycles with junk-padded (~800 KiB) death proofs (`sigil_log_growth`) | 32 MB (rewritten whole on every update; in the append-only SQLite store, the sum of all versions, ~650 MB) | 16 bindings, then refused; padded proofs refused; record 50 KB | new bindings only below generation `MAX_GEN` = 16, `enc(proof)` ≤ `MAX_PROOF_BYTES` = 128 KiB (SPEC §5.2); the Python store keeps one row per key |
| Evidence log of one bound sigil after six rotations of n = 4 (`rotation_log_growth`) | 8, 32, 128, 512, 2048, 8192 entries (BUG-7) | 5 every time | ADOPT keeps each distinct entry once (SPEC §5.4) |
| Charter one gossip message registers (`gossip_store_growth`) | 14,000 witnesses / 900 KiB name / 800 KiB junk signatures | all dropped; ≤ 128 witnesses, ≤ 64 KiB | `MAX_WITNESSES`, `MAX_CHARTER_BYTES` in `verify_chain` (SPEC §3.7) |
| Silent connections held (`idle_connections`, 300 opened) | 300 handler threads, held forever | ≤ 256 open (the rest closed unread), all dropped after the idle timeout | `MAX_CONNECTIONS` = 256, 16 per client with a rate limit, 30 s idle timeout; the Rust witness now runs its own accept loop (axum's set no timeout) |

**Residual risk — Low–Medium.**
* **Many addresses.** The rate limit is per address (IPv6 per /64). An adversary with
  thousands of addresses still gets thousands of buckets: CPU (≤ 64 signature checks
  per SPEND, a few thousand per gossip message) and storage (≤ ~70 KB per accepted
  SPEND, new sigils are free) scale with the addresses it controls. Pricing that out
  needs stamps with real payment (the stamp desk: `sell_stamp` is operator-only) or network
  filtering; it is an economic parameter (ROADMAP Phase 4), not code.
* **Total state.** No witness bounds its total storage: sigils are free to create,
  so the per-request bounds and the rate limit bound the *rate* of growth, not the
  total. Records are never compacted away (a witness cannot know a sigil is dead
  for good). The gossip store is bounded only by its counts.
* **Memory per request.** A 1 MiB body may parse into some tens of MiB of objects;
  with 256 connections that is a few GiB in the worst case. The Python witness
  handles calls one at a time but parses concurrently; neither caps concurrent
  parses separately.
* **Admin calls** are exempt from the rate limit (an operator token is needed for
  anything but a cheap refusal), and an authorised ADOPT may send 256 MiB. What
  ADOPT *stores* is bounded by the evidence that verifies: it keeps only verified
  binds and the verified releases and seals of bound transactions (SPEC §5.4), so
  a Byzantine member of a freezing quorum can no longer pad a sigil's log for
  every later version (`tests/test_adopt_evidence.py`).

**Mitigation:**
* ~~**P1:** stamps (or PoW) default-on for open witnesses~~ **done** as a default
  per-client rate limit; stamps remain opt-in because the protocol cannot make them
  cost anything (WIRE.md "Admission control"). ~~Cap the signature checks one request
  may trigger and the keys in one `multi`~~ **done** (`MAX_KEYS`). ~~Cap the stored
  authorisation size~~ **done** (`MAX_AUTH_BYTES`, `MAX_GEN`, `MAX_PROOF_BYTES`).
  `has_sig` in `sigil/locks.py` is memoised (`checked`).
* **P2:** ~~log compaction~~ **done** for the Python store (one row per key); a
  per-store budget for gossip and a total storage budget per witness (with eviction
  rules that cannot lose a binding) are still open; price stamps against spam cost.

---

### 2.7 Long-range forgery with retired keys (T6)

**Property at stake:** safety of *old* history — a retired quorum, colluding with an
owner, forging a seal for a sigil really consumed elsewhere.

**What defends it, and why.** Retired witnesses who forge **leave equivocation
proofs**, and **deep confirmation** (SPEC §9, `wallet.deep_confirm`, model-checked
`MC_deep`) asks the *current* charter whether each old `(s, g, tid)` is really
bound; `f+1` current confirmations mean ≥ 1 honest current witness vouches, and
honest witnesses inherit every real binding on rotation (SPEC §5.4). Bonds with
unbonding longer than the deep-confirmation horizon keep the forgers slashable.

**Residual risk — Medium.** Amount-triggered deep confirmation is **off by
default** (`deep_threshold = None`); confirmation after succession is on by
default. Either check is only as strong as the *current* honest majority and the
`f+1` threshold (`MC_deep_mutant` shows `f` is unsafe). BUG-4 demonstrated that a
per-parcel threshold could be bypassed by splitting a payment; the wallet now
checks the total per asset in one receipt. Per-counter-party limits over time are
still absent. BUG-2's false rejection of honest history is also fixed. The
mechanism still depends on bonds that are correctly sized, still bonded and
actually punitive. BUG-6's self-claim path is fixed, but bond sizing remains
unspecified ([§2.9](#29-economic-attacks-stamp-pricing-bond-sizing-griefing-t9)).

**Mitigation:**
* **Done (BUG-4):** apply `deep_threshold` to the total per asset in one payment.
* **P1:** define and test any desired per-counter-party threshold across payments
  over time, including identity and window semantics.
* **P2:** a sensible default `deep_threshold`; charters that **publish** minimum
  bond and unbonding so holders can set it.
* **P3:** the recursive-proof roadmap ([RECURSIVE_PROOFS.md](research/RECURSIVE_PROOFS.md))
  replaces full-ancestry dossiers with succinct proofs, which also removes the
  retired-key window for the ancestry (the proof, not the seals, carries validity).

---

### 2.8 Multi-party swaps and counter-party attacks (T10)

**Property at stake:** atomicity and the honest party's ability to recover.

**What defends it, and why.** A swap is one transition sealed only if *every* input
is sealed (SPEC §5, `sigil/swap.py`), and each party checks it is paid before
signing (`atomic_swap` `_pays`). If a counter-party equivocates its own input first,
the honest party uses a **death proof** to release and recover (SPEC §8 "Generations
exist so honest parties can recover"; `tests/test_recovery_rotation.py`).

**Residual risk — Medium–High.** BUG-5 showed that recovery needs a death proof
to *exist*: a counter-party could bind only the honest input and vanish, leaving
no proof with which to release it. The current swap flow adds per-party kill-switch
inputs and `Wallet.abort`, so this specific indefinite hostage becomes a bounded
free option. It does not solve the whitepaper §10.8 pathological split where some
witnesses remain unreachable forever. The reference `atomic_swap` still runs both
parties in one process; [VERIFICATION §5](VERIFICATION.md#5-what-is-not-verified-the-honest-gaps)
lists additional fair-exchange requirements for separate processes.

**Mitigation:**
* **Done (BUG-5):** per-party kill switches and `Wallet.abort` bound the
  "bind and vanish" case.
* **P1:** specify and test a separate-process swap protocol, including checking
  one's own inputs and change and obtaining the counter-party's unlocks before
  releasing one's own.
* **P2:** bond counter-parties; a complete fix for the unreachable-forever split of
  §10.8 is still open.

---

### 2.9 Economic attacks: stamp pricing, bond sizing, griefing (T9)

**Property at stake:** whether honesty is the profit-maximising strategy —
availability (can spam be priced out?) and slashing (does a double-spend lose more
than it gains?).

**What defends it, and why.** The mechanism exists: stamps price attention, bonds
back honesty with equivocation locks ideally homed elsewhere with long unbonding
(whitepaper §9). Crucially, **a corrupt-quorum double-spend necessarily emits
equivocation proofs** (SPEC §7), so detection is automatic and needs no
governance. Detection is math; the *penalty* also depends on lock design and bond
economics.

**Residual risk — High.** BUG-6 showed that a proof-only bond lock let an
equivocating operator claim its own bond before a victim could: the operator
already held both votes. The `locks.bond` construction now requires independent
auditor signatures on the equivocation branch, closing that self-claim path.
Auditor independence, availability, and actual bond value still need an operator
policy. Arbitrary proof-only equivocation locks would retain the old flaw.

Second, the **parameters are unspecified** (ROADMAP Phase 4:
"Stamp pricing and bond sizing"). The mechanisms now exist (the stamp desk;
bond publication, verification, the auditor service and `claim-bond`; a holder-side
exposure estimate), but nothing says how large a bond must be relative to the
value a constellation homes, or how stamps are priced against spam cost, and none
of it has been measured or drilled with outside parties. An AI adversary optimises against whatever numbers are chosen:
under-priced stamps → spam; under-sized bonds → profitable double-spend where
gain > slashed bonds; griefing where the attacker burns others' stamps / forces
recovery work for little cost.

**Mitigation:**
* **Done (BUG-6):** `locks.bond` requires a co-signature from independent auditors
  on the equivocation branch. Do not use a proof-only bond lock.
* **P1:** define auditor selection, independence, availability, and the claim
  process before relying on bonds as a deterrent.
* **P2:** define bond ≥ (value homed × safety margin) and make charters publish it;
  price stamps to exceed marginal spam cost; model griefing (who pays for a forced
  release / retry) and ensure the griefer's cost ≥ the victim's. This is a design
  task, not code.

---

### 2.10 Deanonymising holders from dossier metadata (T7)

**Property at stake:** holder privacy.

**What defends it, and why.** *Witnesses* are blind: they see only
`sigil = H(home, lock, salt)` and a body hash, never asset, amount, payer, payee or
graph (SPEC §3.2, `test_security::test_witnesses_are_blind_to_value`). Stamps are
unlinkable. So the *infrastructure* learns nothing.

**Residual risk — High for privacy.** The **recipient sees the whole ancestry**:
every amount, lock key (a pseudonymous identity), home, memo and vote timestamp in
the dossier it is handed, and through swaps the counter-asset's history too
([RECURSIVE_PROOFS.md §1](research/RECURSIVE_PROOFS.md): in a mixing economy a payee's
dossier covered 83 % of all transitions after 2 400 steps). An AI adversary excels
at linking pseudonymous keys and timing across these dossiers to deanonymise
holders — no cryptographic break needed, just graph analysis at scale.

**Mitigation:**
* **P3:** the recursive-proof roadmap ([RECURSIVE_PROOFS.md](research/RECURSIVE_PROOFS.md),
  ROADMAP Phase 3) hides ancestry behind a succinct proof whose public statement
  carries only output commitments and the trust footprint — this is the real fix and
  is already designed and prototyped (Plonky2 toy, RISC-V cycle counts).
* **P2 interim:** issuer *redemption* (re-mint short-history coins) and guidance to
  rotate receiving keys and avoid long-lived mixing coins.

---

### 2.11 Rotation and succession (T3/T4 at the seam)

**Property at stake:** safety and liveness across membership change.

**What defends it, and why.** FREEZE/ADOPT carry owner-signed evidence that
successors verify without trusting the handler; a lying predecessor can omit but not
invent (SPEC §5.4). The implemented sibling-contested ADOPT is TLC-checked
(`MC_rot_sibling*`), and the two rotation bugs found earlier are fixed and held as
regression tests ([VERIFICATION §4](VERIFICATION.md#4-bugs-found)). FREEZE now binds to one
successor (no charter fork).

**Residual risk — Medium.** Rotation and succession safety are now TLAPS-proved
for unbounded sizes ([VERIFICATION §1b, §1c](VERIFICATION.md)), on abstract models
tied to the code by conformance tests and golden vectors. Succession (dead-man
takeover, SPEC §5.5) is implemented in Python and Rust: a charter may name a
successor committee whose quorum stores every binding before a vote is created and
signs the next version once the home is dead, safely even if it was only
partitioned. What remains is liveness, and it moves the target: the committee's
availability gates every vote of its home (an adversary that can DoS a committee
quorum halts the home, and one that kills it for good halts the home for good),
and a partition longer than `dead_man` retires a live home (safely). A committee
with more than `f_k` Byzantine members can sign a successor at will, as a corrupt
quorum can rotate. Standby members bound what one request can make them store
(SPEC §5.5) and apply the same admission control as witnesses. BUG-2 exploited
the rotation seam specifically (fixed on main by seal settlement of CONTESTED
records, in both the Python and the Rust witness).

**Mitigation:** run committees on other operators and hosting than their home and
size them for availability; rotate a home onto a new committee while the old one is
healthy (SPEC §9); `dead_man` well above probe period, delay and clock drift
(SPEC §5.5 L2).

---

## 3. Findings

Every finding has a regression scenario in `tests/redteam/test_redteam.py`.
During the original review on commit `a22e412`, the unfixed scenarios were
`expectedFailure` tests checked to fail for the intended reason. The fixes were
subsequently merged, and the table below describes their status on the current
`main` branch. The original 183-test, five-expected-failure count belongs to
that historical review, not the current suite.

| # | Severity | Status on main | Where | One line | Test |
|---|---|---|---|---|---|
| BUG-1 | **Critical** (conservation / counterfeit) | **fixed** (every cached id reused is re-checked to hash to the presented entry) | `sigil/validate.py` `Verifier._verify` cache | A warm recipient's verifier cache skipped re-validating a cached transition's body, so a malicious **payer** could reuse a public ancestor tid (e.g. the genesis) with a forged body and an output minted from thin air; a 1000-supply asset inflated a recipient to ~1e9. Cold recipients rejected it. | `Finding1Conservation` |
| BUG-6 | **High** (economics: slashing void) | **fixed** (bond construction `locks.bond`: proof plus k-of-n independent auditors) | bond lock pattern (whitepaper §7, SPEC §9); `locks.equivocation` | The equivocator held its own equivocation proof first and could claim its own proof-only bond; the claim was also front-runnable because that branch was not bound to the claimant. | `Finding6BondSelfClaim` |
| BUG-5 | Medium–High (protocol: swap hostage) | **fixed** (per-party kill switches, withheld until the other side is bound; `abort` pulls ours) | multi-party flow; `sigil/swap.py`, `Wallet.abort` | A counter-party could bind only the honest input and vanish; no death proof existed and expiry did not release a bound input, so the honest coin remained locked indefinitely. | `Finding5SwapHostage` |
| BUG-4 | Medium (policy evasion) | **fixed** (threshold on the payment total per asset; per-counter-party windows not done) | `sigil/wallet.py` `receive` | `deep_threshold` was applied per parcel, so splitting a payment into parcels just under it skipped deep confirmation. | `Finding4DeepConfirmSplit` |
| BUG-2 | Medium (liveness / third-party griefing) | **fixed** in `91269ff`/`eca6edd` | `wallet.py` rule-3 release + `deep_confirm`, `witness.py` ADOPT | A witness within *f* lying on STATUS induced an honest owner to bind twice; after rotation the honestly sealed coin was CONTESTED and deep confirmation failed for an innocent holder. Now settled by seal. | `Finding2InducedEquivocation` (regression) |
| BUG-7 | Medium (availability: storage) | **fixed** (ADOPT keeps each distinct entry once) | `Witness.adopt` (Python and Rust) | ADOPT concatenated the snapshots of every signer, and honest signers hand over the same entries, so each rotation multiplied a sigil's evidence log (and its FREEZE snapshot) by the number of signers: 8 → 8,192 entries after six rotations of n = 4. Found by the resource pass. | `Resources.test_rotation_does_not_multiply_evidence`, `StorageBounds.test_adopt_keeps_each_entry_once` |
| BUG-3 | Low (robustness / contract) | **fixed** | `sigil/witness.py` `authorises` | A malformed non-dict `unlock` raises `AttributeError` (not caught) instead of `Rejected` from in-process `Witness.spend`; the HTTP server masks it as 400, no state mutated. | `Finding3MalformedLeak` |

**Also reproduced here and fixed on main by the parallel wallet work (`91269ff`):**
a payer overwriting the payee's own history through `Dossier.merge` of unverified
entries (the payee's coins became unprovable); the default trust policy accepting a
rogue home learned from the payer's dossier (double spend accepted by two payees);
and a parcel locked `any(sig(payee), sig(payer))` accepted as payment and then
clawed back. Each was re-run against main and now fails for the right reason.

**BUG-1 was the headline finding.** It needed no witness, key, or `f`-corruption:
the recipient only had to have previously verified a public shared ancestor.
The fix re-checks hash identity for every cached id before using the cache. The
regression test preserves this attack case because a future cache change could
again break holder-side conservation.

### 3.1 Second pass: stamp desk, bonds, listeners, wallet, limits

A red-team pass over the features added after the first review. Each finding below has a regression test that was checked to fail without the fix. Tests live in `tests/redteam/test_desk_redteam.py`, `tests/redteam/test_bonds_redteam.py`, `tests/redteam/test_wallet_redteam.py`, `tests/integration/test_listener_redteam.py` and `rust/sigil-witness/tests/listener_paths.rs`.

| # | Severity | Status | Where | Attack | Test |
|---|---|---|---|---|---|
| DESK-8 | **High** (buyer's money stuck) | **fixed** (client checks the whole ancestry against the desk's advertised trusted set before paying; no wire change) | `stampdesk_client.py` `_pay` | A coin whose history passed through a constellation the desk does not trust was paid, then refused by the desk (990 != 1000 observed). | `Desk8BuyerPaysThenRefused` |
| DESK-9 | Medium (money stuck) | **fixed** (`PAY_MARGIN` of 60 s; the buyer drops a quote that is about to expire). A desk-side grace (`pay_grace`, 12 h) was added later (PAID_STAMPS section 5); the buyer's margin stays for desks of another build. | `stampdesk_client.py` `advance` | A quote with seconds left was paid, then refused as expired. | `Desk9QuoteMargin` |
| BOND-3 | Medium-High (slashing void) | **fixed** | `bonds.py` `verify_bond` | A bond homed at a clone constellation over the same witness keys (new id, same operators) verified as independent. Now refused when the witness is a member of the home or the home shares more than `faults(n)` members. | `Bond3SameOperatorsOtherId` |
| BOND-1 | Medium (slashing blocked) | **fixed** (only votes for the sigil under check, from a witness in a trusted charter, are indexed) | `wallet.py` `note_votes`, `_indexable` | The 100,000-entry vote index evicts oldest first; junk votes pushed out the first of two conflicting votes so no proof formed. | `Bond1VoteIndexEviction` |
| BOND-4 | **High** (economic) | **fixed** (auditor `signed` rows carry `expires`; test no longer `expectedFailure`) | `auditor.py` `_sign` | An auditor signs one transition per bond for ever. An equivocator that collects k signatures for a claim and never submits it leaves fewer than k auditors able to sign any other claim until the operator unbonds at T. Fix: `signed` stores `expires` with the tid; a different tid is signed once `now > prev_expires + max_skew` (120 s, the wallet's skew; the bond is already confirmed unspent by `verify_bond`); the same tid with a new `expires` stays allowed; rows from before the fix have no expiry and keep blocking. Safety: a witness refuses a spend after `expires`, so after `expires + skew` the first claim is unsealable at any witness whose clock lags by at most the skew; a larger lag only makes the second claim unsealable (liveness), never a double pay, because witnesses bind a sigil/generation to one transition. | `Bond4WithheldClaim` |
| DESK-3 | Medium (availability) | **fixed** (only charters of trusted cids are learned) | `desk.py` `_take_payment` | Each purchase taught the desk's long-lived registry up to 64 stranger constellations. | `Desk3RegistryGrowth` |
| DESK-4 | Medium (availability) | **fixed** (unpaid quote keys and issued sigils are pruned with the rows, wallet saved first) | `desk.py` `_forget_stale_quotes` | Unpaid quotes left keys in the desk wallet for ever (about 136 B and 10 ms each). | `Desk4QuoteKeyGrowth` |
| DESK-6 | Medium (availability) | **fixed** (64 MiB byte budget across in-flight purchase bodies; 503 retryable) | `desk.py` `DeskServer` | 16 MiB bodies were read before the purchase was known to exist. | `Desk6BodyBudget` |
| DESK-1 | Low-Medium | **fixed** (`_quote_lock`) | `desk.py` | Concurrent quotes from one client exceeded the open-quote cap (21 against 4). | `Desk1QuoteCapRace` |
| DESK-5 | Low-Medium | **fixed** (the desk uses the wallet policy `Limits`) | `desk.py` `_within_limits` | The desk's own bounds were looser than and different from the validator's. | `Desk5LimitsReconciled` |
| TLS-1 | Medium (defence in depth) | **fixed** (Rust: a POST path containing `%` is a 404) | `server.rs` `plain_method_path` | `/v0/%73ettled` passed the public listener's operator-method gate, because the gate reads the raw path and the extractor decodes. | `RustListenerRedTeam`, `listener_paths.rs` |
| WAL-5 | Medium-High (keys) | **fixed** (`state.json` records `key_ids` and `keys_encrypted`; load refuses a swapped plaintext or stale `keys.json`) | `wallet_store.py` | A replaced `keys.json` was loaded silently. | `Wal5KeysSwap` |
| WAL-1 | Low-Medium | **fixed** (sparse members, members over 1 GiB and total claims over the cap are refused) | `cli.py` `_read_archive` | A sparse tar member in `restore` caused an uncaught `MemoryError`. | `Wal1HugeArchiveMember` |
| WAL-6 | Low | **fixed** | `cli.py` `_read_secret_file` | A non-UTF-8 passphrase file leaked a byte and its position. | `Wal6PassphraseHygiene` |
| DOS-1 | Low-Medium | **fixed** (`_load_entry` applies the policy `Limits`) | `cli.py` | `claim-bond --bond` parsed a stranger's dossier with no size or shape limits. | `Dos1BondFileLimits` |

**Checked, holds** (tests kept as regressions): concurrent purchases on one paid quote, one wins and the payment is taken once (`Desk2ConcurrentPurchase`); starter-allowance identity for IPv6 /64 and IPv4-mapped addresses, forwarding headers ignored, allowance cannot be split (`Desk6StarterIdentity`); a payment to a lock the desk cannot spend, and a payment cannot buy two batches (`Desk7PaymentBinding`); the scoped stamp token reaches only `sell_stamp` under 20 path spellings on both daemons, with and without an admin listener, and duplicate Authorization headers (`PythonListenerRedTeam`, `RustListenerRedTeam`, `PythonNoAdmin`, `RustNoAdmin`); archive entry kinds, names and duplicates (`Wal2ArchiveEntries`); lock-file aliases (`Wal3LockAliases`); read-only commands write nothing (`Wal4ReadOnlyCommands`); proof shapes (same tid twice, other sigil, generation or constellation, moved signature, bool/float/str versions) are not equivocation proofs (`Bond2ProofShapes`); bond lock shapes (second unbonder, dropped or inverted time condition, bad k, deep nesting, 1-of-1 auditors) (`Bond3LockShapes`).

**Residual and not reached:** (the desk-side expiry grace now exists, `pay_grace`); behind a reverse proxy all clients shared one starter allowance (now `--trusted-proxy`, section 3.2); the scrypt cost floor is accepted as is; a claim with `claimer_bps` of 10000 is unsignable; the bonds manifest `dossier` is unsigned (the receiver now bounds it, DOS-1); `deep_confirm` runs under the desk's wallet lock and is heavy for a long history. Super-linear dossier shapes were probed and are bounded by the 50,000 signature-check budget; no super-linear path was found, but this was not exhaustive. TLS name-verification edge cases, directory `ca` handling and mixed-scheme directories were reached in section 3.2.

### 3.2 Third pass: transport clients, directories, the desk's buyer, proxies, dossier cost, mutation check

Internal red team over what 3.1 did not reach. Tests live in `tests/test_tls_names.py` (with `tests/tls_forge.py` and the shared table `tests/tls_name_cases.json`), `rust/sigil-witness/tests/tls_names.rs` and `client_urls.rs`, `tests/redteam/test_transport_redteam.py`, `tests/redteam/test_desk_client_redteam.py`, `tests/test_trusted_proxy.py`, `tests/integration/test_trusted_proxy.py`, `tests/integration/test_tls_interop.py`, `tests/test_dossier_cost.py`, and `tests/mutants.py` with `tests/test_mutants.py`.

| # | Severity | Status | Where | Attack | Test |
|---|---|---|---|---|---|
| DESK-10 | Medium (stamps stolen or stuck) | **fixed** (a resumed order is delivered only to a desk whose key signed the order's quote) | `stampdesk_client.py` `advance` | A paid order was resumed against whatever desk the witness advertised. A swapped advert (plain-http path, or a compromised witness) received the paid coin and the blinded values. | `Desk10ResumeToAnotherDesk` (fails without the fix) |
| TLS-2 | Medium (Python clients) | **fixed** (`hostname_checks_common_name = False`) | `server.py` `tls_client_context` | A certificate with no SAN and a matching subject CN was accepted by every Python client; the Rust prober refused it. | `NameTable` case `cn_only` |
| NET-1 | Low-Medium | **fixed**, both stacks (`split_member_url`; Rust `validate_probe_url`) | `server.py`, `preflight.py`, `probe_url.rs` | `http://good@evil/`, backslash and whitespace hosts, empty or zero port, query and fragment, and (Rust) a `%25` zone id were accepted and read differently by different parsers. | `Net1UrlConfusion`, `client_urls.rs`, `probe_url` unit tests |
| NET-2 | Low-Medium | **fixed** | `server.py` `from_directory` | An `https` member could be given a plain-http admin URL (operator token in clear); an admin entry matching no member was ignored (token sent to the public URL); duplicate keys differing by `/` silently took the last. | `Net4DirectoryAdmin` |
| NET-3 | Low | **fixed** (refused at load) | `server.py` `from_directory` | A garbage, key-only or empty `ca` was accepted, so every member then looked unreachable. | `Net3DirectoryCa` |
| PROXY-1 | Low-Medium (availability) | **implemented** (`--trusted-proxy CIDR`; WIRE.md) | `ratelimit.py`, `ratelimit.rs`, `server.py`, `server.rs`, `desk.py`, `deskd.py`, `witnessd.py`, `main.rs` | Behind a reverse proxy every client shared one bucket and one starter allowance. | `test_trusted_proxy.py` (unit and both daemons) |

**Checked, holds** (tests kept): redirects (301, 302, 303, 307, 308, `Location` of any scheme) and `Alt-Svc` are not followed by the Python clients, the desk client or the Rust prober; proxy environment variables are ignored by both; a hostile http member cannot affect a verified https member (`Net2`, `Net5`); garbage, directory, device and 512 MiB CA files are bounded, a relative `ca` resolves against the directory file, a PEM bundle carrying a private key uses only the certificates (`Net3`); hostile certificates (wrong name, expired, not yet valid, wrong or missing SAN, IP SAN against DNS host and the reverse, wildcard in the wrong place or over two labels, embedded NUL, intermediate that is not a CA or has pathlen 0, expired intermediate, self-signed, unknown CA, RSA-1024) are refused by every client in both stacks; TLS 1.0 and 1.1 are refused in both directions by Python and Rust and by both daemons (`ProtocolVersions`, `tls_names.rs`, `test_tls_interop.py`); session resumption across names does not skip verification (`ResumptionAcrossNames`); a malicious stamp desk cannot make the buyer pay the wrong terms (other key, tampered asset, amount, count, purchase id or expiry, untrusted payment home, foreign-key or replayed blind signatures), redirect it, stall it past `REPLY_DEADLINE`, or exhaust it with oversize or deeply nested replies (peak under 200 MiB), and the stamp key comes from the witness, not the desk (`Desk11` to `Desk13`).

**Python and Rust TLS parity (57 cases, one table, plus a name-normalisation table).** Both stacks now give the same verdict on every case. The two that differed (`idn_unicode_host`: Python accepted the IDNA form, Rust refused; `trailing_dot_host`: Python refused, Rust accepted) were resolved by one rule in both (WIRE.md "Client verification"): the URL host must be ASCII (A-labels; no IDNA mapping, because the tables differ between stacks and Python's codec is IDNA 2003), and one trailing dot is the root label and is dropped. New rows cover a trailing dot on an IP, two dots, a wildcard and a wrong name with a trailing dot, the sharp s and the ideographic full stop. A second table (`server_names`) pins the normalisation function itself in `tests/test_tls_names.py` and `rust/sigil-witness/tests/tls_names.rs`. `leaf_trusted_directly` (a leaf alone in the CA file) was a third, caused by Python 3.13 turning on `VERIFY_X509_PARTIAL_CHAIN` by default, so behaviour depended on the interpreter (CI found it on 3.12); the client context now clears that flag and sets `VERIFY_X509_STRICT` explicitly, so both stacks refuse on Python 3.10 to 3.13. `cn_only` was a real disagreement and is fixed (both refuse). Both refuse a leaf with only `anyExtendedKeyUsage`; both accept a self-signed end-entity listed as the sole anchor (a pin). SHA-1 and MD5 certificates could not be built with the library used, so weak hashes were not tested; weak RSA was (1024 refused).

**Dossier cost** (`SIGIL_COST_REPORT=1 python3 -m unittest tests.test_dossier_cost`): generator-driven shapes under the default `Limits`, wall clock and `tracemalloc` peak above the built dossier. Worst case: a charter chain of 560 links over 128-member committees, 48,074 signature checks, 6.3 s (about 130 microseconds a check, the body is canonicalised per check), accepted. Next: 400 hops with 125 duplicate bad votes per seal, 4.5 s, refused by the 50,000-check budget at 49,923 checks; 263 inputs of 62 equivocation proofs, 3.3 s (not charged by the budget but bounded by the byte limit); lattice 8 by 40, 1.3 s; 1,500-hop chain, 0.8 s; fan-out 256, 0.1 s. Every peak was under 1 MiB above the dossier. No shape came near 10 s or 1 GiB, so no limit was changed.

**Mutation check of the 3.1 fixes** (`tests/mutants.py`, run by `tests/test_mutants.py`: each fix switched off in memory, the named test must fail). Result before and after strengthening:

| Finding | Mutation | Test | Fails without fix |
|---|---|---|---|
| DESK-1 | no `_quote_lock` | `Desk1QuoteCapRace` | yes |
| DESK-3 | learn every charter | `Desk3RegistryGrowth` | yes |
| DESK-4 | keep unpaid keys | `Desk4QuoteKeyGrowth` | yes |
| DESK-5 | `_within_limits` always true | `Desk5LimitsReconciled` | yes |
| DESK-5 | charter-chain count unbounded | `Desk5LimitsReconciled` | no, now yes (chain-count test added) |
| DESK-6 | no body budget | `Desk6BodyBudget` | yes |
| WAL-1 | no sparse or size check | `Wal1HugeArchiveMember` | yes (as a `MemoryError`) |
| WAL-5 | plaintext keys accepted | `Wal5KeysSwap` | no, now yes (plaintext-copy test added) |
| WAL-5 | stale keys accepted | `Wal5KeysSwap` | yes |
| WAL-6 | leak the decode error | `Wal6PassphraseHygiene` | yes |
| DOS-1 | no file-size check | `Dos1BondFileLimits` | no, now yes (size judged before read) |
| DOS-1 | no limits in `from_json` | `Dos1BondFileLimits` | no, now yes (reserialised-size test added) |
| BOND-4 | expiry branch off | `Bond4WithheldClaim` | yes |
| TLS-1 | `%` path 404 removed in `plain_method_path` (Rust, hand edit, reverted) | `listener_paths.rs`, `RustListenerRedTeam` | yes (not in the permanent check: it needs a rebuild) |

**Residual and not covered by 3.2:** the desk advert in `/v0/info` is now signed by the witness key (PAID_STAMPS section 15.1; `tests/test_desk_advert.py`), so a path attacker can no longer swap the desk, its key, its price or the stamp key; what remains is a replay, for at most 300 s, of an advert captured from a witness that does not yet mark its adverts as answering nonces (PAID_STAMPS 15.1), an unsigned advert from an older witness over https or loopback (or by flag), and a dishonest operator (T5); a payment to a dead or dishonest desk cannot be recovered, but a live desk refunds a paid, undelivered purchase exactly once (`refund-stamps`, section 15.2, `tests/test_desk_refund.py`); a payment now commits to the blinded values of its orders (memo, PAID_STAMPS 15.5; `tests/test_desk_commit.py`), so a purchase seen on a plain-http wire can no longer be sold again with other values, but a buyer from before this change still can be front-run; a refund is signed by a key the payment commits to (PAID_STAMPS 15.6, `tests/redteam/test_desk_refund_auth.py`), so it cannot be redirected; the free starter allowance can still be taken by whoever is on the path; `testnet/launcher.py`, `drills.py` and some test helpers use `urllib.request`, which honours proxy variables (local test infrastructure, not changed); SHA-1 and MD5 certificates, revocation, OCSP and certificate transparency are not tested or implemented; `X-Forwarded-For` trust is only as good as the operator's proxy configuration; the dossier benchmark is generator-driven over the listed shapes, not exhaustive; the Rust half of the mutation check is manual.

---

## 4. The red-team harness

`tests/redteam/` plays the AI adversary against the in-process reference, in three
engines, all driving the **real** `sigil` code:

* **`model.py`** — a randomised + lightly guided schedule explorer over adversarial
  action sequences: Byzantine witnesses up to and beyond *f*, an equivocating owner,
  forged/malformed messages, strongest-assemblable death proofs, crash/restart
  through the durable store, and rotation at adversarial moments. After every step
  it checks **S1** (no double consumption) and **S2** (no honest witness convicted).
  Guidance biases toward releasing/rotating from states with sibling bindings.
* **`conserve.py`** — a payment-level fuzzer over the real `Wallet`: random payments
  and atomic swaps, checking **S3** (honest wallet never equivocates), **S4**
  (value conserved across the economy) and **S5** (no parcel held without its key).
* **`resources.py`** — CPU / memory / storage amplification probes with measured
  ratios.

**Fast by default** (`python3 -m unittest tests.redteam.test_redteam`, ~8 s), with
env knobs for long runs (`python3 -m tests.redteam.runner`;
`SIGIL_REDTEAM_SEEDS/STEPS/TIME/NS/BEYOND`). **Mutation-checked:** seeding the real
witness to accept any death proof is caught as S1; an amnesiac generation floor is
caught as S2 (`MutationChecks`), so the checks have teeth.

### Statistics (long run on this 4-core VM)

Two long runs of `python -m tests.redteam.runner`, one before and one after merging
main (with `SIGIL_REDTEAM_BEYOND=1`):

| Engine / config | Before merge (`e02e82e`), 300 seeds × 200 steps | After merge (`a22e412`), 150 seeds × 200 steps | Violations |
|---|---|---|---|
| Explorer n = 4, b = f | 60 000 steps, 169 completions, 669 releases, 600 rotations | 30 000 steps, 95 completions, 346 releases, 300 rotations | none |
| Explorer n = 4, b = f, crash/restart via durable store | 60 000 steps, 39 completions, 334 releases, 539 rotations | 30 000 steps, 18 completions, 187 releases, 267 rotations | none |
| Explorer n = 7, b = f | 60 000 steps, 139 completions, 689 releases | 30 000 steps, 85 completions, 333 releases | none |
| Explorer n = 10, b = f | 60 000 steps, 121 completions, 688 releases | 30 000 steps, 64 completions, 489 releases | none |
| Explorer n = 4, **b = f+1** | S1 at seed 3 (613 steps) | S1 at seed 3 (613 steps) | **double spend, as expected** |
| Payment fuzzer (S3–S5) | 40 seeds: 2 185 payments, 363 swaps | 30 seeds: 1 638 payments, 280 swaps | none |
| Malformed-request leaks (BUG-3) | 1 888 | 897 | counted, not asserted |

In total: **360 000 adversarial witness-level steps and 4 466 wallet-level
operations with no safety violation within the fault bound.** The after-merge run
took 1 min 52 s on 4 cores; the default unittest run takes about 8 s.

Key results, independent of the exact counts:
* **No S1/S2 violation** in any within-fault-bound configuration (n = 4, 7, 10;
  with and without crash/restart; with rotation) across the whole long run.
* **Beyond the bound** (b = f+1), S1 (a double-spend) is found quickly — the harness
  confirms safety is the *assumption* `≤ f`, enforced by quorum-intersection math,
  not an artefact.
* **No conservation (S4) violation** in the honest payment fuzzer; BUG-1 is reached
  only by the deliberate `cache_attack`, i.e. it is a validator-cache defect, not a
  property of honest flows.
* **Amplification** (resources), at the time of the review: ~14 Ed25519 verifies/KiB
  of SPEND (≈ 2 s CPU per 1 MiB request); ≈ 800 KiB durable storage per SPEND
  (ratio ≈ 1.0); one ~1 MiB gossip message registers a 14 000-witness charter. All
  three are now bounded ([§2.6](#26-resource-exhaustion-t5)).

---

## 5. Protecting AI agents that hold wallets (T2)

`sigil/agent_policy.py` (new; edits nothing else) expresses an owner's spending
policy for an autonomous agent's keys **in the existing lock language**, so the
constraints are enforced by witnesses and re-checked by recipients — **not** by the
agent's own, prompt-injectable code. Tested end-to-end in `tests/test_agent_policy.py`.

| Policy | Lock | What it stops |
|---|---|---|
| Co-signing | `all(sig(agent), sig(owner))` | A subverted agent cannot move the parcel without an out-of-band owner signature. |
| k-of-n threshold | `all(sig(agent), multi(k, cosigners))` | Large reserves need *k* independent approvers besides the agent. |
| Time-delay + early owner consent | `any(all(sig(agent), after(T)), all(sig(agent), sig(owner)))` | The agent cannot spend alone before `T`; the owner may approve an earlier spend by co-signing. This lock gives the owner no independent claw-back path. |
| Owner claw-back | `any(sig(owner), all(sig(agent), after(T)))` | The owner can reclaim the float at any time; the agent spends alone only after the window. |
| Cooperative payee allow-list | `all(sig(agent), sig(payee))` | The agent can complete a payment only with the named payee's counter-signature. |
| Capped float (structural) | small parcels `sig(agent)`, large parcels co-signed; owner sets the refill cadence | Approximates a per-period cap without on-chain state. |

**What the lock language *cannot* express** (enumerated in
`agent_policy.WHAT_LOCKS_CANNOT_EXPRESS`): (1) **unilateral payee allow-listing** —
a lock constrains the spender, never the output, and witnesses are blind to
outputs, so "only pay Acme" needs Acme's cooperation or an off-parcel policy signer
that inspects outputs before co-signing; (2) **true rolling per-period caps**,
(3) **rate/velocity limits**, (4) **aggregate-value conditions across inputs** — all
need state a stateless per-parcel lock cannot hold (delegate to a co-signing policy
server that keeps the counter); (5) **conditioning on asset/amount/memo/payee** —
the only non-signature predicates are the `after`/`before` clock and hash
preimages; (6) **in-place key revocation** — disabling a compromised agent key means
re-homing the parcels (claw-back), not editing the lock; (7) **owner veto without
spending** — withholding a co-signature only delays an agent until `T`.
Independent claw-back must be included when the lock is created, and consumes
the parcel before the agent spends it.

The honest summary: the lock language gives an owner **co-signing, delay, and
claw-back** as distinct lock policies. A time-delayed co-sign lock does not
itself provide claw-back; use an owner-only branch when that recovery path is
required. These controls can limit a single injected agent key's access to large
value. They **cannot** give amount-aware or stateful policy on their own; those belong to a
co-signing **policy server** (itself a `sig` in the lock) that applies the stateful
rules before signing — reducing the trust in the agent to the trust in that server.

---

## 6. Crypto agility and the post-quantum plan (T8)

Sigil v0 uses Ed25519 for owner unlocks, witness votes and charter signatures,
blind RSA-FDH for optional fee stamps, and BLAKE2b-256 for protocol hashes.
A cryptographically relevant quantum computer (CRQC) could forge Ed25519 signatures,
undermining both spend authorization and the evidence a recipient checks in a
dossier. The [safety proofs](VERIFICATION.md) assume unforgeable signatures.

Breaking RSA would allow counterfeit fee stamps. Stamp blindness is a separate
property. The issuer already knows its RSA private key, while
the buyer independently randomizes each issuance request. The ability to sign
a stamp does not by itself link a redeemed serial to its issuance transcript.
See the [stamp implementation](../sigil/stamps.py).

### 6.1 Declaring schemes in charters and locks

The clean seam is **domain-tagged, scheme-labelled keys**. Today `Sig` is
`Ed25519 over "sigil/v0/sig/" ‖ tag` (SPEC §2) and a lock leaf is `{op:"sig", pk}`.
Make the scheme explicit and negotiable:

* **Charters** gain a `schemes` field: the signature scheme(s) a version's witnesses
  use for votes, e.g. `["ed25519", "ml-dsa-65"]`. A vote then carries `scheme`, and a
  seal is valid if a quorum of **matching-scheme** votes verifies — or, for a
  **hybrid** window, each witness signs *both* and a vote is a pair, counted only if
  both verify. Charter signatures themselves move to the hybrid first (they are
  rarest and highest-value).
* **Locks** gain scheme-labelled leaves: `{op:"sig", pk, scheme}` and a **hybrid**
  via the *existing* combinators — `all(sig(pk_ed), sig(pk_mldsa))` for
  "both must sign". An `any` lock that still accepts Ed25519 alone retains that
  spending path even if the other branch uses a quantum-resistant scheme.
  A new verifier could interpret an unlabelled v0 key as Ed25519 for historical
  validation. Today's [Python](../sigil/locks.py) and
  [Rust](../rust/sigil-witness/src/locks.rs) lock validators require exactly
  `op` and `pk` on a `sig` leaf. They reject a third `scheme` field. Adopting
  the proposed wire format therefore requires upgraded validators.
* **Stamps** need a separately reviewed replacement that preserves both
  unforgeability and blind issuance. A larger RSA modulus remains vulnerable
  to a sufficiently capable quantum computer. The security of a VOPRF-based
  proposal depends on its underlying construction.

### 6.2 Candidate schemes and cost impact

Rust Ed25519 verification takes **≈ 40–53 µs** and signing takes **≈ 25 µs**, with a
32 B public key and 64 B signature. [Benchmarks](BENCHMARKS.md)

In the dossier study, the reference wallet kept all four votes per seal at n = 4
(quorum 3). The measured dossier size was **≈ 2.4 KB JSON per hop**. The study
estimated **≈ 0.9 KB per hop** for a compact binary encoding of the whole dossier.
The ZK-recursion work attributes **96–98 % of the guest cost** to signatures and
recommends **signature-scheme agility in charters**.
[Recursive proof study](research/RECURSIVE_PROOFS.md)

| Scheme | Pubkey | Sig | Verify (rel.) | Role |
|---|---:|---:|---|---|
| Ed25519 (today) | 32 B | 64 B | 1× (~50 µs) | baseline |
| **ML-DSA-65** (Dilithium, FIPS 204) | ~1.95 KB | ~3.3 KB | ~0.5–2× verify, sign slower | primary PQ signature for votes/unlocks |
| **SLH-DSA-128s** (SPHINCS⁺, FIPS 205) | 32 B | ~7.9 KB | fast verify, **very slow sign**, huge sig | conservative hash-based fallback / charters |
| Hybrid Ed25519 + ML-DSA-65 | ~1.98 KB | ~3.36 KB | ~both | migration window |

**Cost impact, concretely:**
* **Seals / dossiers blow up.** A vote's signature goes 64 B → ~3.3 KB (ML-DSA) and
  the key 32 B → ~2 KB. For a quorum of three votes, the raw keys and signatures
  alone total **~16 KB** (ML-DSA) or **~24 KB** (SLH-DSA). A per-hop comparison
  requires encoding the same dossier and vote count under each scheme. Dossier
  growth is already the #1 open problem
  (whitepaper §10). **This makes the recursive-proof roadmap (Phase 3) not optional
  but a prerequisite for PQ at scale** — a succinct proof hides and compresses the
  now-bulky signatures, which is exactly why that doc flags PQ: "STARK recursion is
  PQ-plausible; any SNARK wrap is not" ([RECURSIVE_PROOFS.md](research/RECURSIVE_PROOFS.md)).
* **Verification CPU** rises modestly for ML-DSA (comparable order to Ed25519) but
  loses Ed25519 batch verification's 30–50 % saving ([BENCHMARKS.md](BENCHMARKS.md))
  unless a lattice batch scheme is used.
* **Unlock size** per input grows the same ~50× for the signature, affecting request
  bodies (the 1 MiB cap and the storage-per-SPEND amplification of
  [§2.6](#26-resource-exhaustion-t5) both get worse).

### 6.3 Migration path

1. **P2:** specify how charter and lock encodings identify each scheme, how
   verifiers handle unknown schemes, and which versions can interoperate.
2. **P2:** implement dispatch in signers and verifiers, with compatibility tests
   for v0 encodings in both implementations.
3. **P3 (when hybrids standardise / a CRQC looms):** register ML-DSA-65; roll
   **charters** to hybrid first (rarest, highest value), then **new parcels'** locks
   to hybrid, then deprecate Ed25519-only acceptance via trust policy. Spending an old
   parcel into a hybrid lock changes who can authorize its next spend. Its dossier still contains Ed25519 signatures
   from earlier transfers and charters. Before relying on such an output, a
   migration needs an explicit rule for authenticating that legacy history
   once Ed25519 is no longer trusted. v0 defines no such rule.
4. **P3:** PQ or VOPRF stamps; and land recursive proofs (Phase 3) so PQ signatures
   do not explode dossiers.

**Do not implement beyond step 2 now** — the hybrid standards and libraries are still
settling, and premature lattice code is its own attack surface.

---

## 7. What cannot be made "AI proof" — and why

Being honest about the ceiling:

1. **Compromise of your own keys / agent subversion.** If an AI phishes or injects
   the holder's (or its agent's) signing key, it *is* the owner to every witness and
   recipient. The agent-policy locks ([§5](#5-protecting-ai-agents-that-hold-wallets-t2))
   raise the bar (co-sign, delay, claw-back) but cannot help if *every* required key
   is compromised. No value system can.
2. **`≥ f` corruption of a home you trust.** Quorum intersection is a theorem *given*
   `≤ f` Byzantine; it says nothing once an AI bribes/phishes/Sybils past `f`. Then
   it can double-spend colluding owners' coins (leaving slashable proofs) — but the
   math is spent. Sigil contains the blast radius (per-parcel homes, per-holder
   trust) and makes cheating self-incriminating; it cannot make `f+1` honest people
   out of `f+1` bribed ones.
3. **Losing your dossier.** The dossier *is* the money; an AI that deletes your only
   backup destroys your funds, with no ledger to restore from (README). Redundant
   encrypted backup is the only answer, and it is operational, not cryptographic.
4. **Liveness that depends on a counter-party.** BUG-5 showed that a
   counter-party could bind the honest input and vanish without leaving a death
   proof. Kill-switch inputs now turn that hostage into a bounded free option,
   but cannot remove the option itself.
   And the whitepaper §10.8 split (equivocation plus witnesses unreachable forever)
   can still lock an honest input. An AI that owns network timing maximises both.
   A complete fix for the second is open.
5. **Traffic/metadata analysis and dossier graph linkage.** Until recursive proofs
   land, recipients see full ancestry; an AI linking pseudonymous keys and timings
   deanonymises holders with *no* crypto break. Succinct proofs fix the data exposure
   but not all network-level timing analysis.
6. **A cryptographic break** (CRQC, or a flaw in Ed25519/RSA-FDH/BLAKE2b). Then the
   signature-based guarantees — including "witnesses cannot steal" — fall. Crypto
   agility ([§6](#6-crypto-agility-and-the-post-quantum-plan-t8)) is the only hedge,
   and it is a bet that migration beats the break.

Everything resting on **quorum-intersection math, signature unforgeability, and the
machine-checked theorem** is as AI-proof as mathematics is. Everything resting on
**people (honest operators, honest majority, secret keys, careful backups),
unspecified economics, un-proved code paths (wallet/validator), and un-broken
crypto** is exactly where a tireless, super-human adversary concentrates — and is
where this review found a critical counterfeit (BUG-1), a self-claiming bond
(BUG-6), a swap hostage (BUG-5), a way around deep confirmation (BUG-4), and a
third-party griefing path (BUG-2). Those identified defects have regression
fixes; the measured amplification and privacy limits remain relevant. Sigil's
design *minimises* the assumption
surface (no global state, no infrastructure that can steal, self-incriminating
cheating); it does not, and cannot, eliminate it.
