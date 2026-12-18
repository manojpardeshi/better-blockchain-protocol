# Sigil Protocol Specification — v0 (draft)

The key words MUST, MUST NOT, SHOULD and MAY are used as in RFC 2119.
The reference implementation in [`sigil/`](../sigil) is authoritative where this text is ambiguous.

## 1. Roles

| Role | Holds | Does |
|---|---|---|
| **Holder** (wallet) | keys, parcels, dossiers, trust policy | builds and authorises transitions, gathers seals, validates received parcels |
| **Witness** | a signing key, a per-sigil record table | votes on spend requests, processes releases, hands over evidence on rotation |
| **Constellation** | a charter chain | groups *n* witnesses; tolerates *f* = ⌊(*n*−1)/3⌋ faults; quorum *q* = *n* − *f* |
| **Standby member** | a signing key, a mirror log per charter version it stands by for | member of a charter's *successor committee* (§5.5): acknowledges mirrored bindings, and signs the next charter version when the current one dies |

There are no other roles. Witnesses never communicate with each other: a standby member's acknowledgements reach witnesses only inside the clients' requests (§5.5).

## 2. Conventions

* **Values** are JSON-native: objects, arrays, strings, integers, booleans, null. Byte strings are lowercase hex.
* **Canonical encoding** `enc(x)`: JSON, keys sorted, separators `,` and `:`, ASCII only, no NaN.
* **Hash** `H(tag, x)` = BLAKE2b-256(`"sigil/v0/" ‖ tag ‖ 0x00 ‖ enc(x)`), hex. Tags in use: `sigil`, `parcel`, `body`, `transition`, `charter`, `constellation`, `checkpoint`.
* **Signature** `Sig(sk, tag, x)` = Ed25519 over `"sigil/v0/sig/" ‖ tag ‖ 0x00 ‖ enc(x)`. Tags in use: `unlock`, `vote`, `charter`, `mirror`, `heartbeat`.
* **Amounts** are positive integers (booleans are not integers).

## 3. Objects

### 3.1 Parcel
```
parcel = {home: cid, asset: str, amount: int>0, lock: Lock, salt: str}
```
`home` is the id of the constellation that attests this parcel's sigil.

### 3.2 Sigil
```
sigil(p) = H("sigil", {home: p.home, lock: p.lock, salt: p.salt})
```
Wallets MUST use a fresh random salt (≥128 bits) for every receiving address.

### 3.3 References and assets
```
ref = {tx: tid, i: int}            parcel_id(ref) = H("parcel", ref)
```
Asset placeholders `""` (self) and `"mint:"` (self mint right) are legal only in genesis outputs. They resolve to `tid` and `"mint:" ‖ tid`. Any asset string starting with `"mint:"` is a **mint right** for the asset after the prefix.

### 3.4 Transition
```
body   = {inputs: [ref], outputs: [parcel], genesis: AssetCharter|null, memo: str}
header = {inputs: [[sigil, gen]], body: H("body", body)}
tid    = H("transition", header)
AssetCharter = {name: str, supply: int>0}
```
`header.inputs[k]` MUST correspond to `body.inputs[k]`. `gen` is the generation at which input *k* MUST be sealed.

### 3.5 Locks
```
Lock := {op:"sig",  pk}                 signature by pk
      | {op:"multi", k, pks}            k distinct signatures from pks (1 ≤ k ≤ |pks|, pks unique)
      | {op:"after", t} | {op:"before", t}   evaluator clock ≥ t  |  < t
      | {op:"hash", h}                  preimage x with BLAKE2b-256(x) = h
      | {op:"equivocation", witness}    a valid equivocation proof (§3.8) against witness
      | {op:"all", of:[Lock+]} | {op:"any", of:[Lock+]}
      | {op:"never"}
```
Objects MUST have exactly the listed keys. Depth ≤ 8, nodes ≤ 64, and at most 64 keys in all (`sig` keys plus every `multi` key list), so one evaluation checks at most 64 owner signatures. Evaluation is total and linear. An unlock carrying more than 64 equivocation proofs satisfies no lock: a lock has at most 64 nodes, so it never needs more, and the cap bounds the signature checks of one evaluation.

**Unlock** = `{sigs: {pk: sig}, preimages: {h: hex}, equivocations: [proof], expires: int}`. Signatures are `Sig(sk, "unlock", {sigil, tid, expires})`. `expires` is a time (seconds, same scale as `after`/`before`) chosen by the owner. It bounds when a witness may *newly* bind the sigil for this authorisation (§5.1), so an owner whose spend failed knows when no delayed request can still bind it (§4). All signatures in one unlock cover the same `expires`.

`eval(lock, unlock, sigil, tid, now)`: standard boolean semantics; signatures are checked over `{sigil, tid, unlock.expires}`, so changing `expires` invalidates them. When `now` is null (holder re-check), `after` and `before` evaluate to true. Holders do not check `expires` against any clock: once a binding exists, it may keep being voted and sealed after expiry.

### 3.6 Vote and seal
```
vote = {constellation, version, witness: pk, sigil, gen, tid, time, sig}
       sig = Sig(witness_sk, "vote", vote without sig)
seal = {constellation, version, sigil, gen, tid, votes: [{witness, time, sig}]}
```
A seal is **valid** for a registry *R* and convicted set *X* if, for charter `R[constellation][version]`, at least `q` distinct members not in *X* have valid votes. Each vote is rebuilt from the seal's own `constellation, version, sigil, gen, tid` plus the entry's `witness, time, sig`. Any other key in an entry is ignored and can never override a seal field.

### 3.7 Charter
```
charter_body = {name, version, witnesses: [pk], prev: H("charter", previous body) | null
                [, successor: {committee: [pk], dead_man: int>0}]
                [, checkpoint: H("checkpoint", S)]}
charter      = {body, sigs: {pk: Sig(sk, "charter", body)}}
cid          = H("constellation", body of version 0)
```
Version 0 needs no signatures. Version *v*+1 MUST be signed by a quorum of version *v*'s **authority**: its successor committee if version *v* has a `successor` clause (§5.5), otherwise its witnesses. A `committee` is a list of 1 to 128 distinct keys with its own fault bound *f*ₖ = ⌊(*n*ₖ−1)/3⌋ and quorum *q*ₖ = *n*ₖ − *f*ₖ, and `dead_man` is a period in seconds; a body without `successor` is hashed exactly as before the clause existed. `checkpoint` commits to the version's **checkpoint set** `S` (§5.7): a non-empty list of `[sigil, gen, tid]` entries (`gen` a non-negative integer), sorted by sigil, with distinct sigils. A body without it has the empty checkpoint set and is hashed as before. `sigs` may carry other signatures (a cooperative rotation of a version with a committee also carries its members' FREEZE signatures, §5.5); only the authority's count.

A charter names at most 128 witnesses and at most 128 committee members, and its encoding `enc(charter)` (body and signatures) is at most 64 KiB; a chain holding a larger one is invalid. Version 0 needs no signatures, so anyone can mint one: without these caps one gossip message could register a constellation of ~14,000 witnesses, or a name or junk signature map of nearly 1 MiB.

### 3.8 Equivocation proof
`{a: vote, b: vote}` where both votes are valid, `a.witness = b.witness`, `a.constellation = b.constellation`, `a.sigil = b.sigil`, `a.gen = b.gen`, and `a.tid ≠ b.tid`.

### 3.9 Death proof
A death proof for transition `(header, tid)` names an input `[s, g] ∈ header.inputs`, reveals that input's `parcel = {home, lock, salt}` with `sigil(parcel) = s`, and is one of:
* `{kind:"seal", sigil:s, gen:g, parcel, seal}`: a valid seal with `seal.sigil = s`, `seal.gen = g`, `seal.tid ≠ tid` and `seal.constellation = parcel.home`;
* `{kind:"votes", sigil:s, gen:g, parcel, votes}`: valid votes from at least `q` distinct members of one charter version of `parcel.home`, all with `sigil = s`, `gen = g`, `tid ≠ tid`.

The evidence MUST come from the target sigil's home. Constellations are permissionless, so a seal from any other constellation proves nothing about `s`; since the sigil commits to its home (§3.2), the home cannot be misstated.

### 3.10 Stamp
`{serial: hex, sig: hex}`, an RSA-FDH signature over `serial` by the witness's stamp key. The witness obtains it by blind-signing `FDH(serial)·rᵉ mod N`. Each serial is redeemable once.

### 3.11 Dossier
```
{transitions: {tid: {header, body, unlocks: {sigil: Unlock}}},
 seals:       {"sigil:tid": seal},
 charters:    {cid: [charter]}}
```

### 3.12 Settlement certificate
```
settlement = {header, inputs: [{parcel: {home, lock, salt}, seal}]}
```
`inputs[k]` corresponds to `header.inputs[k] = [s, g]`. It is **valid** if the lists have the same length and, for every *k*, `sigil(parcel) = s` and `seal` is a valid seal (§3.6) with `seal.sigil = s`, `seal.gen = g`, `seal.tid = H("transition", header)` and `seal.constellation = parcel.home`. A valid certificate shows that its transition is complete (§8), so by Lemma 2 no death proof for it can exist and none of its inputs can ever be released. A seal of one input alone shows no such thing: another input sealed to a different transition is a death proof (§3.9).

## 4. Holder obligations

1. A holder MUST NOT authorise two different transitions that consume the same sigil at the same generation, except after releasing a pledge under rule 3. Re-authorising the *same* transition (for example with a later `expires`) is allowed; it is not equivocation.
2. A holder MUST NOT authorise a transition at generation *g*+1 for a sigil until it holds a valid death proof (§3.9) for the transition it pledged at *g*. That transition can then never be sealed (§8 Lemma 2), so no second binding at *g* can follow; witnesses still bound to it at *g* are released with the same proof, and unbound ones accept *g*+1 directly (§5.1 step 6). The holder hands each witness the charter chains the proof's evidence comes from, considers the input free only once a quorum of the home answers unbound at a generation ≤ *g*+1 (otherwise it keeps the pledge and retries), and keeps the proof: before spending the input later it presents the proof again to any witness still bound below the new generation (one that missed the RELEASE, or a successor that inherited the binding, §5.5).
3. **Pledge release.** An authorisation of `(s, g, T)` that the holder failed to seal (a *pledge*) may be released, and a different transition of `s` at `g` authorised, only when both hold:
   * *expiry:* by the holder's clock, `now > E + skew`, where `E` is the latest `expires` it ever signed for `(s, g, T)` and `skew` bounds how far any honest witness's clock may lag the holder's (v0 default: 120 s). Then no honest witness will newly bind `s` to `T` (§5.1), however late a request arrives;
   * *no binding:* every member of the home's current charter answered STATUS, and none reports a binding to, or a vote for, `T` at `g`. An unreachable member might hold one. A member whose record of `s` is contested (§5.4) holds `T` as a candidate if it is one, and STATUS does not say which: it counts as a binding. If the charter names a successor committee (§5.5), every standby member also answered STATUS and none holds `(s, g, T)` in its mirror log: a mirrored binding is inherited by a successor's members if the home is taken over (§5.4), so it is not dead even though no witness holds it.
   * *current version:* the answers above are those of the version that is current when the holder decides. A holder that has not learnt of a rotation or succession would ask the retired members, which cannot show a vote the new members cast before `E`. So the holder learns the newest charter chain first, and then asks every member and standby member it consulted whether it is retired (`/v0/info`: a witness's `frozen`, a standby member's `fenced`, WIRE.md): if any says so, or cannot say, the pledge stays. A rotation or succession that has completed leaves at least *f*+1 honest members frozen (or *f*ₖ+1 honest standby members fenced), and rule 3 needs an answer from every member, so one of them says so whatever chain the holder knows; a frozen member is retired for good. A rotation that completes after the answers were read cannot newly bind `T` either, because `E + skew` has passed.

   Without the expiry condition, a request delayed in flight could bind `s` to `T` after the holder checked, and the holder would then authorise two transitions (rule 1). If a binding exists, the pledge stays: the holder may still complete `T` (re-authorising it with a fresh `expires`) or recover via a death proof (§5.2).
   **Rule 3a: a late report of a released transition.** When a holder has no pledge for `s` (a pledge released under rule 3, lost in a crash, or never made in a restored backup) and is about to authorise `T'`, rule 6 has it ask the members of the home for a binding or vote at its generation `g` for another transition. A holder MUST treat *any* such report as binding `s` elsewhere (and refuse), except as follows. It MAY set aside reports of a transition `T` when all of these hold:
   * *its own release:* the holder released `(s, g, T)` itself under rule 3, and kept the charter (hash) of the home that was current when it decided; no record of such a release, or one for a different charter now current, means no exception. Re-authorising `T` (rule 1) cancels the record;
   * *only released transitions:* every transition reported at `g`, by any member, is one the holder released this way. A member whose record of `s` is contested (§5.4), or a report of a transition without a record, is not set aside;
   * *at most f:* the number of distinct members that reported anything, plus the number of members of the current charter that did not answer STATUS, is at most *f* = ⌊(*n*−1)/3⌋.

   *Why this is safe.* Assume at most *f* members of the home's charter are faulty, that honest clocks lag the holder's by at most `skew`, and that an honest witness votes at most once per `(s, g)` (§5.1).
   1. *No seal depends on the holder's check.* Lemma 1 (§8) bounds the seals of `(s, g)` at one whatever the holder signs. Rule 3a therefore cannot produce two seals; the holder's check guards rule 1 (the owner never signs a second transition over one that may still be sealed, which would leave the coin split between two transitions or the second payment refused), and the cases below say when that is still guaranteed.
   2. *A released transition has no honest binder.* At release every member of the charter answered, and none showed a binding or vote for `T` at `g`; and `now > E + skew`, so no honest member newly binds `T` afterwards (§5.1 step 4), and a vote needs a binding, so none is cast. The charter is unchanged, so no new member can inherit a binding by ADOPT (§5.4: a rotation or succession can hand a binding to the new members from the evidence of a single faulty old member, whatever the expiry; that is why the record is tied to the charter and an exception does not survive one). Hence every member that shows `T` is faulty, there are at most *f* of them, and `T` can never collect the *q* = *n*−*f* > *f* votes of a seal. A report count above *f* contradicts the assumptions, so it is not set aside.
   3. *The silent members.* The exception also counts the members that did not answer, as if each held a binding. With reports and silences together at most *f*, at most *f* members can be bound away from `T'`, so the other *q* members can still all vote for `T'`: authorising it can be finished. (Step 2 already shows the silent members hold nothing for `T`; the count keeps the liveness of `T'` independent of that step.)
   4. *A wrong record cannot hide a seal.* If the record were wrong (a restored backup of a wallet that signed `T` again after the release), a transition holding a seal has at least *q* − *f* ≥ *f*+1 honest voters, which keep their votes for good and so are each reported or silent: more than *f*, so the exception fails by its third condition. The holder never signs over a sealed `(s, g)`, with or without the record.
   5. *What the exception does not cover, and why.* A report of a transition the holder has no record of may be honest and the transition may still seal: its authorisation may be unexpired, and members that answered "unbound" can still bind it. This is the pledge lost in a crash and the wallet restored from a backup that predates the authorisation; they refuse on a single report, as before. The same holds for a contested record, for a report under another charter, and whenever more than *f* members report or are silent.

   *Cost that remains.* A coin whose released transition one faulty member still shows is spendable again at once, but only while every member answers: *f* reports and one silent member refuse (until it answers). After a rotation or succession a faulty member of the new version showing a transition released before it again freezes the coin (the old record cannot be used). A holder that restores a backup older than a re-signing of a released transition may sign a second transition while the first is still live; at most *f* members are bound away (step 3), so no seal conflicts, but the coin can end up with both unsealed until a death proof (§5.2) frees it. Faulty members can still make a seal take longer by voting early, but a lone report no longer stops the owner from spending.

4. Receiving addresses MUST use fresh salts. A recipient SHOULD check that the received sigil is unbound at its home: at least a quorum of the home's current members answer STATUS and at most *f* of them report a binding. With fewer answers it MUST NOT accept the parcel (the silent members might be the ones holding the binding), and it MUST NOT accept a parcel its own dossier shows consumed.
5. A holder SHOULD keep verified-transition caches and MUST clear them when its trust policy changes.
6. **What a holder signs.** Before authorising, a holder MUST check that `header.body = H("body", body)`, that header and body list the same number of inputs, and that each of its own inputs appears at its own position with its own sigil and its current generation. It MUST NOT authorise while a live pledge of that sigil names another transition (at any generation), and SHOULD first ask the home's witnesses: if any reports a binding or vote at that generation for a transition it has no pledge for (a pledge lost in a crash), it MUST NOT authorise, except as rule 3a allows for a transition it released itself.
7. **What a holder accepts.** A recipient MUST accept a parcel only at an address it issued, exactly (`home`, `lock` and `salt`): a lock that merely includes the recipient's key may still be spendable by the payer. It MUST NOT credit two parcels with one sigil. Its trust policy is its own: charters a received dossier introduces are learned (to verify seals) but never trusted unless the owner adds them, and the policy MUST survive a restart. By default it trusts only its home and the constellations its owner configured. It MUST NOT trust a constellation merely because a witness served or gossiped its chain: any valid genesis chain is admitted by gossip, so anyone can make one appear on honest witnesses.
8. **Durability.** A holder MUST make every pledge, and the header and body it authorised, durable before any witness sees the authorisation. After expiry a pledge that bound nothing is released (rule 3); otherwise the holder completes the transition (re-authorising the same tid, rule 1) or aborts it with a death proof (rule 2).

## 5. Witness protocol

Per sigil, a witness stores `Record{gen=0, tid=null, header=null, vote=null, log=[], votes=[], settled=0}`. `settled` is 0, 1 (**settled**: a settlement certificate showed `tid` complete, §5.7) or 2 (**checkpointed**: the sigil is in the checkpoint set of the witness's charter version, §5.7). A record without `settled` (written before it existed) has 0.

A witness MUST make its records (and its frozen flag) durable before it releases a SPEND vote, a RELEASE result or a FREEZE response, so that a crash and restart can never lead it to vote twice at one `(sigil, gen)`.

**Refusing is safe.** A witness MAY refuse any SPEND or RELEASE outright, changing nothing: refusing to vote is abstention and refusing to release only delays a holder, so no refusal can produce a second vote at a `(sigil, gen)` or a seal. The resource bounds below (§5.1 steps 2a and 4, §5.2 step 1a, §5.5) and admission control (§5.6) rely on this. None of them applies to ADOPT or to a standby member's STANDBY (§5.5), which keep every verifiable entry that bears on a binding whatever its size: dropping such evidence could lose a sealed binding.

### 5.1 SPEND(req)
`req = {sigil, header, home, lock, salt, unlock, stamp?, mirror?}`

1. If inactive or frozen → reject. If stamps are required and `stamp` is missing, invalid or already redeemed → reject; otherwise redeem it.
2. `home` MUST equal this constellation's id.
   *(2a)* If `enc({home, lock, salt, unlock, header})` is longer than 32 KiB → reject (authorisation too large). This bounds what one request can make the witness store (the log keeps the whole authorisation, step 4); an ordinary authorisation is under 1 KiB and one with a 64-key `multi` lock under 20 KiB. Holders SHOULD keep locks and salts small enough that an authorisation fits.
3. **Authorisation:** `sigil({home, lock, salt}) = sigil`; `sigil` occurs exactly once in `header.inputs` with generation `g` (an integer, 0 ≤ `g` < 2⁶²); all header sigils are distinct; `unlock.expires` is an integer; `tid = H("transition", header)`; `eval(lock, unlock, sigil, tid, now)` holds with the witness's clock.
4. Let `r` = record(sigil).
   * If `r` is settled or checkpointed: return `r.vote` if `(g, tid) = (r.gen, r.tid)` and the witness holds that vote; otherwise reply **Conflict** carrying `r.vote` if `tid ≠ r.tid`, or reject (consumed). Stop here: a settled record never creates a vote.
   * `g < r.gen` → reject (stale).
   * `g > r.gen`: if `r.tid ≠ null` → reject (release first). Otherwise set `r.gen = g`. Skipping generations without voting is abstention and is safe.
   * If `r.tid = null`: if `now > unlock.expires` by the witness's clock → reject (authorisation expired); a witness MUST NOT newly bind a sigil on an expired authorisation. If `g ≥ 16` → reject (generation limit reached for this sigil). Each new binding is at a higher generation than the last, so a sigil collects at most 16 bindings and their releases; only the owner can bind its sigil, and an honest owner moves to a new generation only after a death proof released its pledge. So that funds never get stuck at the limit, a wallet moves a coin that reached generation 12 to a fresh address of its own (generation 0) before spending it otherwise (`Wallet.refresh`: run by `abort` for the coins it released, and by the CLI before each payment). The cap reads the record's generation, not the log, which ADOPT evidence from a Byzantine predecessor may pad with junk entries but can never raise. Otherwise bind `r.tid = tid`, `r.header = header`, append `{kind:"bind", gen:g, auth:{home, lock, salt, unlock, header}}` to `r.log`.
   * If `r.tid ≠ tid` → reply **Conflict** carrying the existing vote.
   * Otherwise return `r.vote`, creating and recording it on first use. (Re-voting an existing binding is allowed after expiry.) If the witness's charter version has a successor committee, it MUST NOT create the vote unless `req.mirror` holds valid mirror acks (§5.5) for exactly `(constellation, version, sigil, g, tid)` from at least *q*ₖ distinct committee members; otherwise it rejects the request and changes nothing. Returning a vote it already holds needs no acks. A witness that does not know its own charter version (a registry older than its store) cannot tell whether acks are needed, so it creates no vote.

A witness MUST NOT sign two votes with the same `(constellation, sigil, gen)` and different `tid`.

### 5.2 RELEASE(sigil, proof)
1. `r` = record(sigil). Require `r.tid` to be a transition or contested (not null), and `r` not settled or checkpointed (its transition is complete, so no death proof for it exists).
   *(1a)* If `enc(proof)` is longer than 128 KiB → reject (death proof too large). A death proof carrying the votes of all 128 members of a charter, for a parcel with a 64-key lock, is about 65 KiB; the release entry keeps the whole proof.
2. If `r` is contested: require `proof` to be a valid death proof for at least one of `r.candidates` (§5.4). For each candidate `(g, tid, header)` it kills, append a `release` entry for it to `r.log`, remove it, and set `r.gen = max(r.gen, g+1)`. Once no candidate is left, clear `tid` and raise `r.gen` past every generation of the witness's own votes. If exactly one candidate is left and the record's own log, read as ADOPT reads it (§5.4, releases included), has that candidate as its one live binding, at a generation above every other binding (dead or alive; at least as high if a verified seal settles its generation) and not below any of the witness's own votes, the record is bound to it (`gen`, `tid`, `header`; `abstain` if the witness voted another tid at that generation): this is the record ADOPT would have made of the same evidence together with these releases, and without it a candidate that nobody can seal while the record stays contested would be stuck for good (a release that was never mirrored, §5.5). Stop here.
3. Otherwise require `proof` to be a valid death proof for `(r.header, r.tid)` (§3.9).
4. Append `{kind:"release", gen:r.gen, tid:r.tid, header:r.header, proof}` to `r.log`, then set `r.gen += 1` and clear `tid`, `header`, `vote` and `abstain`.

### 5.3 STATUS(sigil)
Return `{gen, tid, votes}`. `votes` is every vote this witness ever cast on the sigil, except that a checkpointed record keeps only its vote for exactly `(gen, tid)`, if any. Anyone may query. It is used for death proofs and freshness checks.

### 5.4 FREEZE(next_charter) / ADOPT
* FREEZE(next_charter, checkpoint?): require `next_charter.prev = H("charter", current body)`. If `next_charter` carries `checkpoint`, the request MUST carry its checkpoint set `S` with `H("checkpoint", S) = next_charter.checkpoint`, and the witness checks the two conditions of §5.7 (every entry of `S` matches one of its settled or checkpointed records; every checkpointed record is in `S`); a body without `checkpoint` requires that it holds no checkpointed record. Otherwise reject, changing nothing. A witness freezes for exactly one successor: if already frozen for a different `next_charter`, reject. Persist `H("charter", next_charter)` and set frozen (no further votes, releases or settlements, ever). Return a signature on `next_charter` and the evidence `{sigil: log ‖ [{kind:"vote", vote} for every vote this witness cast on sigil]}` for every sigil **not** in `S`.
* The new charter is valid once a quorum of current members have signed it.
* A member of version *v* > 0 MUST enter it by ADOPT, never by joining bare; only version 0 has no predecessors to inherit from. Over the wire (WIRE.md "Rotation") FREEZE and ADOPT are operator calls, since anyone able to send FREEZE could halt a witness for good.
* ADOPT(snapshots, checkpoint?), run by each member of the new version. If the new charter carries `checkpoint`, the call MUST carry `S` with `H("checkpoint", S) = checkpoint`, or the witness refuses to adopt. Every `[s, g, tid]` in `S` becomes a checkpointed record `{gen: g, tid, settled: 2}` with no header, candidates or log, whose `votes` (and `vote`) keep only the adopter's own vote for exactly `(g, tid)`; snapshot entries for those sigils are ignored. For every other sigil, collect the union of log entries from all snapshots, each distinct entry (by `enc`) once, in the order first seen (a snapshot that is not an object, a log that is not a list and an entry that is not an object are skipped: like any unverifiable evidence, they count as omitted). Honest predecessors hand over the same entries, so keeping repeats would multiply a sigil's log by the number of signers at every rotation. Then:
  * keep `bind` entries whose `auth` passes §5.1 step 3 with `now = null`; each gives a pair `(g, tid)`;
  * collect `dead` = the tids of `release` entries whose death proof verifies against their stated header;
  * `alive` = kept bindings whose tid is not in `dead`;
  * `own` = the adopter's own earlier votes on the sigil: valid `vote` entries signed by its own key for this constellation, plus any it already holds (a re-used key MUST bring its own votes);
  * exactly one alive `(g, tid)` that is the **top of the evidence** (every other kept binding, dead or alive, is at a generation below `g`, or at most `g` when the evidence holds a valid seal for `(g, tid)`), and no vote in `own` is above `g` → record `gen = g`, bound to `tid`; if `own` holds a vote at `g` for another tid, mark the record **abstain**: it never votes at `g` (a release still moves it on);
  * otherwise, if any binding is alive → record **contested** with `candidates` = the alive `(g, tid, header)`, at `gen = max over kept bindings of (g+1 if dead else g)`. A contested record rejects all spends; RELEASE removes candidates as they are proven dead (§5.2). Two tids bound at one generation mean the owner equivocated there, and the evidence cannot show which one (if either) a quorum sealed. Inheriting the surviving one could seal a second tid at a generation whose sealed tid was later released;
  * none → record unbound at `gen = max over kept bindings of (g+1 if dead else g)`, raised to one past the highest generation in `own`, or 0.
  * **The new record's log** keeps only the evidence that verified and bears on a binding, in the order first seen: the kept `bind` entries, `release` entries whose death proof verifies for a tid of a kept binding, and `seal` entries whose seal verifies for a kept `(g, tid)`. Everything else is dropped: unverifiable entries, `vote` entries (an adopter needs only its own votes, which go to `own`, and a re-used key brings its own), and releases or seals of transactions no kept binding names (anyone can build a header naming a consumed input and "prove" it dead). Otherwise a Byzantine predecessor could pad a sigil's log, and every later version would carry the padding forward. Dropping these changes no decision: an honest witness logs a release or seal only for a transaction it bound, so the binding travels with it, and a dropped entry only ever bears on transactions absent from this evidence. A sigil whose evidence keeps no entry (and for which the adopter holds no vote) gets no record at all: it is unbound at generation 0, exactly as an absent record, and a made-up sigil key holding only junk is not handed on.

  A witness therefore never signs two tids for one `(constellation, sigil, gen)`, even across charter versions, so §3.8 equivocation proofs cannot be manufactured against an honest key.

### 5.5 Succession (dead-man takeover)

Rotation needs a quorum of the current version to FREEZE. If that version dies (its members are gone, or fewer than *q* of them will ever answer again), no FREEZE can be had and every parcel homed there is stranded. A charter MAY therefore name a **successor committee** (§3.7): standby members who mirror the version's evidence while it lives and, once it is dead, sign the next version themselves. That is a **succession**. Its safety rests on no timing assumption at all:

* a version with a committee never votes on a binding that a quorum of its committee has not first stored (**mirror before vote**);
* a standby member that has signed a successor never stores anything for that version again (**fence**).

A vote's mirror quorum and a succession's signing quorum share an honest standby member, whose handed-over log therefore holds the binding behind the vote. The successor's members ADOPT from those logs with the §5.4 rule, so they inherit every binding a seal of the dead version could rest on, whether that version was dead, merely partitioned or Byzantine.

**Standby record**, per standby member and `(cid, version)`: `{mirror: {sigil: [entry]}, fenced: H(successor body) | null, heard: {pk: time}, since: time}`, made durable like witness records (§5) before any answer.

* **STANDBY(snapshots, checkpoint?).** A member of version *v*'s committee enters standby for `(cid, v)` with the snapshots that version *v*'s members ADOPT (§5.4), and with version *v*'s checkpoint set `S_v` if its charter carries one (checked against its hash, else refused); it keeps `S_v`: for a rotation the freezing members' (and the previous committee's), for a succession the signing standby members', for version 0 none. Their entries become its initial mirror log, and `since` is set to its clock. It MUST NOT acknowledge, sign or fence for `(cid, v)` before. (The handover must reach the committee while the predecessors' snapshots can still be fetched; a committee that never entered standby can never sign, which costs liveness, not safety.)
* **MIRROR(req)**, `req = {sigil, header, home, lock, salt, unlock, version}`: require `home = cid`, `version = v`, not fenced, and that the authorisation passes §5.1 step 3 with `now = null`; let `(g, tid)` be what it binds. Append `{kind:"bind", gen:g, auth:{home, lock, salt, unlock, header}}` to `mirror[sigil]` (once per `(g, tid)`), make it durable, and answer the **mirror ack** `{constellation, version, member, sigil, gen, tid, sig}` with `sig = Sig(member_sk, "mirror", ack without sig)`. A standby member also stores `release` entries whose death proof verifies (§5.2); they need no ack and only help the successor see bindings that died.
* **SPEND** at a witness of a version with a committee needs *q*ₖ mirror acks before it creates a vote (§5.1). Clients collect them: the acks for one `(sigil, g, tid)` serve every witness of the version.
* **HEARTBEAT(challenge).** An active, unfrozen witness answers `Sig(sk, "heartbeat", {constellation, version, witness, challenge})`. Standby members probe the members of their version with fresh challenges and record in `heard` when each last answered.
* **SUCCEED(next, sigs, checkpoint?)** to a standby member of `(cid, v)`: require `next.prev = H(charter v)`, `next.version = v + 1`, that the member is in standby for `(cid, v)`, and that it has not fenced for a different successor. If `next` carries `checkpoint`, the request carries its set `S` (hash checked); the extension rule `S_v ⊆ S` must hold (§5.7), and for a dead-man takeover `S = S_v` exactly (the committee cannot check settlements). A `next` without `checkpoint` requires `S_v` empty. Then require one of:
  * *cooperative:* `sigs` holds valid signatures on `next` from a quorum of version *v*'s witnesses (their FREEZE, §5.4);
  * *dead man:* fewer than *q*ᵥ distinct members of *v* answered a heartbeat during the last `dead_man` seconds of the member's clock, and it has been in standby for at least `dead_man` seconds.

  Persist `fenced = H(next)` (the member never acknowledges or stores for `(cid, v)` again, also after a restart), then answer `Sig(sk, "charter", next)` and its snapshot, its whole mirror log in §5.4 snapshot format, minus the sigils in `S`. Asked again for the same `next` it answers the same; for another one it rejects.
* **The new version.** Its members ADOPT (§5.4) from the snapshots of the standby members that signed; for a cooperative rotation also from the freezing members' snapshots. A key that served in an earlier version MUST bring its own votes, as in §5.4. If the new charter names a committee, that committee enters STANDBY with the same snapshots.

**Resource bounds.** Like a witness (§5.1, §5.2), a standby member bounds what one request can make it store, and a refusal changes nothing; it only withholds an ack, and without acks no vote is created, which costs liveness, never safety:
* MIRROR refuses an authorisation `enc({home, lock, salt, unlock, header})` longer than 32 KiB, a binding at a generation ≥ 16 that it does not hold yet, and a fifth distinct transition of one `(sigil, g)` (an honest owner binds one transition per generation and authorises another only after the first expired unbound, §4 rule 3; only the owner can authorise its sigil). A binding it holds is acknowledged again regardless.
* A release entry is stored only for a binding the member holds, with a death proof of at most 128 KiB, and once per tid: anyone can build headers that name a consumed input, so releases of other tids would be unbounded junk.
* STANDBY keeps every verifiable entry of the snapshots it is given, each distinct entry (by `enc`) once, and drops the rest, much as ADOPT does (§5.4): it keeps the `bind` entries whose authorisation is valid with `now = null`, the `release` and `seal` entries that verify for a kept binding, and the `vote` entries signed by a member of the version they name, for a sigil with a kept binding or by a member of the version handed over (a re-used key's own votes, which ADOPT reads). Unlike ADOPT it also keeps, for a kept binding with no verified release, up to four releases whose death proof passes every check of §3.9 that needs no charter (the parcel hashes to the named input, which the header lists at that generation, the evidence names another tid of that home) but cites a charter version it does not know (no chain for the home, or not that version yet): it cannot verify them, a later adopter that knows the chain can. Each is within the 128 KiB proof cap. A `note_release` whose proof verifies replaces those it holds for the tid. Junk would otherwise be handed on to every later committee. Whoever drives a handover, and a holder sending `note_release`, also hands over (gossips) the chains the death proofs cite.
* A member that signs a successor fences at once, so whoever drives a dead-man takeover first asks every standby member, read-only, whether the version is dead for it (`dead` in its info) and sends SUCCEED only once a quorum says so: asking members one by one could fence a minority and leave a live version unable to collect *q*ₖ acks. A member's view can still change between the two phases; a successor body that some member signed must then be completed (cooperatively, §5.4), never abandoned. Until it is, the home cannot collect *q*ₖ acks and casts no vote, and a wallet's pledge addressed to it stays (the fail-closed release rule keeps a pledge while any standby member is fenced): this is the safe state, not a loss. `RemoteNetwork.succeed` then fails saying that *n* members signed and are fenced and that this same successor (same new members and committee) must be completed, by a retry or by a rotation to them. If the successor's members and keys are destroyed, nothing can complete it and the home stays halted; that is an operator failure, not a protocol one, and nothing frees the pledges.
* SUCCEED refuses a successor body whose charter could never be valid (`enc({body, sigs: {}})` over 64 KiB, §3.7) instead of fencing for it.
* A witness checks at most one ack per committee member (the first one for the binding), so a request stuffed with forged acks costs no more signature checks than an honest one. Admission control (§5.6) applies to standby members as to witnesses; the operator calls are never limited.

A version with a committee is rotated as in §5.4 (its members FREEZE and sign), but the new charter is valid only with the committee's signatures (§3.7), so whoever drives the rotation passes the members' signatures to SUCCEED. The committee is thus the one authority over a version's successor: two different successors would need two committee quorums, and an honest standby member signs one, as FREEZE binds a witness to one successor. Charter chains therefore never fork.

**Holders** verify a succession like any rotation (§3.7). Seals of every version, the dead one included, stay valid: the dead version's honest members can no longer create votes for unmirrored bindings (no honest standby member acknowledges after fencing), and every binding behind an honest vote they ever cast, before or after the succession, is in the successor's evidence. Old-version seals therefore cannot conflict with the successor's.

**Assumptions.** Safety (§8) needs, besides the §8 fault bound on every version, at most *f*ₖ Byzantine members in each committee, and nothing about time. Liveness needs:

* **(L1) progress.** A version with a committee makes progress only while a quorum of its committee answers MIRROR, and is rotated only while one answers SUCCEED.
* **(L2) no premature succession.** If at least *q*ᵥ members of version *v* stay active, every honest standby member reaches each of them within Δ, probes at least every *P* seconds, and clocks drift by at most σ over `dead_man`, then `dead_man` > *P* + Δ + σ keeps every honest standby member from signing a succession of *v*.
* **(L3) recovery.** If fewer than *q*ᵥ members of *v* are active from some time on, and at least *q*ₖ honest standby members are up, in standby and reachable by the operator who drives the succession, a succession of *v* can be signed `dead_man` seconds after the last heartbeat that counted.

**What is impossible without synchrony.** A standby member cannot tell a dead version from a partitioned one: both are silent. Suppose a witness released a vote before a committee quorum held its binding. The adversary delays the binding past any `dead_man`, the version then dies, and a holder keeps the seal; the successor never learns of it and can seal another transition of the same sigil, a double spend. So any succession that is safe under arbitrary delays must store every voted binding at an honest member of every possible signing quorum before the vote leaves, which is mirror before vote. A dead-man timer over asynchronous mirroring (gossip or pull) without that gate is safe only if no live version is cut off from its committee for longer than `dead_man`, a synchrony assumption this design does not make. Here Δ, *P* and σ bound only liveness.

**Accepted failure modes.**

* The committee is part of the home's availability: no MIRROR quorum, no new votes (L1). A committee that loses its quorum forever halts its version for good (no votes, no rotation, no succession). Size committees for availability and rotate the home to a new committee while the old one is healthy.
* A partition longer than `dead_man` between a live version and its committee lets the committee succeed it. That is safe; it retires the version's members, whose existing seals stay valid.
* Releases that were never mirrored make the successor's records contested (§5.4) until someone presents a death proof or seal (`deep_confirm` and `abort` do). Only the owner who aborted holds the death proof, so the reference wallet keeps it after spending the coin and shows it again before it hands a payment over and when a payee's deep confirmation of that history fails (`Wallet.represent_releases`); the proof kills the old candidate, and the payment's own seal (or, if it is still unsealed, the record's lone live binding, §5.2) settles the rest.
* Once succeeded, a version's keys are retired keys whose operators may be gone; long-range forgery with them (§9) is likelier, so holders SHOULD deep-confirm history sealed by a succeeded version (the reference wallet does).
* A committee with more than *f*ₖ Byzantine members can sign a successor at will, exactly as a corrupt quorum of a version can rotate; holders who trust a home trust every committee its chain names. Like a corrupt quorum, it cannot steal (§8).

### 5.6 Admission control
A witness reachable from the open network MUST limit what anonymous clients can make it do, and MUST refuse a request it does not admit before processing it (no state change; see "Refusing is safe" above). Two mechanisms exist:
* **Rate limits** (WIRE.md "Admission control"): a token bucket per client address. This is the default for a witness listening on a non-loopback address. It needs no payment system, so it is the only mechanism that works out of the box.
* **Stamps** (§3.10): SPEND requires a prepaid blind stamp. Stamps price attention without letting the witness discriminate, but the protocol core does not say how a stamp is paid for: a witness that sells stamps to anyone who asks (`sell_stamp` is a blind RSA signature) limits nothing. The reference implementation therefore makes `sell_stamp` an operator call and sells stamps through a stamp desk that takes a Sigil payment first (docs/WIRE.md "Stamps are sold through a desk"); a deployment that sells stamps SHOULD require them in addition to the rate limit.

The rate limit is not normative in its parameters (WIRE.md gives the defaults). An attacker with many addresses gets proportionally more capacity; stamps with real payment are what price that out.

### 5.7 Settlement and checkpoints (compaction)

A witness keeps a record for every sigil it ever bound, forever: it never sees outputs, so it cannot tell a forgotten sigil from a fresh one, and forgetting a consumed sigil lets its owner spend it again (docs/COMPACTION.md §2). What is bounded is the cost per consumed sigil.

* **SETTLE(settlement)** (§3.12), to a witness of `C`. If inactive or frozen → reject. If `enc(settlement)` is longer than 512 KiB → reject. Require at least one input with `parcel.home = C`, and let `held` be those inputs `[s, g]` whose record the witness **already holds bound to exactly `(g, tid)`** (`tid = H("transition", header)`; not contested, released or absent); if `held` is empty → reject. Require every seal of the certificate to be from the **current charter version of its home** as the witness's registry knows it, and the certificate to be valid. Then set `settled = 1` on each record of `held` (nothing else changes), make it durable, and answer `{settled: [sigil]}`.
  SETTLE never creates, changes or rewinds a binding. Otherwise retired keys, which may sign anything, could rebind a consumed sigil to a forged transition (STATUS, deep confirmation (§9) and the next checkpoint would then carry the forgery), freeze an unspent sigil, or rewind a record released and spent again at a later generation. Seals from retired versions are refused so that retired keys of *another* home cannot make a dead transition look complete and freeze an honest owner's input (its kill-switch recovery, §9). **Residual assumption:** the witness knows the current charter of every home a certificate names (holders gossip the chains first, as for death proofs); a witness with a stale registry for a home that has since rotated accepts that home's retired version as current, so an attacker holding a quorum of those retired keys could still freeze one of this witness's bindings to a dead transition (liveness of that owner, never a second vote). A transition sealed under an earlier version of the witness's own home is settled with a fresh seal of the current version (its members re-vote the binding they hold), or not at all.
* **SETTLED** (operator call): answer every settled or checkpointed record as `[sigil, gen, tid]`, sorted.
* **Choosing a checkpoint.** Whoever drives a rotation MAY put a checkpoint set `S_{v+1}` in the next charter. It SHOULD be version *v*'s set `S_v` plus entries that **every** member it will ask to freeze holds settled (SETTLED); since settled records only accumulate, they all accept, and the rotation needs the same members as without a checkpoint. It MUST NOT add an entry that only some of them hold: a member lacking it refuses to freeze, the rotation then depends on the others, faulty ones included, and members that froze are bound to that charter for good; an honest member that missed a vote can never settle that sigil. So a member that answers with little (a Byzantine one, or one that missed votes) limits compaction, never rotation. `S` grows with every consumed sigil (about 140 bytes each), and the whole set travels with every rotation.
* **Versions.** A daemon that understands checkpoints announces `features: ["checkpoint"]` in its info (WIRE.md). A daemon from before compaction accepts a charter body with `checkpoint` (it does not check unknown keys) but ignores the set, and would treat checkpointed sigils as fresh, so every member of the next version, and every standby member of its committee, MUST run a version that understands checkpoints before any rotation that carries one. The reference driver enforces this from the `features` each announces (an announcement is a daemon's own claim, not a protocol guarantee): it puts a checkpoint in a charter only if all of them announce it; once a chain carries a checkpoint, a rotation onto members that do not announce it is refused. An older daemon refuses to FREEZE for such a body (it is not a body it can build), which is safe. A store that holds a settled or checkpointed record carries a `format` entry: a Rust binary from before compaction refuses the unknown entry kind and a Python one fails on the `settled` field, so a rollback fails loudly rather than handing log-less records over as nothing.
* **Rules for signers.** A member of version *v* freezes for a charter with set `S` only if (1) every entry `[s, g, tid]` of `S` matches a record it holds settled or checkpointed at `(g, tid)` and (2) every record it holds checkpointed is in `S` (**extension rule**: `S_v ⊆ S_{v+1}`). A standby member checks (2) against the `S_v` it entered standby with. Rule (2) is the safety rule: a checkpointed record has no log, so a sigil dropped from the next set would reach the next version as fresh. Rule (1) is for liveness: with a quorum of signers, at least one honest member checked every entry, so `S` names only consumed sigils.
* Holders SHOULD send SETTLE for every transition they complete to every member of every input's home (the reference wallet does). Unsettled sigils keep full records and are handed over as before.

A version that never rotates keeps full records; rotating to the same keys compacts it.

## 6. Holder validation

`verify(dossier, ref)`: verify each charter chain (§3.7), then verify `ref.tx` and, recursively, its ancestors (memoised). A transition `tid` is valid if and only if:

1. `H("transition", header) = tid` and `H("body", body) = header.body`.
2. Outputs are non-empty and every output is a well-formed parcel (exact keys, amount > 0, well-formed lock).
3. **Genesis** (`body.genesis ≠ null`): no inputs; outputs use only `""` or `"mint:"` assets; the sum of output amounts equals `genesis.supply`.
4. **Spend**: inputs are non-empty; `|body.inputs| = |header.inputs|`; input refs are distinct; header sigils are distinct; and for each *k*:
   * `p` = resolved output at `body.inputs[k]` (its transition is valid), and `sigil(p) = header.inputs[k][0]`;
   * `seal = dossier.seals[sigil:tid]` exists, with `seal.sigil = sigil`, `seal.tid = tid`, `seal.gen = header.inputs[k][1]` and `seal.constellation = p.home` (the key a dossier files a seal under is the sender's word: a valid seal of another transition of the input, filed under this one, seals nothing);
   * the holder's policy trusts `p.home`, and the seal is valid (§3.6) with convicted witnesses excluded;
     A seal that is valid without the exclusion but lost its quorum with it (a vote it counted is a witness's, convicted since) is no reason to refuse yet: the holder MAY ask the home's current members to vote again for the binding they hold (their SPEND request is the payer's own, from the dossier; a member of a successor version holds the binding too, §5.4, and an expired authorisation does not matter for a binding already held) and use the fresh seal if it is valid under its own policy (`Wallet.reinforce_seals`; `receive` does). A holder that knows a conviction never counts that vote when it seals either.
   * `eval(p.lock, unlocks[sigil], sigil, tid, null)` holds.
5. **Conservation**: outputs contain no placeholder assets. For every base asset *X*, `in(X) + in(mint:X) = out(X) + out(mint:X)` and `out(mint:X) ≤ in(mint:X)`.

To accept a received parcel, the holder MUST also trust its `home`.

### 6.1 Delta dossiers
A payee MAY tell a payer which transitions it already holds in its own dossier, and the payer MAY then omit those transitions and their ancestry from the dossier it hands over. The payee verifies the parcel against the union of its own dossier and the received one, its own entries winning (a received entry never replaces one it holds), and applies its whole policy, deep confirmation included, to the full ancestry, exactly as if the payer had sent everything. Nothing is trusted that the payee did not verify itself, and the payee still holds the full ancestry of what it accepts, so it can pay onward. A payee MUST NOT name a transition it has dropped.

## 7. Parameters (v0)

| Parameter | Value |
|---|---|
| Hash | BLAKE2b-256 |
| Signatures | Ed25519 |
| Stamp signatures | RSA-FDH, ≥ 2048-bit modulus (1024 allowed only in tests) |
| Fault bound | *f* = ⌊(*n*−1)/3⌋, *q* = *n* − *f* |
| Lock limits | depth 8, 64 nodes, 64 keys |
| Charter limits | 128 witnesses, `enc(charter)` ≤ 64 KiB |
| SPEND authorisation (§5.1) | `enc({home, lock, salt, unlock, header})` ≤ 32 KiB; new bindings only at generations < 16 |
| RELEASE death proof (§5.2) | `enc(proof)` ≤ 128 KiB |
| SETTLE certificate (§5.7) | `enc(settlement)` ≤ 512 KiB |
| Admission control (§5.6, WIRE.md defaults) | 20 requests/s per client, bursts of 100, off loopback |
| Authorisation lifetime (wallet default) | `expires` = now + 600 s |
| Clock-skew margin for pledge release (wallet default) | 120 s |
| Committee fault bound | *f*ₖ = ⌊(*n*ₖ−1)/3⌋, *q*ₖ = *n*ₖ − *f*ₖ (§5.5); at most 128 members |
| MIRROR (§5.5) | authorisation ≤ 32 KiB; new bindings only at generations < 16; at most 4 transitions per `(sigil, g)` |
| Standby release entries (§5.5) | only for held bindings; `enc(proof)` ≤ 128 KiB |
| Dead-man period (recommended) | `dead_man` ≥ 86 400 s, and well above probe period + delay + clock drift (§5.5 L2) |
| Heartbeat probe period (reference standby) | 60 s; heartbeats with a challenge the standby member chose |

## 8. Safety argument

**Definitions.** A transition `T` is *complete* if, for every `[s, g] ∈ T.header.inputs`, a valid seal for `(s, g, T)` exists. Assume each constellation version has at most *f* Byzantine members, and let *n* > 3*f*.

**Lemma 1 (one seal per generation).** For fixed `(s, g)` and charter version, at most one tid has a valid seal. *Proof:* two seals need 2*q* votes among *n* witnesses, so they share at least 2*q* − *n* ≥ *f*+1 witnesses, at least one of them honest. An honest witness votes at most once per `(s, g)` (§5.1).

**Lemma 2 (death proofs are sound).** If a valid death proof exists for `T` on input `(s, g)`, then no valid seal for `(s, g, T)` ever exists. *Proof:* The proof's evidence is from `s`'s home (§3.9), the only constellation whose seals count for `s`. (seal kind) by Lemma 1. (votes kind) *q* votes for other tids include at least *q* − *f* honest witnesses who will never vote `T` at `(s, g)`, so `T` can get at most *n* − (*q* − *f*) = 2*f* < *q* votes. ∎ Because a header fixes `g`, seals for `s` at other generations don't count toward `T`.

**Theorem (no double consumption).** No sigil `s` is an input of two different complete transitions. *Proof sketch:* suppose `T₁` needs `(s, g₁)` and `T₂` needs `(s, g₂)`, and both are complete.
*Case g₁ = g₂:* contradicts Lemma 1.
*Case g₁ < g₂:* the seal for `(s, g₂, T₂)` has at least *f*+1 honest voters, and so does the seal for `(s, g₁, T₁)`. These two honest sets have sizes adding up to more than the *n* − *f* honest witnesses, so some honest witness *w* is in both. *w* voted `T₁` at `g₁` and later voted at `g₂ > g₁`. Since *w* was bound at `g₁`, it could only advance by RELEASE, which required a valid death proof for `T₁`. By Lemma 2, `T₁` is not complete. Contradiction. ∎

**Rotation.** Every seal of version *v* shares at least one honest witness with the quorum *F* that froze and signed version *v*+1, and that witness's log contains the binding (with the owner's authorisation, which successors can verify). After freezing, at most *f* honest members of *v* are unfrozen, which is fewer than the *q* − *f* honest votes a new seal needs, so no new seal of version *v* can form. ADOPT therefore keeps every sealed binding as alive (or dead with proof). If a sealed binding `(g, u)` is alive, the new version either binds `u` at `g` or is contested with `u` as a candidate, and leaves `g` only once `u` is proven dead. If `u` is dead, `(g, u)` is still in the evidence, so an alive sibling at `g` makes the record contested and otherwise the record is unbound past `g`. Either way the new version never votes a second tid at `g`. This rule is model-checked in `formal/MC_rot_sibling*.cfg`. The **contested** state only arises when an owner authorised two transitions at one generation. The resource bounds do not touch this argument: a refused SPEND or RELEASE is a step the witness does not take (abstention), and ADOPT keeps every verifiable entry, dropping only exact repeats, so the evidence is the same set (the TLAPS rotation proof, `formal/SigilRotProofs.tla`, models the log as a set of bind and release entries, and SPEND and RELEASE as actions a witness may always decline).

**Succession.** Let version *v* have committee *K*. Every honest vote of *v* was created with mirror acks from a quorum *A* of *K* (§5.1), so every honest member of *A* had stored its binding first; a succession of *v* is signed by a quorum *T* of *K*, whose honest members never store anything for *v* after signing (§5.5). With at most *f*ₖ Byzantine members, *A* and *T* share an honest member, and its snapshot, handed to the successor, holds the binding. This holds for votes cast after the succession too: such a vote's acks were collected from members of *A*, and the honest one in *A* ∩ *T* acknowledged before it fenced. Every seal of *v* has at least *f*+1 honest voters, so the successor's evidence holds every binding a seal of *v* rests on. The committee entered standby with the snapshots of the quorum that created *v*, so by induction the successor's evidence also holds, for every earlier version, the snapshots of a freezing quorum or the logs of a signing committee quorum, exactly what the Rotation argument needs. ADOPT is the §5.4 rule, so that argument applies unchanged: the successor never votes a second tid at a sealed `(s, g)`, and a dead, partitioned or Byzantine predecessor cannot produce a seal that conflicts with it. Two successors of one version would need two committee quorums of signatures, and an honest standby member signs one, so charter chains do not fork. `formal/SigilSuccProofs.tla` proves this for unbounded numbers of versions, witnesses, committee members, sigils, transitions and generations (4,208 obligations, docs/VERIFICATION.md §1c), with no timing assumption. The resource bounds of §5.5 leave the argument unchanged: each is a MIRROR a standby member declines, and STANDBY keeps the evidence as a set, filtered as ADOPT filters it (only entries ADOPT would drop anyway are dropped).

**Compaction** (§5.7). A settled or checkpointed record never creates a vote and never releases, so every run with settlements and checkpoints is a run of the protocol without them in which those witnesses decline those requests, which refusing-is-safe allows. A checkpoint replaces the omitted evidence by something stronger: the rotation argument needs, for every seal of *v*, an honest member of the freezing quorum whose snapshot holds the binding; with a checkpoint that snapshot holds it unless the sigil is in `S`, and then every adopter records it checkpointed. `S` reaches every adopter intact because its hash is in the charter a quorum signed, and ADOPT refuses to run without it. By the extension rule, which a quorum of signers (freezing members, or standby members for a succession) contains an honest member to enforce, a sigil never leaves the checkpoint set again, so the evidence it no longer has is never needed. Hence every vote of a compacted run is a vote of an uncompacted one, and the theorem, Lemma 1 across versions and honest non-equivocation, which are properties of the vote set, carry over (docs/COMPACTION.md §4). `formal/MC_ckpt.cfg` model-checks this on three versions; dropping the extension rule, or forgetting checkpointed sigils, gives a double spend (`MC_ckpt_*_mutant.cfg`).

**Holders cannot be robbed by witnesses.** Rule 6.4 re-checks the owner's unlock, so even a seal produced by a fully corrupt quorum can't spend a parcel without its lock's signatures. Witnesses enforce time locks; holders accept time conditions on the quorum's word.

**Mechanised check.** `tests/test_model_check.py` explores adversarial schedules against the real witness code. The adversary controls the owner and a Byzantine witness that signs anything and joins every seal and death proof. As a mutation test, it confirms that a witness accepting any death proof is caught. `tests/test_model_check_extended.py` extends the exploration to charter rotations (adversarial signing quorums, unfrozen ex-members, forged snapshots from a Byzantine signer, a Byzantine member in every version, seals counted from any version) and to transitions spanning two constellations, each with its own mutation tests. [`formal/Sigil.tla`](../formal) is a TLA+ model of §5.1–5.2 and §3.9 over several constellations, including an all-Byzantine one controlled by the attacker, and TLC checks the theorem and both lemmas against it exhaustively on small instances (see `formal/README.md`). Its mutation tests include accepting death proofs from any constellation rather than the named sigil's home, which TLC catches as a double spend.

**Fixed gaps.** The extended model checker found two issues in v0, both now fixed and covered by `KnownGapTests` in `tests/test_model_check_extended.py` (regression tests): (1) death proofs were not bound to the target sigil's home, so a seal from an attacker-run constellation could release a sealed transition and allow a double spend; §3.9 now requires the evidence to come from the home. (2) ADOPT could make a re-used honest key sign two tids for the same `(constellation, sigil, gen)`, a valid §3.8 equivocation proof against an honest witness; ADOPT now honours the key's own earlier votes (§5.4). The explorer treats an honest key's equivocation as a violation. The TLA+ model covers the first: with death proofs restricted to the named sigil's home it finds no violation, and without that restriction it finds the double spend. It has no rotation, so it does not cover the second.

## 9. Recommended policies (non-normative)

* **Deep confirmation.** Seals remain valid after their charter retires, so retired witness keys colluding with an owner could forge a seal for a sigil really consumed elsewhere (a long-range forgery). For high-value receipts, for every consumed input `[s, g]` of every transition `tid` in the received parcel's ancestry, query STATUS(s) at the *current* charter of `s`'s home and require at least *f*+1 current members to report `gen = g` and `tid` bound. With at most *f* faulty current members, at least one honest witness then vouches for the binding, and honest witnesses inherit every real binding on rotation (§5.4), so a forgery fails. Wallets cache confirmed `(s, g, tid)` triples. The reference wallet runs it for receipts at or above a configurable `deep_threshold`.
* **Bond homes.** Home witness bonds in a constellation other than the witness's own, with unbonding longer than the witness's term plus the deep-confirmation horizon. The protocol has no witness term: the reference holder checks `unbond_time - now >= min_unbond` (default 90 days, a policy number), parses the lock strictly (exactly the shape below, at least 3 auditors and `k >= 2` by default), requires the bond's home to be a constellation it trusts and not the witness's own, and re-asks the home's witnesses (a quorum answering, at most *f* reporting a binding) that the bond is unspent (`cli bonds`; docs/design/BONDS.md §4). Operator independence of home and witness's constellation is not checkable by code: the holder supplies known shared-operator pairs.
* **Bond locks.** A bond's slashing branch MUST require, besides the equivocation proof, signatures of *k* of *n* auditors independent of the operator: `any(all(sig(op), after(T)), all(equivocation(w), multi(k, auditors)))`. A bare `equivocation(w)` branch lets the equivocator, who holds its own proof first, claim its own bond.
* **Multi-party transitions.** Each party SHOULD add a kill-switch input of its own and withhold its unlock until every other party's inputs are bound. If a counter-party stalls, the party spends its kill switch elsewhere at the generation the transition names; that seal is a death proof (§3.9) that releases its other inputs (§5.2).
* **Payment size.** Accept large payments only into homes with larger *n* and stronger bonds.
* **Deep confirmation after a succession.** A version that was succeeded (its successor carries no quorum of its members' signatures, §5.5) has retired keys whose operators may have vanished with their disks. Holders SHOULD deep-confirm, against the successor's current charter, every input in a received ancestry that a succeeded version sealed, whatever the amount. The reference wallet does so by default.
* **Committees.** A successor committee should be operated independently of the version it stands by for (other operators, hosting and jurisdictions), and be at least as available: its quorum gates every vote (§5.5 L1). Rotate a home onto a new committee while the old one is healthy; a committee that lost its quorum cannot be replaced.

## 10. Extensions under design

* **Recursive proofs:** replace dossiers with constant-size proofs of ancestry validity.
* **Checkpointed dossiers:** a dossier that stops at outputs a trusted quorum attests valid. It would bound a fresh payee's dossier, but it is a new trust assumption (a corrupt attesting quorum could mint value alone, and attesters see outputs); see docs/COMPACTION.md §5.
* **Arbiter objects:** conventions for shared state as sequentially re-created parcels.
* **Transport:** a request/response wire protocol (this draft defines messages, not transport).
