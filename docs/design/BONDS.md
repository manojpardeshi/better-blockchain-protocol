# Design: witness bonds (publication, verification, claiming)

Status: implemented (section 11 lists where the code differs from the text). Sections
1 to 10 are the original design, written against commit `0c43c44`. Companion
to [V1_SCOPE.md](../V1_SCOPE.md) and [PAID_STAMPS.md](PAID_STAMPS.md).

Goal: a holder can find a witness's bond, check that it exists, is unspent and
is collectible, and a third party can collect it from an equivocation proof,
end to end with a CLI. The design is honest about what a bond cannot do
(section 7).

## 1. What exists today (verified)

**The lock.** `locks.bond(operator_pk, unbond_time, witness_pk, auditors, k)`
builds

```
any( all( sig(operator_pk), after(unbond_time) ),
     all( equivocation(witness_pk), multi(k, auditors) ) )
```

and refuses a bond without `1 <= k <= len(auditors)` or with the operator among
the auditors. `locks.evaluate` satisfies the `equivocation` node when the unlock's
`equivocations` list holds a proof `p` with `p["a"]["witness"] == witness_pk` and
`proofs.verify_equivocation(p)` (two valid votes by one witness, equal
`witness`, `constellation`, `sigil` and `gen`, different `tid`); at most
`MAX_EQUIVOCATIONS = 64` proofs per unlock. The `multi` node counts valid unlock
signatures, each over `model.unlock_message(sigil, tid, expires)`, so every
auditor signs **one specific transition** (and therefore its outputs).
`after` is evaluated with the witness's clock when sealing; a holder
re-checking a sealed transition passes `now=None` and treats time conditions as
satisfied.

**What proves it works.** One unit test, in process:
`tests/test_security.py::SecurityTests::test_equivocation_slashes_a_bond`
(a bond at constellation X is claimed with a proof built from the byzantine
witness's two votes plus two of three auditor signatures, years before the
operator could unbond). Nothing exercises it over HTTP or from the CLI.

**What does not exist (checked by search):**

* Nothing links a bond parcel to a charter or to a witness. `charter.charter_body`
  has `name, version, witnesses, prev` and optional `successor` and `checkpoint`
  (`charter.py`, `charter.rs::Charter::from_body`); there is no bond field, and
  no document, endpoint or file lists bonds. The only link is the witness key
  inside the lock itself.
* No code builds a claim. The test above hand-assembles the unlock.
* No production path creates equivocation proofs: `gossip.equivocations_in` is
  called only from tests; `Wallet` never calls it; `cli.py` has no gossip
  command (`gossip_round` appears only in tests). `Wallet.receive`, `_status`
  and `request_seal` see votes but discard them; `SealFailed` carries votes and
  honest witnesses' conflict votes, which are **not** a proof against the
  equivocating witness (they are the honest witness's votes).
* `GossipStore` is in memory in both daemons (WIRE.md "Gossip": "not
  persisted"); a restarted witness forgets every proof it was given.
* `TrustPolicy.convict` exists and is persisted in `state.json` (`convicted`),
  but only tests feed it.
* `Wallet.watch` verifies a parcel's history and tracks it; it does **not**
  check that the parcel is unspent.
* `docs/ECONOMICS.md` already says: "The repository currently has no
  automatic exposure meter or charter field publishing bonds."
* SPEC §9 recommends, non-normatively, bond homes in another constellation and
  the auditor-signed lock; `docs/WIRE.md` notes that fork signatures do not
  unlock an `equivocation(witness)` bond (two charters are not a §3.8 equivocation).

**Two properties that shape the design**

1. *Any holder of a witness key can mint a valid proof.* `verify_equivocation`
   does not check that the votes' `constellation` and `version` name a real
   charter containing the witness, or that the sigil exists. The witness's
   operator can sign two votes for an invented `(constellation, sigil, gen)`.
   That is why the lock needs auditors, and why auditors must check the proof
   against real charters (section 5).
2. *A corrupt quorum of the bond's own home can unbond early.* Time locks are
   enforced by the sealing witnesses; a quorum that is Byzantine can seal the
   operator's unbond before `after(T)`, and holders treat sealed transitions'
   time conditions as satisfied. Hence the bond must live elsewhere
   (section 2).

## 2. Design overview

| Piece | Choice |
|---|---|
| Bond parcel | One bond per witness key: `locks.bond(op, T, w, auditors, k)`. Sharing one bond between several witnesses is not possible (the lock names one `witness`). |
| Home of the bond | A constellation **different from** the one the witness serves, with **no operator in common** with it. Recommended in SPEC §9; made a verification rule here (section 4). |
| Unbonding | Only by the operator after `T`. A rollover is one transition that spends the old bond into a new one at or after `T`. |
| Publication | A signed **side document** (the bond manifest) served at `GET /v0/bonds` by the witness, **not** a charter field (section 3). |
| Verification | `sigil/bonds.py`: parse the lock strictly, verify history, check unspent by STATUS quorum, check the home and the unbond horizon (section 4). |
| Claim | `cli claim-bond`, an auditor service (`sigil/auditor.py`) and `Wallet` proof collection (section 5). |
| Exposure | A local estimator and wallet caps; **not** network enforcement (section 6). |

Why a different home, in one sentence: the thing a bond is for is a corrupt
quorum of the witness's constellation, and that same quorum could block the
claim by refusing to seal it, seal a competing spend of the bond (a
double-spend of the bond itself), or seal an early unbond.

Why unbonding is a timelock and not a withdrawal request: there is no party to
approve a request, and a holder must be able to look at a bond and know until
when it backs the witness. `T` is that date.

Policy for `T` (proposal, not protocol): `T - now >= min_unbond` where
`min_unbond` = the longest period for which a holder will keep relying on seals
of this witness without re-confirming (deep confirmation horizon) plus the time
to detect and gossip equivocation. Proposed default **90 days**, and the witness
should not leave its constellation before `T` of its bond has passed. The
protocol has no "witness term" (SPEC §9 speaks of it without defining one); this
is a policy value.

## 3. Publication: signed side document, not a charter field

### 3.1 Options

* **A. A `bonds` field in the charter body.** Rejected.
  * Changes the bytes that are hashed into `charter_hash` and, for a genesis
    charter, `constellation_id` (`charter.charter_hash`, `constellation_id`
    hash the canonical body). Existing constellations are unaffected only if the
    field is optional and absent, but any constellation that wants bonds gets a
    new id (genesis) or needs a rotation signed by a quorum (later versions)
    **just to change a bond**.
  * Bonds change on a different clock than membership: top-ups, rollovers at
    `T`, replacements after a claim. Forcing a rotation for each one is
    disproportionate, and a stale charter entry would say a bond exists after
    it was spent.
  * Parsers: Python `verify_chain` and `charter_body` and Rust
    `Charter::from_body` ignore unknown body keys, so an old verifier would
    silently ignore the field, but golden vectors (`rust/sigil-witness/tests/vectors.json`,
    generated by `gen_vectors.py`) and `MAX_CHARTER_BYTES = 64 KiB` (128 members
    with a parcel reference each is a few tens of KiB) would have to be re-derived
    and re-checked, for a field that no safety rule consumes.
* **B. A signed side document: chosen.**
  * No change to any charter id, charter hash, golden vector or on-disk format.
  * It can be updated at any time, and carries a sequence number.
  * Nothing safety-critical depends on it: a holder re-derives every fact from
    the bond parcel itself (its lock names the witness; its history proves it
    exists; STATUS proves it is unspent). The manifest is **discovery**, so
    a wrong or missing manifest costs convenience, never safety.

### 3.2 Format

Served as the whole reply body of `GET /v0/bonds` (envelope `{"ok": doc}`; `ok`
is `null` when the witness publishes none):

```json
{
  "manifest": {
    "witness": "<witness pk>",
    "constellation": "<cid the witness serves>",
    "seq": 7,
    "issued": 1780000000,
    "bonds": [
      {"home": "<cid of the bond's home>", "ref": {"tx": "<tid>", "i": 0},
       "asset": "<asset id>", "amount": 50000, "unbond_time": 1795000000}
    ]
  },
  "sig": "<Ed25519 by the witness key over domain 'bonds' of manifest>",
  "dossier": {"transitions": {}, "seals": {}, "charters": {}}
}
```

* `sig` is `KeyPair.sign("bonds", manifest)`; verified with `crypto.verify`.
  It proves the witness's own key stands behind the listing (so a third party
  cannot list junk under its name); it does not prove the bond is good.
* `asset`, `amount` and `unbond_time` are hints. Verification uses the parcel.
* `dossier` carries the history of every listed `ref` (as in a payment file:
  `Dossier.ancestry`). Max document size 4 MiB; larger documents are refused by
  clients (V1_SCOPE 5.1 limits apply to the dossier inside).
* `seq` rises with every edit; a client keeps the highest `seq` it has seen per
  witness, and refuses to go back (it may remember it in `state.json`).
* Operators write the file with `witnessd bonds-sign --key KEY --constellation
  CID --bond REF --dossier FILE --out bonds.json` and start the daemon with
  `--bonds FILE`; the daemon **re-reads the file on each request** (size-capped),
  so updating a bond needs no restart. The witness does not parse or trust it.

Served by both daemons. Rust: a `GET /v0/bonds` route in `server.rs` that reads
the file and returns it inside `{"ok": ...}`; `main.rs` flag `--bonds FILE`.
Rate limiting: like other GETs.

## 4. Verifying a bond

`sigil/bonds.py` (new):

```python
parse_bond_lock(lock) -> dict | None
    # exact shape of locks.bond; returns {"operator","unbond_time","witness","auditors","k"} or None

verify_manifest(doc, witness_pk, registry) -> dict   # signature, seq, constellation, entries well formed

verify_bond(wallet, entry, dossier, *, witness_pk, serving_cid, now, min_unbond,
            min_auditors=3, min_k=2, deep=True) -> BondReport
```

`BondReport` fields: `ok: bool`, `reasons: list[str]`, `amount`, `asset`,
`home`, `unbond_time`, `auditors`, `k`, `unspent: True|False|None` (`None` =
could not be confirmed), `value: int` (0 unless `ok`).

`verify_bond` performs, in this order, and fails closed (reason recorded, value
0):

1. `Verifier.verify_parcel(dossier, ref)` under the wallet's policy: valid
   history from genesis, seals by quorums of **trusted** constellations. The
   bond's home must be in the holder's `TrustPolicy.trusted` (otherwise
   `bond home not trusted`).
2. `parse_bond_lock(parcel["lock"])` is not `None`, and its `witness` equals
   `witness_pk`. Any other lock (including a bare `equivocation`, or a lock
   with extra branches that could let the operator spend earlier) is rejected.
3. `operator not in auditors`, `len(auditors) >= min_auditors`, `k >= min_k`
   (proposal: 3 and 2, so no single auditor can slash and one outage does not
   stop a claim), auditors distinct.
4. **Home independence.** `parcel["home"] != serving_cid`. Operator independence
   of the two constellations cannot be checked by code; the report carries
   `independent: None` and the holder's policy file may list constellation
   pairs known to share operators (`--shared-operators FILE`), which fail.
5. **Unbond horizon.** `unbond_time - now >= min_unbond`.
6. **Unspent.** `Wallet.confirm_unspent(parcel)` (new; the check that
   `Wallet.receive` performs inline, extracted): ask every distinct member key of
   the home's current charter for STATUS of the sigil; require that at least
   `quorum(n)` answered and that at most `faults(n)` report it bound. Else
   `unspent=False` (more than f bound) or `None` (too few answered).
7. **Deep confirmation** (default on): `Wallet.deep_confirm(dossier, [tid])`
   for the bond's ancestry, because a bond is exactly the kind of value that
   a retired-key forgery targets and the reference wallet otherwise only
   deep-confirms above `deep_threshold` or after a succession.
8. `value = amount` only if every check passed.

`cli bonds CID [--directory ...] [--min-unbond-days 90]` fetches
`GET /v0/bonds` from every witness of `CID`, runs `verify_manifest` and
`verify_bond` for each, and prints, per witness: `{witness, bond: report}` and
for the constellation: `n`, `f`, `q`, `needed = 2q - n`, `B(C)` (sum of the
`needed` smallest `value`s, per asset; assets are not converted), and the list
of witnesses with no verified bond.

"Is it still unspent?" is always a live STATUS quorum answer, never something
the manifest says. A holder re-runs `bonds` before accepting value and
periodically afterwards (bond statuses can change; a claim or unbond spends it).

## 5. Claiming a bond

### 5.1 Where proofs come from

An equivocation proof is two valid votes by one witness for different
transitions at the same `(constellation, sigil, gen)`. Someone has to hold both.
The equivocator will not hand them out. They meet only when two parties
compare: for example a payee holds a dossier whose seal contains the vote for
`tid1`, and the victim of the double spend holds a seal or vote for `tid2`.

Changes:

* **Wallet vote index.** `Wallet.note_votes(votes)` keeps a bounded
  index (`witness, constellation, sigil, gen -> vote`, at most 100,000 entries,
  oldest dropped first) and calls `gossip.equivocations_in`. It is called from:
  `request_seal` (votes of every reply and `Conflict.vote`s), `Wallet._status`
  (the `votes` list of each STATUS), `Wallet.receive` and `Verifier` entry points
  that read seals (`model.votes_of_seal` of every seal in a received dossier),
  and `deep_confirm`.
* **Found proofs** go to `Wallet.proofs: dict[witness_pk, proof]` (first proof per
  witness), are fed to `policy.convict` (the existing path; this immediately
  stops counting that witness's votes), and are saved in `state.json` under
  `"proofs"` (default `{}` for older wallets).
* **`cli gossip [--out proofs.json]`**: runs `gossip.gossip_round(network, store)`
  with `GossipStore(network.registry)`, applies `store.apply(wallet.policy)`,
  merges `store.proofs` into `Wallet.proofs`, saves, and prints the counts and
  the accused witnesses. This makes the existing gossip code reachable from the
  command line, which it is not today.
* Witnesses do **not** persist proofs in v1 (rejected: a `proof` store kind;
  the Rust store refuses unknown kinds, so it needs a format bump and both
  implementations, for state that can be relearned from wallets).

**Honest limitation:** detection needs someone to see both votes. An
equivocator that serves different victims who never compare notes is not
caught. The reference wallet makes comparison happen only through gossip and the
dossiers it receives. A third-party **watcher** (a wallet running `gossip` and
`receive`-ing dossiers it is given, or an auditor that ingests dossiers) widens
the net; there is no protocol guarantee of detection.

### 5.2 The auditor service

Because a valid proof can be self-made by the witness's operator
(section 1, property 1) and an unlock signature binds one exact transition, the
`k` auditors do the judging. `sigil/auditor.py` (new) is a small HTTP daemon
(`python -m sigil.auditor run --key FILE --directory FILE --policy FILE ...`),
same envelope and rate limiter as the witness server.

`GET /v0/audit/info` -> `{"pk": ..., "payout": {"beneficiary": <address>,
"claimer_bps": 1000}}`.

`POST /v0/audit/sign` with
`{"bond": {"ref": {...}, "dossier": {...}}, "proof": {a, b}, "header": {...}, "body": {...}, "expires": T}`
-> `{"ok": {"sig": "<hex>"}}`, where `sig = KeyPair.sign("unlock",
model.unlock_message(sigil, tid, expires))`.

The auditor signs only if all hold:

1. `verify_equivocation(proof)`; `proof["a"]["witness"]` equals the witness named by
   the bond's lock (`parse_bond_lock`); this auditor's key is in the lock's
   `auditors`.
2. **The proof is about a real constellation.** The auditor's registry knows a
   charter `(a.constellation, a.version)` that lists the witness. (Defeats
   operator-made proofs on invented constellations.) Optionally, if
   `policy.require_real_conflict`, it checks at least `f+1` current members of
   that constellation report a binding for `a.sigil` at `a.gen` to one of the
   two tids (an independent witness of the same sigil), to catch
   self-signed votes over a sigil nobody used.
3. The bond verifies as in section 4 and is **unspent now**.
4. `body` has exactly one input (the bond ref), `header` commits to it
   (`model.header`, `model.transition_id`), and the outputs are exactly the
   policy's payout: `[claimer parcel of amount - floor(amount*claimer_bps/10000), beneficiary parcel of the rest]`
   in the bond's asset (the claimer's own address comes from `body`; the
   auditor checks the beneficiary output and the amounts).
5. `expires` is within `[now, now + 3600]`.
6. It has not signed a **different** `tid` for this bond sigil before
   (persisted in the auditor's SQLite store `auditor.db`: `bond_sigil -> tid`,
   written before the signature is returned).

Why the claimer gets only a bounty and the rest goes to a beneficiary: SPEC §9
and `locks.bond`'s docstring say the lock cannot say where outputs go; the
auditors decide whether a claim pays a bounty, the victims or a burn. In v1
the **default** beneficiary is the auditors' compensation pool (a published
address). Victims are not identified on-protocol (a proof names a sigil and two
tids, not the payer's victims), so automatic compensation is out of scope.

### 5.3 `claim-bond`

```
claim-bond --bond FILE [--proof FILE | --gossip] --auditor URL [--auditor URL ...]
           [--payout ADDRESS_FILE] --out RECEIPT
```

`--bond FILE` is one entry of a bonds document (`{"ref", "dossier"}`, as served
by `GET /v0/bonds` or produced by `cli bonds --export-dir DIR`).

1. `Wallet.watch(dossier, ref)`; `bonds.parse_bond_lock` must match and its
   `witness` must equal the accused witness.
2. Proof: from `--proof FILE`, else from `Wallet.proofs` after a gossip round
   (`--gossip` runs `cli gossip` first). Must verify (`verify_equivocation`).
3. `Wallet.confirm_unspent(bond parcel)` must say unspent; else abort with
   `bond already spent` (it may have been claimed, or unbonded after `T`).
4. Ask `GET /v0/audit/info` of each auditor URL; they must agree on
   `payout`. Build the outputs per that payout: claimer output to `--payout`
   or a fresh `Wallet.address()`, beneficiary output as published.
5. `Wallet.prepare([ref], outputs)` -> `header, body, tid`. Choose
   `expires = clock + pledge_ttl` once and **pass it to authorise** (change:
   `Wallet.authorise(..., expires=None)`; today `authorise` computes its own
   `expires`, and a claim's auditor signatures are valid only for exactly the
   `expires` they signed, so a one-second drift would invalidate them).
6. `POST /v0/audit/sign` to each auditor until `k` signatures are collected.
7. `claim = {"equivocations": [proof], "expires": expires, "sigs": {auditor: sig}}`;
   `Wallet.authorise(header, body, {sigil: claim}, expires=expires)`
   (the wallet saves its pledge before any witness sees it, via `on_pledge`),
   `Wallet.seal`, `Wallet.finalise`. The bond's home witnesses re-evaluate the
   lock (`Witness.spend` -> `locks.evaluate`). The witnesses check only
   `verify_equivocation` on the proof, which is why the auditors' checks 1-2
   matter.
8. Write the receipt: `tid`, refs of the two outputs, and a payment file for
   the beneficiary output (the CLI cannot deliver it).

**Race with unbonding.** If the claim is sealed before the operator's unbond
spend, the claim wins; after `T` the operator may unbond first. Hence the
holder rule `T - now >= min_unbond` (section 4) and the auditor's
`unspent now` check.

## 6. The exposure monitor and its limitation

**Limitation, stated first.** A witness sees `{sigil, header, home, lock, salt,
unlock}`; the body (outputs, assets, amounts) is hidden behind the header's
hash (`model.header`). A witness therefore cannot count value, and nothing in the
protocol can enforce "at most X of value at constellation C". Value at a home
is known only to parties who hold the parcels' histories: holders, and
issuers for their own assets. So:

* **Enforceable:** (a) a wallet refuses to receive or hold more than its own cap
  at a home; (b) an issuer chooses homes at issue and mint and publishes its
  cap; (c) a payee refuses a home without enough verified bonds.
* **Estimable, not enforceable:** total value at a home across all holders.
  An issuer knows total supply per asset (the genesis `supply` plus mints, a
  hard upper bound for that asset anywhere), and the homes it chose; it does
  not know where holders later re-homed value. Holders know only what they hold.
* **Not knowable by anyone:** the sum over all assets and all holders at C.
  The `max_concurrent_loss` figure that `research/economics.py` asks for is
  therefore an **assumption** supplied by an operator or holder, not a
  measurement.

Components (all local, no network enforcement):

* `sigil/exposure.py`: `exposure_report(wallet, bond_reports, values, caps)`
  returns per home: `held` (sum of this wallet's parcels' amounts there, per
  asset), `value` (converted with the holder-supplied `values.json` price per
  asset, stress valuation), `bond_cover` (`B(C)` from section 4, in the same unit),
  `cap` (`0.5 * bond_cover` by default, or an explicit `--max-home-exposure`),
  and status `ok | over | unbacked` (`unbacked` when no verified bond: cap 0).
  `exposure_report` can emit a `research/economics.py` scenario JSON
  (`--emit-scenario`) with `bond_id` = the bond's parcel id and
  `assumed_collectible_bond` = verified `value`, so the worksheet's check
  uses the verified figures; `max_concurrent_loss` stays an operator input.
* `cli exposure [--values FILE] [--max-home-exposure CID=AMOUNT]...`.
* **Wallet cap.** `Wallet.max_exposure: dict[cid, dict[asset, int]]`
  (persisted); `Wallet.receive` raises
  `InvalidDossier("would exceed the exposure cap at <cid>")` before taking
  custody when `held + amount` would exceed it. Issuer tooling (`cli issue`,
  `mint`) refuses a home whose cap would be exceeded by the asset's supply.

Honest consequence for the release gate B2 ("enforceable exposure", RELEASE_GATES):
the repository can supply the wallet-side and issuer-side enforcement and the
estimator; whether a deployment's *total* exposure is bounded depends on its
holders and issuers running the policy. It is not a network guarantee.

## 7. What a bond does not give

* **Equivocation only.** The lock releases on `verify_equivocation`: two signed
  votes for different transitions at one `(constellation, sigil, gen)`.
* **Not liveness.** A witness (or a quorum) that stops voting, answers slowly or
  refuses to join seals produces no proof. Bonds do not deter or compensate
  halts, partitions, or a lost store.
* **Not censorship.** Refusing to vote for particular users is abstention, which
  the protocol treats as safe and which leaves no evidence.
* **Not charter forks.** Signing two successor charters is not a §3.8 vote
  equivocation and does not unlock the bond (WIRE.md "Forks"). A forked
  constellation is a policy decision for holders (distrust it).
* **Not key compromise by itself.** A thief of a witness key who signs two
  conflicting votes does produce a proof, but the thief gets paid nothing: the
  bond goes through auditors; the operator loses the bond.
* **Not victim compensation.** Proofs do not identify victims; v1 pays a
  bounty to the claimer and the rest to a beneficiary chosen by the auditors.
* **Not a guarantee of independence.** `k` colluding auditors, or auditors
  controlled by the operator, can claim the bond early or refuse to sign;
  `parse_bond_lock` cannot see who controls a key. Independence is a fact about
  the world that holders must judge.
* **Not enough alone.** Slashing makes cheating costly only if the bond exceeds
  the profit from a double-spend at that moment (ECONOMICS.md "Limits"), and
  only for exposure that the cheapest `2q - n` bonds cover. A double-spend by
  fewer than `2q - n` witnesses is impossible; by more, the bonds of the
  colluding set are what is at stake.
* **Not retroactive.** A bond posted after an incident covers nothing earlier;
  a bond whose `T` has passed covers nothing later.
* **Per key.** A rotated-in witness key needs its own bond.

## 8. Implementation tasks

"T" lists the tests of section 9.

* **B1. `sigil/bonds.py`**: `parse_bond_lock`, `verify_manifest`, `verify_bond`,
  `BondReport`, `bond_cover(reports, n)` (the sum of the `2q - n` smallest
  verified values per asset). T: BA1-BA9.
* **B2. `Wallet.confirm_unspent(parcel)`**: extract the STATUS-quorum block of
  `Wallet.receive` (`sigil/wallet.py`, from `keys, members = self._members(...)`
  to the `bound > faults` check) into a method returning
  `(answered, bound, keys)`; `receive` calls it. No behaviour change. T: existing
  `tests/test_payments.py`, `tests/test_deep_confirmation.py` stay green; new
  BA6, BA7.
* **B3. `Wallet.authorise(..., expires=None)`** (`sigil/wallet.py`): use the
  given expiry instead of `clock + pledge_ttl`; re-authorising keeps the
  rule "never shortens a pledge". T: BC4.
* **B4. Proof collection**: `Wallet.note_votes`, `Wallet.proofs`, calls from
  `request_seal`, `_status`, `receive` (seals), `deep_confirm`; persist
  `proofs` in `sigil/wallet_store.py`; convict via `policy.convict`.
  T: BP1-BP5.
* **B5. `cli gossip`** and `cli bonds`, `cli claim-bond`, `cli exposure`
  (`sigil/cli.py`); `--directory` required as for other network commands.
  T: BC1-BC6, BE1-BE3.
* **B6. `sigil/auditor.py`** (+ `__main__` runner): info and sign endpoints,
  `auditor.db`, policy file. T: BU1-BU9.
* **B7. Publication**: `GET /v0/bonds` and `--bonds FILE` in
  `sigil/server.py` + `sigil/witnessd.py` and in Rust `src/server.rs` +
  `src/main.rs`; `witnessd bonds-sign` helper; `RemoteWitness.bonds()`. The
  Rust daemon returns the same bytes for the same file. T: BW1-BW4.
* **B8. `sigil/exposure.py`** and the wallet cap (`Wallet.max_exposure`,
  `Wallet.receive` check, persisted in `wallet_store`), issuer-side check in
  `cmd_issue`/`cmd_mint`. T: BE1-BE5.
* **B9. Docs**: WIRE.md (`/v0/bonds`, auditor endpoints, wallet gossip),
  SPEC §9 (verification rule for bond homes), ECONOMICS.md (bond sizing uses
  `cli bonds` output), OPERATOR_TESTNET.md (bond runbook: post bond, publish,
  rollover, claim drill), README CLI list. V1_SCOPE.md is already consistent.
* **B10. End-to-end test** (below, BE-E2E) and the operator **claim drill** in
  OPERATOR_TESTNET.md for gate B2 ("claim rehearsal").
* **B11. Test support**: the daemons are honest, so the end-to-end test uses the
  in-process `Network` with `tests/adversary.Equivocator` as the equivocating
  witness of X, and real HTTP daemons for the bond home Y and the auditors.

## 9. Acceptance tests

Files: `tests/test_bonds.py` (BA, BP, BU, BE), `tests/test_bonds_cli.py` (BC),
`tests/test_bonds_wire.py` (BW), `tests/integration/test_bond_claim.py` (E2E).

**Verification (BA)**
* BA1 `test_parse_bond_lock_accepts_only_the_exact_shape`: the output of
  `locks.bond` parses; a bare `equivocation`, an extra `any` branch, `k=0`, an
  operator among auditors, reordered branches all return `None`.
* BA2 `test_verify_bond_ok`: a funded bond at a different home reports `ok`,
  `value == amount`, `unspent is True`.
* BA3 `test_bond_at_the_witnesss_own_constellation_is_rejected`.
* BA4 `test_untrusted_bond_home_is_rejected`.
* BA5 `test_short_unbond_horizon_is_rejected`: `T - now < min_unbond`.
* BA6 `test_spent_bond_is_not_counted`: after a claim or an operator unbond the
  report is `unspent False`, `value 0`.
* BA7 `test_unreachable_home_fails_closed`: fewer than `quorum` STATUS answers
  -> `unspent None`, `value 0`.
* BA8 `test_forged_history_is_rejected`: a bond dossier with an invalid seal.
* BA9 `test_bond_cover_uses_the_cheapest_2q_minus_n`: n=4 with bonds
  50, 40, 30, 0 -> cover 30 (the two smallest are 0 and 30; the unbonded one
  counts as 0); n=7 uses three.

**Proof collection (BP)**
* BP1 `test_equivocation_by_two_clients_is_detected`: two wallets get conflicting
  votes from one byzantine witness; after `cli gossip`, both have the proof.
* BP2 `test_conflict_votes_of_honest_witnesses_are_not_a_proof`.
* BP3 `test_proof_is_persisted_and_convicts`: reload the wallet; the proof is
  there; the witness's votes no longer count (`verify_seal` with `convicted`).
* BP4 `test_vote_index_is_bounded`.
* BP5 `test_cli_gossip_pulls_and_pushes`: proofs reach a witness that lacked them
  (`/v0/proofs` of a daemon) and a restart forgets them (documents the
  non-persistence).

**Auditor (BU)**
* BU1 `test_signs_a_valid_claim_with_policy_outputs`.
* BU2 `test_refuses_a_proof_on_an_invented_constellation`: the operator signs two
  votes for a fake sigil in a fake constellation.
* BU3 `test_refuses_a_proof_against_another_witness`.
* BU4 `test_refuses_wrong_outputs` (claimer takes everything).
* BU5 `test_refuses_a_spent_bond`.
* BU6 `test_refuses_a_second_transition_for_the_same_bond`, including after
  restart (persisted).
* BU7 `test_expiry_window`.
* BU8 `test_refuses_when_its_key_is_not_an_auditor_of_the_bond`.
* BU9 `test_real_conflict_check` (with `require_real_conflict`).

**Wire and publication (BW)**
* BW1 `test_bonds_endpoint_serves_the_file_and_rereads_it`: edit the file, the
  next GET differs; no restart.
* BW2 `test_manifest_signature_and_seq_rollback`: bad signature or a lower `seq`
  rejected by `verify_manifest`.
* BW3 `test_python_and_rust_serve_identical_bytes` (opt-in, Rust).
* BW4 `test_missing_file_serves_null`.

**CLI (BC, BE)**
* BC1 `test_cli_bonds_reports_per_witness_and_cover`.
* BC2 `test_cli_claim_bond_happy_path` (in-process daemons).
* BC3 `test_cli_claim_bond_without_k_auditors_fails_cleanly`.
* BC4 `test_claim_expiry_matches_auditor_signatures_across_a_clock_tick`:
  the clock advances one second between preparing and authorising; the claim
  still verifies (guards B3).
* BC5 `test_cli_claim_bond_refuses_a_proof_for_another_witness`.
* BC6 `test_claim_pledge_is_saved_before_sealing_and_recoverable`
  (kill between authorise and seal; `recover-payment`-style retry).
* BE1 `test_exposure_report_unbacked_without_bonds`.
* BE2 `test_exposure_report_cap_is_half_the_cover`.
* BE3 `test_exposure_emits_a_scenario_that_economics_py_accepts`.
* BE4 `test_wallet_refuses_receive_over_cap_and_takes_nothing`.
* BE5 `test_issue_refuses_home_over_cap`.

**End to end (BE-E2E, `tests/integration/test_bond_claim.py`)**
`test_equivocating_witness_bond_is_collected_by_a_third_party`:
1. Constellation X has n = 4 with one `Equivocator`; constellation Y is the
   bond home (HTTP witnesses). An operator issues the bond asset at Y and spends
   it into `locks.bond(op, T, byz.pk, [a1, a2, a3], 2)`; it signs a manifest and
   serves it at `/v0/bonds`.
2. A holder's `cli bonds X` verifies the bond (`ok`, `value = amount`).
3. Alice double-spends one coin at X (to Bob and to Carol); the byzantine witness
   votes both. Bob and Carol are separate wallets; after `cli gossip` the proof
   is known to a watcher wallet "Dave" (a third party with no stake).
4. Two of three auditor daemons (HTTP) run with policy `claimer_bps = 1000`.
   Dave runs `claim-bond --gossip --auditor ... --auditor ...`.
5. Assert: the claim transition is sealed at Y; Dave holds 10% and the
   beneficiary output holds 90% of the bond; `cli bonds X` now reports the bond
   as spent with `value 0`; a second `claim-bond` fails with `bond already spent`;
   the operator's unbond path (`sig(op)` after `T`) fails because the sigil is
   consumed; the byzantine witness appears in every participant's
   `policy.convicted`.
6. Negative variants in the same file: (a) a proof made by the operator on an
   invented constellation is refused by every auditor; (b) only one auditor
   online -> `claim-bond` fails with fewer than `k` signatures and spends
   nothing; (c) the operator unbonds after `T` before any claim -> a later claim
   fails (`bond already spent`).

## 10. Open questions

1. **(Charter vs side document.)** Recommendation is the side document
   (section 3). It means a bond is discoverable but not authenticated by the
   constellation itself; a hostile witness could simply publish no manifest.
   Holders therefore require bonds (policy), not just accept them when found.
2. **(Auditors.)** Who the auditors are, how they are chosen and paid, and how
   their independence is judged is not a code question. The design provides the
   service and the checks; RELEASE_GATES B2 asks for evidence of independent
   auditors who will sign a rehearsed claim.
3. **(Multi-witness bonds.)** `locks.bond` names one witness. A pooled bond
   would need a different lock (an `any` over several `equivocation` branches)
   and a rule for how the pool is counted in `B(C)`; not in v1.
4. **(Term definition.)** `min_unbond` is a policy number (90 days proposed) in
   place of SPEC §9's undefined "witness term plus the deep-confirmation
   horizon". The SPEC text should be updated to say so (task B9).
5. **(Clock at the bond home.)** A claim and an unbond are ordered by the bond
   home's quorum alone; `after(T)` rests on its witnesses' clocks. A holder's
   `min_unbond` margin is the only protection against clock skew there.

## 11. Implementation notes (where the code differs from the text above)

Implemented as `sigil/bonds.py` (B1), `Wallet.confirm_unspent` / `Wallet.authorise(expires=)` /
`Wallet.note_votes` (B2-B4), `sigil/cli.py` `gossip`, `bonds`, `claim-bond`, `exposure` (B5, B8),
`sigil/auditor.py` (B6), `GET /v0/bonds` in both daemons and `witnessd bonds-sign` (B7),
`sigil/exposure.py` (B8), the docs (B9), `tests/integration/test_bond_claim.py` (B10) and
`tests/bond_world.py` (B11). Differences, each deliberate:

* **Charter-checked proofs.** `proofs.verify_equivocation(proof, registry=None)`: with a registry
  both votes must name charters that list the witness. `TrustPolicy.convict` and
  `GossipStore.add_proof` use it; a lock still checks only the signatures (it cannot know a
  charter, and the Rust witness must agree). The wallet keeps a proof only for a constellation
  it *trusts* (a dossier can teach a registry any genesis chain).
* **Beneficiary.** The auditors publish `{home, lock}` and the claimer picks a fresh salt per
  claim (a fixed salt would give every claim the same sigil). The claimer share is
  `floor(amount * claimer_bps / 10000)`; the beneficiary gets the rest.
* **Auditor bond checks** run `verify_bond` with the same secure defaults as a holder: a 90 day
  minimum unbond horizon (`--min-unbond-days`, `Auditor(min_unbond=)`), `min_auditors = 3`,
  `min_k = 2` and deep confirmation of the bond's ancestry. An `Auditor` or `python -m sigil.auditor run`
  configured weaker is refused at start unless the explicit opt-out is given: `--allow-short-horizon`
  (`allow_short_horizon=True`; without `--min-unbond-days` it means no horizon at all, so a late claim
  is still a claim), `--allow-few-auditors` and `--no-deep-confirm` (`allow_shallow=True`), each meant
  for tests and local testnets and each logged as a warning. **Consequence of the default horizon, resolved
  below ("A claim inside the last 90 days"):** an auditor that judged the horizon only at claim time refused a
  claim against a bond within 90 days of its unbond time although the equivocation may have happened while
  the bond still backed the witness; it now judges the horizon at the time `f + 1` other members attest, so
  `--allow-short-horizon` is not the answer to a late claim.
  The auditor's trusted set is its configured directory unless the policy file lists others.
* **`claim-bond` does not refuse a proof about an unknown constellation itself**; the auditors
  judge (so an operator-made proof fails with the auditors' reasons). It does refuse a proof that
  accuses another witness than the bond's, a spent bond and fewer than `k` signatures, all before
  anything is signed or spent.
* **`gossip --scan N`** (not in the text above): the wallet asks the witnesses for STATUS of the
  input sigils of the last `N` transitions it holds. Without it nothing in a single CLI command
  would show a wallet the second vote.
* **`seq` memory** is `bond_seqs` in `state.json`, so `cli bonds` takes the wallet lock and needs
  the passphrase like any state-changing command. The vote index itself is not persisted
  (only proofs); a CLI process sees the votes of its own command.
* **Exposure.** `exposure --wallet-cap CID:ASSET=AMOUNT` (ASSET may be `*`) sets the wallet cap;
  `--max-home-exposure CID=AMOUNT` is an explicit cap in the report's unit. A home whose cover is
  0 and that has no explicit cap is `unbacked`; an asset without a price makes the status
  `unpriced` rather than `ok`. The converted cover takes the cheapest `2q - n` *witnesses* after
  conversion, not per asset.
* **Rust.** The Rust daemon implements `GET /v0/bonds` and `--bonds` only (it does not parse the
  document); `tests/test_bonds_wire.py::RustBondsTests` checks the bytes against the Python daemon.
* **End to end, in process (B10 and B11 as first written).** `tests/integration/test_bond_claim.py` runs the
  witnesses of X and Y as in-process witnesses behind the Python `WitnessServer` on loopback (X's equivocator a
  test double). It stays as the fast regression; it is not the drill.
* **End to end, real processes (B10 done).** `tests/integration/test_bond_claim_daemons.py` runs the whole path
  with nothing in process but the double spender: constellation S (n = 4: three honest `sigil-witness` /
  `witnessd` daemons, `init-store` then `run --bonds`, and one equivocating witness process, the chaos
  suite's `byzantine.py`, which holds a real member key and now serves `--bonds`), a different constellation Y
  that homes the four bonds (Rust and Python daemons), three `python -m sigil.auditor run` processes with
  the secure defaults (no opt-out flag appears in the test), and CLI wallets with encrypted keys. The
  operator posts with `bond-address`, `pay` and `witnessd bonds-sign`; a holder runs `bonds` (cover 2000 of
  four 1000 bonds; `needed = 2q - n = 2`); the operator's `unbond` before `T` is refused by Y's witnesses;
  a payer's `gossip --scan` forms the proof from the votes the equivocator and its honest peers hold, `gossip`
  spreads it through the Rust and Python daemons' proof stores, and a bystander's `claim-bond` collects the bond
  (10 % to the claimer, 90 % to the beneficiary, signatures of two of the three auditors). Afterwards
  `bonds` reports the bond spent with value 0 for every holder (cover falls to 1000), a second claim is
  refused (`bond already spent`) by `claim-bond` and by every auditor, and the operator's `unbond` fails. Refused,
  with the same processes: proofs signed by a key that is not in the charter, by another key under the bond's
  witness, over different sigils or generations or an invented constellation (by `claim-bond` and every
  auditor); claims paying the claimer everything, a 50/50 split or the claimer as beneficiary (every auditor);
  and a different claim of a bond while the first claim two auditors signed and nobody submitted is still
  inside its expiry plus the 120 s margin (BOND-4). The test moves every process's clock with the chaos
  harness's `skewclock` shim: no sleeping, and no `--allow-short-horizon`. It runs three times, with the
  equivocator's honest peers Rust and Python, all Rust (home all Python) and all Python (home all Rust).
  `testnet.drills` has the same flow as drill `bond` (gate B2) and OPERATOR_TESTNET.md lists its commands.
* **Operator commands added by the real-process run.** The first real-process attempt could not express two
  steps: there was no way to make an address locked as a bond (`Wallet.address(lock=)` existed, the CLI had
  no door to it) and no way for the operator to spend a bond it holds (`Wallet.select` only picks `sig`
  locks, and `pay` never will). `cli bond-address --witness PK --auditor PK ... -k K --unbond-days D` and
  `cli unbond --bond TID:I` are the two doors. A refused `unbond` leaves its pledge standing (the wallet
  never signs two spends of a sigil) and the retry repeats the same transition rather than a new one,
  otherwise the operator is locked out of its own bond for `pledge_ttl + max_skew`.
* **A claim inside the last 90 days: decided (this was the consequence above).** The unbond horizon is a
  holder's rule for relying on a bond, and an auditor that applied it at claim time refused every honest
  claim that arrived late (the real-process test: all three auditors refused with "unbond horizon is shorter
  than the minimum", the claim a bond holder most wants honoured). Dropping the check would also let a
  witness that equivocates in the last 90 days be slashed, which is wrong in neither direction for safety,
  but the horizon then means nothing for the auditor. The rule implemented keeps it where it matters:
  `Auditor._attested_time` takes the votes that at least `f + 1` members of the constellation *other than the
  accused* hold for the conflicting sigil at that generation (their own signed votes, read from STATUS) and
  uses the earliest `time` among them. If the bond is inside the horizon *now* and that time is earlier
  than now, the horizon is judged at that time: a claim for an equivocation that happened while the bond had
  90 days or more left is signed even if it is made at 85 days. The accused's own votes are never used for
  the time (it signs both and can write any `time`; trusting it would let it dodge, by stamping its votes
  late, or help an operator-made proof); the minimum over `f + 1` reporters includes an honest one, so `f`
  Byzantine members can only make the time earlier, which helps a true claim and cannot manufacture one
  (the votes are still a real conflict the constellation's members saw, and `require_real_conflict` still
  applies). An equivocation made inside the last 90 days, a proof about a sigil nobody else saw, and a claim
  with fewer than `f + 1` attesting members are all judged at claim time and refused as before.
  `tests/test_bonds.py::AuditorDefaultsTests` and the real-process test (a late equivocation refused, an early
  one honoured, at the same bond and clock) cover it. A claim after `T` for an equivocation before it works the
  same way, while the bond is still unspent.
* **Deviations found by the real-process run and left as they are.** Detection still needs one wallet that
  sees both votes: the equivocator's own STATUS shows both, so the payer found the proof by scanning; victims
  who never compare notes find nothing (§5.1). The test's wallets spread the proof by `gossip` to the honest
  peers (Rust and Python) and a third party pulled it from them, which shows the daemons accept each other's
  proofs; a restarted daemon still forgets them (§5.1). No wire format changed.

## 12. A worked sizing scenario, from measured times (and what remains an assumption)

This section turns the placeholders of sections 6 and 7 into one worked example and says which
inputs are measured and which are not. `python3 bench/economics_report.py bench/results.json`
reproduces it; every assumption below is a flag of that script (`--bond-usd`, `--claimer-bps`,
`--payments-per-s`, `--mean-payment-usd`, `--detection-s`, `--pledge-ttl-s`), and the cover and
cap come from `sigil/exposure.py`'s own functions (`converted_cover`, `exposure_report`,
`CAP_FRACTION` 0.5), not from a re-implementation.

**Measured here, on a shared 4-vCPU sandbox** (docs/BENCHMARKS.md, top box; localhost, so a real
network adds round trips):

* **Confirmation** of one payment by the reference wallet, 4 to 31 Rust witnesses in sequence:
  21 ms, 29 ms, 83 ms and 292 ms p50 for n = 4, 7, 16, 31.
* **Claim.** An auditor signs a claim in 1.7 ms of CPU (8 STATUS calls, a 6.3 KB request), so
  the machine time of a claim is the confirmation of the payment that moves the bond (21 to 292 ms)
  plus about 2 ms per auditor and the STATUS round trips: **well under a second** on localhost.
  The auditors' STATUS calls over a WAN would add tens to hundreds of milliseconds.
* **A witness's work is independent of the size of a payment and of the history** (a 750 B
  SPEND at every depth), so a bond neither slows nor costs a witness anything per payment.

**Assumptions about the outside world** (not measured, not defaults of the protocol): the size of
each witness's bond ($25 000), the value and rate of payments ($200 mean, 20 per second, so
$4 000 a second through the home), the **detection time** (60 s from the second conflicting vote
to a holder's wallet that holds both, which needs gossip or a scan, section 5.1; **not measured**
and the largest term below), the claimer's share (`claimer_bps` 1 000, the auditors' policy
default, so r = 10%), an operator's cost of capital (10% a year), and the hardware.

### 12.1 The scenario

Every witness of an n-member constellation posts the same bond. An equivocation needs
2q - n colluding witnesses (2, 3, 6, 11 for n = 4, 7, 16, 31); the cover `B(C)` is the sum of the
cheapest 2q - n bonds, and a wallet's cap at the home is 0.5 of it.

| n | witnesses that must collude | cover `B(C)` | wallet cap (0.5 x cover) | bond lost by colluders if they claim it themselves, `(1 - r) x cover` | capital locked (n bonds) | at 10% a year |
|---:|---:|---:|---:|---:|---:|---:|
| 4 | 2 | $50 000 | $25 000 | $45 000 | $100 000 | $10 000 |
| 7 | 3 | $75 000 | $37 500 | $67 500 | $175 000 | $17 500 |
| 16 | 6 | $150 000 | $75 000 | $135 000 | $400 000 | $40 000 |
| 31 | 11 | $275 000 | $137 500 | $247 500 | $775 000 | $77 500 |

`exposure_report` marks a wallet holding exactly the cap `ok` and one unit more `over`, in all four
rows.

### 12.2 When is equivocation unprofitable?

A set of colluding witnesses gains by double-spending value `G` and loses the bonds it claims
(or that are claimed by others): at best for them, `(1 - r) x cover`, because the claimer's
10% is theirs. **Equivocation is unprofitable when `G < (1 - r) x cover`.**

The value `G` an attacker can double-spend is not known to anyone (section 6); the largest
figure that is knowable is the value that passes through the home before a conflicting pair of votes
is noticed and acted on. Take that as the worst case: `G = flow x (detection + claim)`. At
$4 000 a second and 60.02 to 60.29 s that is **about $240 000 in every row**; the claim time is
under half a second of it, so the window is the detection time, which is an assumption.

| n | `G` in the window | `(1 - r) x cover` | Unprofitable? | Highest flow it deters | Bond per witness that deters $4 000 a second |
|---:|---:|---:|---|---:|---:|
| 4 | $240 093 | $45 000 | **no** (5.3x short) | $750 a second (3.8 payments of $200) | $133 000 |
| 7 | $240 124 | $67 500 | **no** (3.6x short) | $1 125 a second (5.6) | $88 900 |
| 16 | $240 340 | $135 000 | **no** (1.8x short) | $2 250 a second (11.2) | $44 500 |
| 31 | $241 176 | $247 500 | yes, by 3% (2.6%) | $4 110 a second (20.5) | $24 400 |

Two honest readings. First, with the placeholder $25 000 bond **only the 31-member committee
deters the assumed flow**, and only just; a 4-member committee deters about a fifth of it. The
other rows need the bond in the last column (5 times larger for n = 4). Second, the answer is
dominated by two assumptions this repository cannot measure: how fast an equivocation is noticed
(60 s here; one minute more is a 100% increase in `G`) and what flow the home carries. A home that
carries $4 000 a second needs bonds of an order of $100 000 each or a bigger committee; a home that
carries $100 a second is deterred at every size in the table.

### 12.3 What the wallet cap covers, and what it does not

* **The cap is per wallet.** A holder refuses to hold more than 0.5 x cover at a home: $25 000
  at n = 4. It says nothing about the sum over holders, and ten holders each at the cap hold ten
  times the cover (section 6: "not enforceable").
* **Pending pledges per witness** (the value in flight before a payment is final). A witness holds
  a vote until the transition is sealed; at $4 000 a second and the measured confirmation that is
  $85 (n = 4), $116, $332 and **$1 170** (n = 31) at any instant: negligible against the bonds. The
  worst case is a different figure: an authorisation stays usable for `pledge_ttl` (600 s), so up
  to `flow x 600 s` = **$2.4 million** of signed, unspent authorisations can be outstanding if payers
  delay submitting them, which exceeds every wallet cap and every cover in the table. Only the
  first figure is measured; the second is an upper bound on a behaviour that this repository
  cannot see. In v1 the cap is compared to what a wallet holds, so a holder's own exposure
  is bounded, while the constellation's total pending value is not.
* **Unbond horizon.** The rule (a bond must still be locked for at least `min_unbond`, 90 days)
  is not set by machine time: a claim takes under a second of machine time. It is set by how
  long equivocation may stay unnoticed; 90 days against a 60-second detection assumption is a
  factor of 130 000, which is slack for slow gossip and absent holders, not a measured margin.
  The cost of that slack is the capital: $77 500 a year to carry 31 bonds of $25 000 at 10%,
  about 1.2 x 10^-7 dollars per payment at the assumed 20 payments a second (2.5 x 10^-6 at one
  a second): cheap per payment when the home is busy, a fixed cost the operator carries when it is not.
* **What a holder actually has.** Deterrence, not compensation. A claimed bond goes 10% to the
  claimer and 90% to a beneficiary the auditors name (section 7: "not victim compensation"), so a
  holder who is double-spent loses the coin and is paid only if the beneficiary chooses to. The
  holder's protection is that colluding witnesses are unlikely to gain by cheating
  (12.2), and that the home is chosen with a cover well above what the holder places there.
  Waiting for confirmation (21 to 292 ms here) does not reduce this risk, because the conflicting
  vote does not exist yet at confirmation time; only the bond and the cap do.

### 12.4 What this changes in the repository

Nothing in code: no default was clearly wrong by these numbers (`CAP_FRACTION`, `claimer_bps`
and the 90-day horizon are policy, not performance). Section 6's "`max_concurrent_loss`
is an assumption" is now a worked example of how large the assumption is relative to the bond.
An operator must replace the five assumptions above with their own and run the script again;
RELEASE_GATES B2 still needs real bonds, independent auditors and measured detection time.
