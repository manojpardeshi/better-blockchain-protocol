# Design: paid stamps (the stamp desk)

Status: implemented (tasks 1 to 15; task 16, measurement, is done in a loaded sandbox only (section 14), not on target hardware; the multi-desk purchase of section 9 is one payment, no longer a deviation). Section 1
describes the code before this change, as it was when the design was written. Companion to [V1_SCOPE.md](../V1_SCOPE.md) and
[BONDS.md](BONDS.md). Verified against commit `0c43c44`.

Goal: a stamp (SPEC §3.10) is obtainable only by paying a Sigil asset, the
witness's blind-signing call stops being public, and the witness stays blind to
value and gains no validator.

## 1. What the code does today (verified)

* **Stamps are free to anyone.** `WitnessServer.dispatch` serves `sell_stamp`
  to any caller (`sigil/server.py`, `method == "sell_stamp"` ->
  `Witness.sell_stamp`, which only checks `self.stamps is not None` and
  returns `StampMint.sign_blinded`). `ADMIN_METHODS = ("freeze", "adopt",
  "settled")` does not include it. The Rust daemon does the same: `call()` in
  `rust/sigil-witness/src/server.rs` routes `"sell_stamp"` to
  `Witness::sell_stamp`, and `ADMIN_METHODS` is `["freeze", "adopt", "settled"]`.
  The rate limiter charges it like any call (`WitnessServer._admitted`), so the
  only brake is 20 req/s per client address. WIRE.md "Admission control",
  SPEC §5.6 and ECONOMICS.md already say this.
* **Redemption.** `Witness.spend` (and Rust `spend_inner`) redeems the stamp
  **before** any other validation, persists `("stamp", serial, True)` and only
  then checks home, lock and generation. A rejected SPEND therefore still
  burns its stamp. For a request that is served, the burn is written in the
  **same transaction** as the vote it paid for (Python `_spend`, Rust
  `persist`), so a crash never burns a stamp without serving the request and
  a retry with the same stamp works; the burn alone is written when the
  request is refused. The promise is "at most once", not "exactly once": see
  WIRE.md. `StampMint.redeem` rejects a missing, unverifiable or
  already-redeemed serial with `Rejected("missing or spent stamp")`.
* **Stamps are per witness.** Each witness has its own RSA key
  (`StampMint`; sidecar `<store>.stamps.json` holds `{n,e,d}`, mode 0600). The
  wallet keeps `Wallet.stamps: {witness_pk: [stamp,...]}` and
  `request_seal` asks **every** witness of the home to vote, attaching
  `stamp_for(w)` for each; one input in a constellation of n members costs n
  stamps, one from each witness. `Wallet._stamp_for` pops the stamp before the
  request is sent, so a request lost in flight loses the stamp.
* **What is persisted.** Witness store (`sigil/store.py`, kinds): `stamp` (key =
  redeemed serial, so redemption survives restart), `stamp_key` (the **public**
  key `{n,e}`, pinned; store `format` becomes 3), and the private exponent only
  in the sidecar file. `witnessd.build_witness` refuses to start with a missing
  or differing sidecar once pinned or once serials were redeemed; the Rust
  daemon (`main.rs`) does the same. **No store change is needed in either
  witness for this design.** The buyer's wallet persists bought stamps in
  `state.json` (`wallet_store.save`, key `stamps`).
* **`/v0/info`.** `WitnessServer.info` returns `{pk, constellation, version,
  frozen, stamps: {n,e}|null, features}`; `RemoteWitness.__init__` parses
  `stamps` into `RemoteWitness.stamps.public`. Rust `Witness::info` is the same.
* **CLI.** `cli.cmd_buy_stamps` calls `Wallet.buy_stamps(cid, count)`, which for
  every witness of `cid` with a stamp key loops `buy_stamp(public,
  w.sell_stamp)`; a refusal stops that witness's loop silently.
* **Payment file.** `{"dossier": {transitions, seals, charters}, "refs": [{tx,i}]}`
  (`cli._deliver_payment`). `verify_payment.verify_payment` and
  `Wallet.receive` verify history; `Wallet.receive` additionally requires that
  the parcel's sigil is one the wallet **issued** (`Wallet.address` adds it to
  `Wallet.issued`), that it is not already held or spent, and that a quorum of
  the home's witnesses answered STATUS with at most f reporting it bound.
  `verify_payment` alone does **not** check unspent-ness or addressee.
* **No limit** on dossier size or depth exists in `validate.py` or the CLI
  (V1_SCOPE 5.1).

## 2. Threat model

| # | Threat | Today | In this design |
|---|---|---|---|
| T1 | Free stamps: anyone obtains unlimited stamps | Yes (section 1) | `sell_stamp` becomes an operator-authenticated call; only the desk (holding a scoped token) calls it. Residual: the **starter allowance** (section 7) is deliberately free and bounded. |
| T2 | Replay of one payment for several batches | n/a | A quote has a fresh one-time address (`Wallet.address`). The desk's wallet refuses a second receipt of the same sigil ("address already used"), and a payment to quote A cannot be presented under quote B because the parcel's sigil must equal B's. One payment buys exactly one quote, once. |
| T3 | Payer reuses one purchase id with different blinded values after paying | n/a | Binding rule: the first accepted `(purchase_id, blinded list)` wins; a different list gets `conflict`. |
| T4 | Desk takes payment and does not deliver | n/a | Not preventable by protocol. Mitigations: purchase is idempotent and resumable (section 5); quote is signed by the desk key, so the payer holds signed evidence that the desk quoted a price for that address; reputation and the operator's accountability. **A live desk refunds a paid, undelivered purchase on request, once, never together with the stamps (section 15.2); a dead or dishonest desk still keeps the money (15.4).** |
| T5 | Desk and witness collude | n/a | They are the same operator, so this is **in-scope trust**: the operator can already refuse service or log everything the witness sees. The design keeps the witness blind to value; the desk (not the witness) sees payments. See linkability, section 6. |
| T6 | Desk compromise: signs unlimited stamps | n/a | The desk holds only a token scoped to `sell_stamp` (section 8, "scoped token"), not the full admin token, which also authorises irreversible FREEZE/ADOPT. A stolen desk token still yields free stamps; it cannot rotate or freeze the witness. |
| T7 | Payer pays, then the coin turns out unspent-elsewhere / forged history | n/a | Desk uses ordinary holder-side validation (`Wallet.receive`), including the "unspent" STATUS quorum check, and deep confirmation (section 5, step 4). The parcel is locked to a fresh desk key, so after receipt the payer cannot spend it. |
| T8 | Resource exhaustion of the desk (huge dossiers, many quotes, replays) | n/a | Body cap, dossier limits (V1_SCOPE 5.1), quote cap per client and in total, rate limit per client (`ratelimit.RateLimiter`), starter quota per client. |
| T9 | Lying advertisement: fake desk URL or price | n/a | The desk URL comes from `/v0/info` of the witness. The client takes the stamp **public key from the witness**, never from the desk, and verifies each unblinded stamp against it (`stamps.verify_stamp`). A fake desk can only take payment, not forge stamps. The quote is signed by the advertised `desk.pk`. **The advertisement itself is now signed by the witness key (section 15.1)**, so a path attacker on plain http can no longer swap the desk, its key, its price or the stamp key; before this the swap was an open residual. |
| T10 | Lost response: money paid, signatures not received | n/a | Idempotent purchase (section 5); the client persists serials and blinding factors **before** sending. |
| T11 | Stamp consumed by a lost SPEND | Yes | Unchanged; documented (V1_SCOPE section 4). |

## 3. Architecture

```
                         (private network, scoped token)
 buyer ---HTTPS---> stamp desk (python -m sigil.deskd) ---------> witness /v0/sell_stamp
   |                  holds an ordinary Sigil wallet               (Python or Rust)
   |                  desk.db (purchases)                         knows only blinded values
   | payment file                                                  stamp private key (sidecar)
   | + blinded serials
```

* One desk per witness (stamp keys are per witness). `deskd` is always Python
  because the desk is a Sigil wallet and only Python has a wallet; it talks to a
  Python or Rust witness over HTTP.
* The witness changes only in that `sell_stamp` needs a bearer token and `/v0/info`
  can advertise the desk.
* The desk verifies and **receives** the payment with the normal holder-side
  validator (`Wallet.receive`) before it asks for a signature.

**Choice: a separate desk process per witness, rejected alternative: one desk
for a whole constellation.** A shared desk would need a shared stamp key across
witnesses (or one blind signature per witness per purchase from one place),
which couples members and gives one party the power to sign for all of them.
The per-witness design keeps each operator self-contained and matches the key
layout in code.

**Choice: payments are one-time-address quotes, rejected alternative: a
static desk address plus a memo.** `Wallet.receive` only accepts addresses the
wallet issued, a reused address is "already used: one sigil can only ever be
spent once", and a memo would not bind a payment to a purchase.

## 4. Wire protocol (desk)

Same envelope as WIRE.md: success `{"ok": result}`; failure `{"error": kind,
"message": str, "vote": null}` with kinds `rejected` (403), `conflict` (409),
`bad_request` (400), `internal` (500); 429 `rate limited` with `Retry-After`;
plus **503** with kind `rejected` and `"retryable": true` for conditions that
clear by themselves. Big integers are lowercase plain-hex strings (parsed with
`stamps.parse_hex`). Request bodies must be portable JSON
(`encoding.portable`). Max body 16 MiB for `purchase`, 64 KiB for the others.

### 4.1 `GET /v0/desk/info`

```json
{"ok": {
  "pk": "<desk Ed25519 public key, hex>",
  "witness_pk": "<witness public key>",
  "constellation": "<witness's cid>",
  "stamp_key": {"n": "<hex>", "e": "<hex>"},
  "price": {"asset": "<asset id>", "amount": 5},
  "payment_home": "<cid where quotes' addresses live>",
  "max_batch": 64,
  "quote_ttl": 900,
  "pay_grace": 43200,
  "starter": {"count": 3, "window": 86400}
}}
```

`price.amount` is per stamp, an integer in the asset's smallest unit.
`starter` is `null` when the starter allowance is disabled.

### 4.2 `POST /v0/desk/quote`

Request: `{"purchase_id": "<64 hex chars, chosen by the client>", "count": 10}`

Response:

```json
{"ok": {
  "purchase_id": "<same>", "count": 10,
  "asset": "<asset id>", "amount": 50,
  "address": {"home": "<cid>", "lock": {"op":"sig","pk":"<fresh>"}, "salt": "<hex>"},
  "expires": 1780000900,
  "desk": "<desk pk>", "sig": "<Ed25519 over domain 'desk-quote' of {purchase_id,count,asset,amount,sigil,expires}>"
}}
```

`amount = count * price.amount`; `sigil = model.sigil_of(address)`.

* **Idempotent.** The same `purchase_id` with the same `count` returns the same
  quote (same address, same expiry). A different `count` is `409 conflict`.
* Errors: `400` (`purchase_id` not 64 lowercase hex, `count` not in `1..max_batch`);
  `403 rejected "too many open quotes"` (quote cap, section 5);
  `429`.

### 4.3 `POST /v0/desk/purchase`

Request:

```json
{"purchase_id": "<as quoted>",
 "payment": {"dossier": {"transitions": {}, "seals": {}, "charters": {}}, "refs": [{"tx": "<tid>", "i": 0}]},
 "blinded": ["<hex>", "..."]}
```

`blinded` has exactly `count` distinct integers, each in `(0, stamp_key.n)`.
`refs` may list outputs for **other** desks or orders (the client pays a whole
constellation in one transition, section 9; the shipped client lists only the desk's
own); the desk acts only on the single ref whose output's `sigil_of` equals the
quote's sigil and ignores the rest. An output that is not the quote's own can
never pay it, and an output taken for one quote can never pay another, because
the quote's address (and so its sigil) is unique to one purchase of one desk.

Response: `{"ok": {"purchase_id": "...", "signatures": ["<hex blind signature>", ...]}}`
in the order of `blinded`. Replaying a delivered purchase returns **the same**
list (section 5).

Checks, in order (each failure leaves the purchase at its previous state):

1. Shape and size: else `400`.
2. Quote exists: else `403 "unknown purchase"`. A quote that is `delivered`
   answers immediately (idempotent) if `blinded` matches its stored binding, else
   `409 "purchase_id bound to a different request"`.
3. Not expired beyond the grace period (`now <= expires + pay_grace`), unless
   the purchase is already `paid`: else `403 "quote expired"` (section 5, "Payment
   after expiry").
4. No ref matches the quote's sigil: `403 "payment not addressed to this quote"`.
5. Payment too large or over the V1_SCOPE 5.1 limits: `403 "payment too large"`.
6. Parcel verification **without taking custody**: `Verifier.verify_parcel` over
   the merged dossier, then require `parcel.asset == quote.asset`,
   `parcel.amount == quote.amount` (exactly), `parcel.home == address.home`,
   `parcel.lock == address.lock`: else `403 "payment does not match the quote"`.
   `InvalidDossier` -> `403 "invalid payment: <message>"`.
7. Take custody: `Wallet.receive(dossier, [ref], deep=True)`, then save the
   wallet. Failure modes: `InvalidDossier("parcel was already spent")` or
   "already consumed" -> `403`; "too few of the parcel's witnesses answered" ->
   `503 retryable` (the home is unreachable; nothing was taken).
8. Ask the witness to blind-sign each value (`POST <witness>/v0/sell_stamp`
   with the scoped token). Any transport failure or non-ok reply -> `503
   retryable "stamp service unavailable"`; the purchase stays `paid` and the
   payer retries with the same `purchase_id`.

### 4.4 `POST /v0/desk/starter`

Request `{"blinded": ["<hex>", ...]}` (1..`starter.count` values). Response
`{"ok": {"signatures": [...], "remaining": k}}`. Errors: `403 "starter
allowance used"` with `"retry_after": seconds`; `400`; `429`. No payment, no
idempotency: a lost response loses allowance, never grants extra (section 5
rule S1). The client key is `ratelimit.client_key(peer address)`. Nothing else
says whose the request is (section 15.7).

## 5. Durability and idempotency

Desk state: a SQLite file `desk.db` (WAL, `synchronous=FULL`, the same pragmas
as `store.WitnessStore`) plus the desk's wallet directory
(`wallet_store`, atomic file writes). The desk takes an exclusive lock on
`<dir>/.desk.lock` and refuses to start if held; the operator withdraws revenue
only with the desk stopped (a normal `cli pay` against the desk's wallet
directory), because the wallet directory permits one state-changing process at
a time.

`desk.db` tables:

```
meta(key TEXT PRIMARY KEY, value TEXT)            -- schema 1, desk pk, pinned witness_pk, stamp_key
purchases(purchase_id TEXT PRIMARY KEY, client TEXT, count INTEGER, asset TEXT, amount INTEGER,
          address TEXT, sigil TEXT, expires INTEGER, created INTEGER,
          state TEXT,            -- quoted | paying | paid | delivered
          blinded TEXT, blinded_hash TEXT, signatures TEXT)
starter(client TEXT PRIMARY KEY, window_start INTEGER, used INTEGER)
```

Rules (what the desk must persist **before** replying):

* **Q1 (quote).** Create the address (`Wallet.address(payment_home)`), save the
  wallet (so the key and the issued sigil are durable), then INSERT the
  `quoted` row, and only then reply. A crash between leaves an unused address;
  a retried quote makes a new one.
* **P1 (bind).** Before calling `Wallet.receive`, in one transaction set
  `state = 'paying'` and store `blinded` and `blinded_hash = H(blinded list)`.
  After this, a different blinded list for this `purchase_id` is `409`.
* **P2 (custody).** Call `Wallet.receive`, then `wallet_store.save` (fsync,
  atomic rename) **before** marking the purchase `paid`.
* **P3 (paid).** UPDATE `state = 'paid'` only after P2.
* **P4 (deliver).** Obtain all signatures; in one transaction store
  `signatures` and set `state = 'delivered'`; reply **after** the commit.
* **Recovery.** On startup and on any retry of a `paying` row: if
  `Wallet.holdings` contains a parcel whose sigil equals the row's sigil, the
  payment was taken (crash between P2 and P3): set `paid` and continue; else
  nothing was taken: set `quoted` and clear `blinded`. A `paid` row is re-signed
  from its stored `blinded` list. RSA blind signing is deterministic
  (`blinded^d mod n`), so re-signing yields the identical signatures; the stored
  copy only avoids a witness round trip.
* **S1 (starter).** The quota row is UPDATEd and committed **before** any value
  is signed. A crash after the commit loses allowance; it can never grant extra.
* **Payment after expiry.** `expires` tells the buyer when to stop paying a quote; it
  does not make the desk refuse a payment that was made in time. One payment pays
  several desks and any of them can be down when it is shown (section 9), so a
  desk honours a payment for a `quoted` row, at the quoted price, until
  `expires + pay_grace` (default 12 h, always below the 24 h after which the row
  and its address key are deleted). Rejected alternatives: *refuse after
  `expires`* (a payment sealed in time is stranded at an address only the desk can
  spend, and a late desk would be the buyer's loss); *prove the seal time to the
  desk* (a transition carries no trusted time, so the desk could not check it).
  After `expires + pay_grace` the desk refuses with `quote expired` and the buyer
  keeps the order, flagged `stuck`; `refund-stamps` can still have the desk take that late payment and
  give it back (section 15.2), if the desk still holds the quote (the row is kept 24 h).
* **Pruning.** `quoted` rows past `expires` and unpaid are deleted after 24 h;
  `delivered` rows are kept for `retention` (default 30 days) so that late
  retries still return the same signatures.
* **Caps.** At most 8 open (`quoted`, unexpired) quotes per client and 10,000 in
  total; beyond that `403 "too many open quotes"`.

Crash matrix (retry = client repeats `purchase` with the same `purchase_id` and
the same body):

| Crash point | State on disk | Result of retry |
|---|---|---|
| after Q1 insert, before reply | `quoted` | client re-requests quote with the same id: same quote |
| after P1, before receive | `paying`, wallet lacks parcel | recovery -> `quoted`, purchase proceeds |
| after P2 save, before P3 | `paying`, wallet has parcel | recovery -> `paid`, signs, delivers; **no second charge** |
| after P3, witness unreachable | `paid` | 503 until the witness is back, then delivers |
| after P4 commit, response lost | `delivered` | returns the stored signatures; no second charge |
| payer sends a different blinded list | any state past P1 | `409` |

Client-side durability (section 9) mirrors this: the client persists
`purchase_id`, serials, blinding factors and the payment's `tid` before sending,
because without the blinding factor `r` the returned signatures cannot be
unblinded.

## 6. Linkability: what remains unlinkable

Parties and what each sees:

* **Desk** (operator): the payer's payment dossier, i.e. the coin's full
  history (inherent to any payee) and **all outputs of the payment
  transition**, including the payer's change output (address and amount); the
  `purchase_id`, `count`, the blinded values, the client network address and
  timing.
* **Witness** (same operator): at SPEND time, the sigil, generation, header,
  home, lock, salt, unlock, the stamp `{serial, sig}`, and the client network
  address and timing. It never sees amounts or assets.

Unlinkable: a stamp's `serial` and `sig` to the blinded value the desk signed.
RSA blinding with a uniformly random `r` makes `FDH(serial)*r^e mod n`
independent of `serial`, and the desk (or witness) holds one key, so it cannot
tag batches by key. Hence the desk cannot tell **which stamp in a later SPEND**
came from **which purchase**, and the desk's list of blinded values (count `k`)
reveals no serials.

**Not** unlinkable, and the design does not hide it:

1. **Payer to purchase.** The desk knows who paid (the payment's coin history
   and the payer's network address).
2. **Purchase to spend, by metadata.** An operator that runs both desk and
   witness can correlate by client address, timing and batch size (a purchase
   of exactly 10 at 12:00 from address A, then 10 spends of one wallet from A at
   12:05). The anonymity set is the set of buyers in the same window with
   similar patterns. Mitigations are the client's: buy in common batch sizes,
   buy ahead of time, connect via a different network path. The CLI cannot
   enforce this.
3. **Change linkage.** The change output of the payment is visible to the desk
   with its `lock` and `salt`, so the desk can compute its **sigil**. When the
   payer later spends that change at a home whose witnesses the operator runs,
   the operator can recognise the spend as the payer's. The stamp attached is
   still unlinkable, but the *spend* is linked to the purchase through the
   change sigil. Mitigations: pay with exact change (`--exact`, the client first
   splits a coin to the exact amount with a separate transition, which costs
   stamps at the payer's home) or send change to a home the desk's operator does
   not run (`--change-home CID`).
4. **One transaction pays all desks of a constellation** (section 9), so those
   desks can see that the same payer bought from each of them. They are
   different operators, and they learn each other's price and amount. Buyers
   who dislike this pay each desk with its own transition.

What the witness does **not** learn from the existence of the desk: values,
assets, or the payer; it never sees the payment.

## 7. Bootstrap: paying for stamps needs a spend that needs stamps

The payer's payment to the desk is an ordinary SPEND at the payer's **home**
(the coins' home), whose witnesses may require stamps. A new user, or one who
ran out, has none.

Options considered:

1. *"Homes do not require stamps for payments to a desk address."* **Rejected,
   not implementable.** A witness sees `{sigil, header, home, lock, salt,
   unlock}`; the header commits only to the hash of the body (`model.header`),
   so the witness never learns the destination and cannot recognise a payment
   to a desk. Making it see the destination would break blindness.
2. *Payee-sponsored stamps (the payer's counter-party sends stamps with the
   payment).* Stamps are bearer tokens and could ride along in payment files.
   Good complement for later; it does not help a user who has nothing, and it
   needs a new field in the payment file. Not in v1.
3. **Chosen: a small starter allowance at each desk, rate-limited per client,
   free.** `POST /v0/desk/starter` signs up to `starter.count` (default **3**)
   blinded values per client key per `starter.window` (default **86,400 s**)
   per desk.

Why this one: it is the only option that works for a user with nothing and
needs no change to the witness's SPEND path or to blindness. Its cost is
bounded by an amount the operator already accepts: today a client address can
make a witness do work at the rate limit (20 req/s) for free; the starter adds
at most 3 stamps per day per client key, and a stamp only buys one SPEND vote
at that witness. An attacker with `K` client keys gets `3K` free stamps per day
per desk, which is the same Sybil exposure the rate limit already has (SPEC
§5.6: "an attacker with many addresses gets proportionally more capacity"),
bounded and priced by IPv4 address or IPv6 /64.

Sizing: paying all desks of a constellation C in **one** transition (section 9)
costs the payer one stamp from each of the `n_H` witnesses of the coin's home H,
plus spare for retries. With `count = 3` per desk a wallet can make one
payment and two retries per day per home. Therefore the CLI flow for a new
user is: `buy-stamps H 3 --starter` (stamps for the home of the coins), then
`buy-stamps C 50` (paid stamps for the constellation they will spend in).

Operators may set `--starter-count 0` to disable the allowance; then new users
must receive stamps from someone else (option 2, or out-of-band).

## 8. Exact changes per file

### 8.1 Python

* `sigil/server.py`
  * `ADMIN_METHODS = ("freeze", "adopt", "settled", "sell_stamp")`; remove the
    `sell_stamp` branch from `WitnessServer.dispatch` and serve it from
    `_admin` (`w.sell_stamp(parse_hex(body["blinded"]))` -> hex string).
    `RemoteWitness.admin_methods` follows automatically, so `RemoteWitness`
    sends its `admin_token` with `sell_stamp`. `RemoteStandby` /
    `STANDBY_ADMIN_METHODS` are unchanged.
  * **Scoped token.** `WitnessServer.__init__` gains `stamp_token: str | None`.
    `check_admin(header, method)`: for `sell_stamp` accept either `admin_token`
    or `stamp_token`; for every other admin method only `admin_token`. Message
    for disabled: "admin calls are disabled on this witness (no admin token)"
    (was "rotation calls are disabled..."; keep identical text in Rust).
    Both comparisons use `hmac.compare_digest` as today.
  * `WitnessServer.__init__(..., desk: dict | None = None)`; `info()` adds
    `"desk": desk` (the dict, or `None`). `StandbyServer.info` sets `desk=None`.
  * `RemoteWitness.__init__`: parse `info.get("desk")` into `self.desk`
    (`None` unless it is an object with string `url` starting with `http`,
    string `pk`, string `asset`, int `amount > 0`, int `max_batch` in
    1..1024; anything else counts as no desk, never an error).
    `_info_shaped` unchanged.
* `sigil/witnessd.py`
  * `run`: `--stamp-token FILE` (scoped token, read with `load_admin_token`);
    `--desk-config FILE` (JSON `{url, pk, asset, amount, max_batch}`, shape
    checked at startup, requires `--stamps`).
  * **Startup rule:** `--stamps` requires `--admin-token` or `--stamp-token`
    (else `SystemExit("--stamps needs an admin or stamp token: stamps are sold only through the desk")`).
    There is no legacy open-sale flag.
  * Pass `stamp_token` and `desk` to `WitnessServer`.
* `sigil/witness.py`: **no change** (`Witness.sell_stamp` stays; the in-process
  `Network` keeps using it).
* `sigil/store.py`: **no change.**
* `sigil/desk.py` (new): `DeskStore` (desk.db), `Desk` (state machine of
  section 5; holds a `Wallet`, a `RemoteWitness` with the scoped token, the
  desk `KeyPair`), `DeskServer` (HTTP, same handler structure and rate limiter
  as `WitnessServer`; calls serialised by one lock, the witness round trips
  happen **inside** the per-purchase critical section but outside the global
  lock for other purchases: use a per-`purchase_id` lock plus one lock for the
  wallet).
* `sigil/deskd.py` (new): `python -m sigil.deskd run --wallet DIR --db FILE
  --key FILE --witness URL --witness-token FILE --price ASSET:AMOUNT
  --payment-home CID [--max-batch 64] [--quote-ttl 900] [--starter-count 3]
  [--starter-window 86400] [--host] [--port] [--rate-limit]` and `deskd init`
  (creates wallet, key, db; prints the `desk` object for `--desk-config`).
  At startup it GETs `<witness>/v0/info` and refuses to start unless
  `desk` there equals its own configuration, `stamps` is non-null, and the
  `witness_pk` and `stamp_key` equal what `desk.db` pinned on first start.
* `sigil/wallet.py`
  * `Wallet.stamp_orders: dict` (purchase_id -> order, below), initialised in
    `__init__`.
  * `Wallet.payment_outputs_many(asset, [(address, amount), ...])` returning
    `(refs, outputs)` with one change output, built like `payment_outputs`.
  * `Wallet.buy_stamps` (in-process `Network` path) unchanged.
  * New module `sigil/stampdesk_client.py` with the purchase state machine of
    section 9 (kept out of `wallet.py` to avoid growing it).
* `sigil/wallet_store.py`: persist `stamp_orders` under `state.json` key
  `"stamp_orders"` (default `{}` on load; older wallets load unchanged; the
  docstring layout comment is updated).
* `sigil/cli.py`: `buy-stamps` as in section 9; `cmd_buy_stamps` replaced.
* `sigil/network.py`: `Network.create_constellation(..., stamps=True)` unchanged.
* `testnet/launcher.py`: pass `--admin-token` (or `--stamp-token`) when
  `stamps` is true and write the token file; add a desk process per
  witness (done, section 13). `testnet/preflight.py`: GET `/v0/info`; if `stamps` is non-null,
  POST `/v0/sell_stamp {"blinded":"2"}` without a token and require `403`
  (see task 14).

### 8.2 Rust (`rust/sigil-witness`)

* `src/server.rs`: `ADMIN_METHODS: [&str; 4] = ["freeze", "adopt", "settled",
  "sell_stamp"]` (the `"sell_stamp"` route in `call()` stays; `read_body(admin,
  ..)` now checks the token first; `limited(r, limiter, &ADMIN_METHODS)` exempts
  it from the rate limiter like the other operator calls). `check_admin` takes
  the method and a second optional token: for `sell_stamp` accept the admin
  token or the stamp token. Message text as in Python. Update the module doc
  table (admin column).
* `src/witness.rs`: `Witness` gains `desk: Option<Json>` set by
  `with_desk(Json)`; `info()` adds `("desk", desk or Json::Null)`. `sell_stamp`
  unchanged.
* `src/main.rs`: `run` flags `--stamp-token FILE`, `--desk-config FILE`;
  same startup rule as Python (`--stamps` needs a token); pass the stamp token
  to `router_with_limits`.
* `src/store.rs`, `src/stamps.rs`, `tests/vectors.json`: **no change**
  (vectors call `Witness::sell_stamp` directly, not HTTP).
* `tests/` (HTTP-level): see section 11.

### 8.3 Docs (kept consistent by task 15)

`docs/WIRE.md` (table row for `/v0/sell_stamp` marked admin; "Why a rate
limit and not stamps by default" paragraph; desk endpoints; `info.desk`),
`docs/SPEC.md` §5.6 (the SHOULD becomes: stamps are sold through a payment
gate), `docs/ECONOMICS.md` (`paid_stamp_gate` can be true only for witnesses
running a desk; the statement "There is no such gate in the reference daemon
today" is removed once the desk ships), `docs/OPERATOR_TESTNET.md` item 4 and
the backup list (desk wallet dir, `desk.db`, `desk-key.json`).

## 9. CLI `buy-stamps` and the client state machine

```
buy-stamps CID COUNT [--max-price P] [--starter] [--exact] [--change-home CID2] [--resume]
refund-stamps CID [--purchase-id ID] [--change-home CID2]   (section 15.2)
```

Output (JSON): `{"stamps": {witness_pk: n_held}, "spent": {asset: amount}, "orders": [...]}`.

An **order** (persisted in `state.json` key `stamp_orders`):

```json
{"purchase_id": "...", "witness_pk": "...", "desk_url": "...", "count": 10,
 "asset": "...", "amount": 50, "sigil": "...",
 "serials": ["..."], "r": ["<hex blinding factor>", "..."], "blinded": ["<hex>", "..."],
 "state": "created|quoted|paid|done", "payment_tid": "<tid or null>", "ref": {"tx":"..","i":0}}
```

Flow for `buy-stamps CID COUNT` (no `--starter`), which is one code path for any
number of desks (a constellation with one desk is the case n = 1). "Order" means
one batch (at most `max_batch` stamps) at one desk; a desk gets several orders when
`COUNT > max_batch`.

1. **Settle** what earlier runs left. For every unfinished order of a witness of
   `CID`: its quote must verify under the desk key the witness advertises now
   (DESK-10; otherwise it is not touched and, unpaid, dropped). Orders with a
   recorded payment are grouped by transaction; each group is `paid`, `pending`
   (still being settled: reseal it, report, nothing else) or `dead` (never bound:
   its orders return to `quoted` and join the next payment). A quote with under 60
   seconds left is dropped, unpaid. Unfinished orders count toward `COUNT`, delivered
   or not, so a resumed run never buys the same stamps again. `--top-up` makes
   `COUNT` the number of stamps to hold per witness.
2. **Plan.** For each desk with an advertisement, `COUNT <= max_batch` orders are
   created for what is still missing: serials (`secrets.token_hex(16)`), blinded
   values (`stamps.blind`), the `purchase_id`; the wallet is **saved**. Witnesses
   without a desk are skipped and reported.
3. **Quote, all desks first.** `POST quote` for every order without one. The quote
   is verified: signature under the advertised `desk.pk` (bound to the desk), the
   advertised price (a desk that quotes another price than it advertises is dropped,
   unpaid), expiry, and the address's home being trusted. Quotes are independent: a
   desk that is down, or refuses, only loses its own order, which stays `created`
   for a retry with the same `purchase_id` (idempotent at the desk); no money has
   moved. The remaining desks are still paid (rejected alternative: abort the whole
   purchase when one desk fails, which would make every purchase as unreliable as
   its least reliable desk; the report names the desks left out and
   `buy-stamps --top-up COUNT` buys exactly those later).
4. **Pay, once per asset.** Quoted, unpaid orders are checked against `--max-price`
   (per desk, in total) and for the desks' trusted sets (a desk that would refuse
   the history of the chosen coins is left out and the rest recomputed). Then ONE
   transition per asset: `payment_outputs_many` (output `i` pays order `i`, in
   order, plus at most one change output; at most 100 orders per transition),
   `prepare`, **record the transaction id and output in every order**, `authorise`
   (the pledge), **save the wallet**, only then `seal`, `finalise`, state `paid`,
   save. This is write-ahead order: the intent and the pledge are durable before any
   witness sees the transition, so a crash anywhere after the save is resumed (step 1:
   reseal or settle), never paid again. A `seal` failure follows `cmd_pay`'s handling
   (`unpledge_if_unbound`); the orders keep the transaction id and are settled by
   step 1 next time. If the wallet cannot cover the sum nothing is paid and the
   orders are dropped.
5. **Deliver, per desk.** `POST purchase` to each desk with the payment's dossier
   (`ancestry([tid])`) and `refs: [that order's output]`. Each desk verifies only
   its output (section 4.3). On 503 or a transport failure: keep `paid`, report,
   do **not** pay again. On success unblind (`stamps.unblind`), verify each with
   `stamps.verify_stamp` under the witness's key, append the valid stamps to
   `Wallet.stamps[witness_pk]`, state `done`, save. The payment's history
   (`Wallet.completed`) is released only when every order paid by that transaction
   is `done`: the other desks are shown the same dossier, and `cli pay` does not
   hand a payment out as a file while a desk still needs it. Invalid signatures are
   dropped and reported.
6. `buy-stamps --resume` performs steps 1, 3, 4 (for orders already quoted) and 5
   only: nothing new is planned.

**Multi-desk partial failures** (decisions; tests in `tests/test_stamp_multidesk.py`):

| State | What happens |
|---|---|
| a desk is down or refuses at quote time | nothing paid for it; the others are paid; `--top-up` later |
| a desk quotes a different price than it advertised | its order is dropped before paying; the others are paid |
| quotes with different `expires` | a quote with under 60 s left is left out; the others are paid |
| the payment is final, some desks are down or refuse | each order stays `paid` with its output; `--resume` retries each independently, as often as needed, until the desk's grace period ends |
| a desk saw the payment only after its quote expired | honoured until `expires + pay_grace` (section 5) |
| after `expires + pay_grace` | `purchase` is refused; the order is kept, `stuck`; the coin is at the desk's address: `refund-stamps` (section 15.2) has the desk take the payment and return it, while it still holds the quote (24 h) |
| a desk changes its price after quoting | the quote (signed, stored at the desk) stands; price changes affect only new quotes |
| one output of the payment is invalid (underpaid, wrong lock) | that desk refuses with `payment does not match the quote` and takes nothing; the other desks are unaffected; the short output stays at that desk's address |
| the buyer dies after saving the intent, before or during the seal | resumed from the wallet: reseal or settle the recorded transaction; never a second payment |
| the buyer dies after the seal, before any desk was contacted | the same; the payment is final and every order is delivered |
| a desk is shown a payment with outputs for other desks | it acts only on the output addressed to its quote; limits on the transition (inputs, outputs, votes) apply to the whole dossier |
| the same payment is shown twice to a desk | the second is idempotent: the same signatures, never new ones; other blinded values for the same `purchase_id` are `conflict` |

`--starter`: skip quotes and payment; for each desk with `starter`, send up to
`starter.count` fresh blinded values to `/v0/desk/starter`, persist the order
(serials and `r`, state `created`) **before** sending, then unblind, verify and
store. `--exact`: split a coin to the exact total first (separate transition).
`--change-home`: the change output uses a fresh address at that home.

Exit codes follow `cli.main` (1 on `CliError`/`SealFailed`).

### 9.1 Where a crash can fall, and what survives it

The contract: a buyer who has paid obtains the stamps by running `buy-stamps --resume`, across a crash of the
buyer, a crash and restart of a desk, and any number of retries, for as long as the desk comes back within
`pay_grace`; and is charged once. The wallet is two files written one after the other, each atomically
(`dossier.json`, then `state.json`; `keys.json` first when a key was added), so a crash between them leaves the new
history with the old state, which is harmless: a state never names a transaction the dossier lacks.

| Step | Buyer's durable state after it | A crash here (before it / after it) | Verdict |
|---|---|---|---|
| plan: serials, blinding factors, `purchase_id` | `state.json`: order `created` | before: no order, nothing asked, nothing paid / after: the order is quoted by the next run (same `purchase_id`, the desk answers a repeat) | recoverable, nothing paid |
| quote reply | order `quoted` with the signed quote | the desk's row exists and the buyer asked again: same address and expiry (`quote` is idempotent) | recoverable, nothing paid |
| payment authorised | orders carry the transaction ID and output; `pending`, the pledge and the issued change address are in the same `state.json` | before: nothing reached a witness / after: the next run reseals the recorded transition with the unlocks it holds, or, once the pledge expired, settles it (finish or abort with proof); a payment bound at only some witnesses is finished the same way | recoverable, never a second payment |
| seal (votes at the home's witnesses) | none new | a request lost, or the process killed, before or after any one witness voted: as above | recoverable |
| finalise, order `paid`, `completed` | `state.json` with the history kept in `dossier.json` | before: still `pending`, reseal is idempotent / after: delivery is next | recoverable |
| `purchase` sent | none | the desk may have taken the payment and signed, or not; the reply may be lost: the same `purchase_id` and blinded values get the same signatures (`delivered` rows are kept `retention`, 30 days) | recoverable |
| signatures received | `state.json`: stamps appended and the order `done` in one write | before: the desk is asked again, same signatures / after: done | recoverable, stamps are money and durable before anything else |
| history released | `completed` and the outgoing flag dropped only when every order paid by that transaction is `done`; the dossier pruned after | a crash between the two leaves history that is pruned by the next run | recoverable |

| Desk step (`SIGIL_DESK_CRASH_AT`) | Durable at the desk | After a restart | Verdict |
|---|---|---|---|
| `after_quote_address` | the address key in the desk wallet, no row | the buyer asks again: a new address, the old key stays unused | recoverable, nothing paid |
| `after_quote_insert` | the row `quoted` | the same quote is returned | recoverable |
| `after_bind` | the row `paying` with the buyer's blinded values | `recover` puts it back to `quoted` unless the wallet holds the parcel; the resumed purchase takes the payment | recoverable |
| `after_receive_save` | the parcel in the desk wallet, the row `paying` | `recover` finds the parcel and marks it `paid` | recoverable |
| `after_paid` | the row `paid` | the resumed purchase signs | recoverable |
| `after_sign` (new) | `paid`, signatures made but not recorded | the resumed purchase signs the same values again (a blind signature is deterministic) | recoverable |
| `after_deliver_commit` | `delivered` with the signatures | the reply is repeated | recoverable |
| a desk wallet write cut between its files, or any database write | whatever the last completed write left | as the step before it | recoverable |

Outside the contract: a payment first shown after `expires + pay_grace` is refused (the order is kept, `stuck`); a desk
that never comes back keeps the money (a refund needs a live, honest desk, section 15.4); the library path (`buy_stamps` with a caller's own `save`)
is only as durable as that `save`.

`tests/test_stamp_crash_sweep.py` turns every row into a test: the real `sigil.cli buy-stamps` against real desk
servers, the buyer killed at every event of a whole run (each atomic wallet write, each desk request before it leaves
and after the desk answered, each seal request before and after), a desk killed at each crash point and before each of
its writes, each request lost once, a payment bound at only some witnesses, the clock moved past the quote and the
pledge, and random fault sequences from a seed. After each fault the killed side is rebuilt from its files alone,
`--resume` runs, and the test requires: no paid order unfinished, the buyer charged exactly the price of the stamps it
holds, each desk's income equal to the stamps it signed for this buyer.

## 10. Implementation task list

Each task is independently reviewable; order is dependency order. "T" = tests
named in section 11.

1. **Rust and Python scoped admin gate.** `ADMIN_METHODS += sell_stamp`, scoped
   `stamp_token`, new `check_admin` signature, startup rule, message text.
   Python: `server.py`, `witnessd.py`. Rust: `server.rs`, `main.rs`. T: A1-A5.
2. **Info advertisement.** `desk` in `info()` (both), `--desk-config`,
   `RemoteWitness.desk` parsing. T: A6-A8.
3. **Update existing tests and fixtures** that call `sell_stamp` over HTTP
   without a token: `tests/test_wire.py::test_stamps_over_http`,
   `tests/test_byzantine_replies.py` (`sell_stamp` rows), `tests/test_client_robustness.py`,
   `tests/integration/test_stamp_key_restart.py`,
   `tests/integration/test_wire_compat.py` (lines using `/v0/sell_stamp`),
   `research/stamp_cost_probe.py`, `research/rust_stamp_cost_probe.py`,
   `testnet/launcher.py`. Use a token; keep in-process `Network` tests as is.
4. **`sigil/desk.py` store and state machine** (no HTTP): `DeskStore`, quote,
   purchase, recovery, starter, caps, pruning. T: D1-D14 (direct calls).
5. **`sigil/desk.py` HTTP server** and `sigil/deskd.py` (init, run, startup
   checks against the witness). T: W1-W8.
6. **Dossier and payment limits** at the desk (V1_SCOPE 5.1): body cap,
   `payment too large`. T: D15.
7. **`Wallet.payment_outputs_many`** and `wallet_store` `stamp_orders`. T: C1-C3.
8. **`sigil/stampdesk_client.py`** (orders, resume) with a fake desk. T: C4-C8.
9. **CLI `buy-stamps`** (paid, `--starter`, `--resume`, `--max-price`,
   `--exact`, `--change-home`). T: C9-C12.
10. **End-to-end with Python witness** (in-process desk + HTTP witness + CLI). T: E1-E3.
11. **End-to-end with Rust witness** (opt-in like `requires_rust`). T: E4-E5.
12. **Crash tests**: SIGKILL the desk at each crash point of the matrix. T: X1-X4.
13. **Testnet**: `testnet/up.py --stamps` also starts desks and writes the
    price config; README section.
14. **Preflight**: `testnet/preflight.py` fails if an unauthenticated
    `sell_stamp` is not refused with 403. T: P1.
15. **Docs**: WIRE.md, SPEC §5.6, ECONOMICS.md, OPERATOR_TESTNET.md,
    README CLI quickstart (`buy-stamps` usage), as listed in 8.3.
16. **Measurement** (not code): run `research/stamp_cost_probe.py` and
    `rust_stamp_cost_probe.py` behind the desk to set `price.amount`
    (RELEASE_GATES B2).
    **Done on sandbox hardware, still open on target hardware:** section 14 holds the
    measured costs, the break-even price and the verdict on the defaults; they come from
    `python3 bench/run_all.py` and `python3 bench/economics_report.py` (docs/BENCHMARKS.md).

## 11. Acceptance tests

Python unit tests live in `tests/test_desk.py` and `tests/test_desk_wire.py`;
Rust-dependent ones under `tests/integration/` using the existing
`compat_harness` and `requires_rust`.

**Witness gate (A)**
* A1 `test_sell_stamp_requires_token`: with `--stamps` and an admin token,
  `POST /v0/sell_stamp` without `Authorization` -> 403 `rejected`; with a wrong
  token -> 403; with the token -> 200 and a signature that `verify_stamp`
  accepts after unblinding. Run against both daemons.
* A2 `test_scoped_token_only_signs_stamps`: the stamp token signs; the same
  token on `/v0/freeze` and `/v0/adopt` -> 403 and the witness's state is
  unchanged.
* A3 `test_stamps_flag_requires_a_token`: starting either daemon with `--stamps`
  and no token exits non-zero with the stated message.
* A4 `test_sell_stamp_not_rate_limited_like_public_calls`: with a limiter of
  burst 1, authorised `sell_stamp` calls are not 429 (admin exempt), while an
  unauthenticated one is refused before its body is read.
* A5 `test_spend_with_valid_stamp_still_works`: stamps obtained through the
  admin path are redeemed once; the second use is `missing or spent stamp`.
* A6 `test_info_advertises_desk`: `--desk-config` appears in `/v0/info` of both
  daemons, byte-identical JSON; absent flag gives `desk: null`.
* A7 `test_remote_witness_parses_desk`: `RemoteWitness.desk` is set for a good
  object; malformed variants (url not http, amount <= 0, missing pk) give
  `desk is None` and no exception.
* A8 `test_desk_config_requires_stamps`: `--desk-config` without `--stamps`
  exits non-zero.

**Desk state machine (D)**
* D1 `test_quote_is_idempotent`: same `purchase_id` and count -> identical quote
  (address, expiry, signature); different count -> conflict.
* D2 `test_quote_signature_verifies_and_binds_address`: signature verifies under
  `desk.pk`; altering any field breaks it; `sigil` equals `sigil_of(address)`.
* D3 `test_purchase_happy_path`: pay the quoted address exactly; `purchase`
  returns `count` signatures that unblind to valid stamps; the desk wallet
  balance rises by `amount`.
* D4 `test_replay_same_purchase_returns_same_signatures_no_second_charge`:
  repeat `purchase`; identical signatures; desk balance unchanged.
* D5 `test_payment_cannot_buy_two_batches`: present the same payment under a
  second quote -> 403 "not addressed to this quote".
* D6 `test_wrong_amount_or_asset_is_rejected_and_nothing_is_taken`: underpay,
  overpay, wrong asset -> 403; desk balance and holdings unchanged; purchase
  remains `quoted`.
* D7 `test_different_blinded_list_after_binding_conflicts`.
* D8 `test_expired_quote_unpaid_is_refused_but_paid_one_completes`.
* D9 `test_spent_parcel_is_rejected`: a payment whose coin was already spent
  elsewhere (conflicting seal) -> 403 ("already spent/consumed"), nothing
  signed.
* D10 `test_home_unreachable_is_retryable`: with the payment's home witnesses
  stopped, `purchase` -> 503 retryable, wallet holds nothing; after restart the
  same request succeeds.
* D11 `test_witness_down_after_payment_resumes`: take payment, stop the witness,
  `purchase` -> 503 with state `paid`; restart the witness; retry -> same
  signatures, one charge.
* D12 `test_blinding_hides_serials`: the desk's recorded `blinded` values and the
  unblinded `(serial, sig)` pairs: for 100 purchases no stored value equals
  `FDH(serial)`; (sanity check that `r` is applied).
* D13 `test_starter_quota`: `starter.count` stamps per client key per window,
  then 403 with `retry_after`; a different client key has its own quota; quota
  survives desk restart; a simulated crash after commit loses allowance but
  never adds.
* D14 `test_quote_caps`: more than 8 open quotes per client or 10,000 total ->
  403; expired unpaid rows are pruned.
* D15 `test_oversized_payment_is_refused_cheaply`: a payment over the size or
  transition limit is refused before verification (measured by a counter on
  `Verifier.verify_parcel`).

**Wire (W)**
* W1 `test_desk_info_matches_witness`: `stamp_key`, `witness_pk`, `constellation`
  equal the witness's `/v0/info`.
* W2 `test_deskd_refuses_mismatched_advertisement`: witness advertises another
  price or no desk -> `deskd run` exits non-zero.
* W3 `test_deskd_refuses_changed_stamp_key`: swapping the witness's sidecar
  after the desk pinned the key -> exit non-zero.
* W4 `test_error_envelopes_and_status_codes`: each error case of 4.2-4.4 returns
  its documented HTTP status and `error` kind.
* W5 `test_rate_limit_applies_to_quote_and_purchase`.
* W6 `test_desk_lock_prevents_second_process`.
* W7 `test_portable_json_and_body_caps`.
* W8 `test_only_scoped_token_in_desk_process`: the desk's configured token fails
  on `/v0/freeze` of the witness (guards T6).

**Client (C)**
* C1 `test_payment_outputs_many_conserves_value_with_one_change`.
* C2 `test_stamp_orders_roundtrip_in_wallet_store`.
* C3 `test_old_wallet_without_stamp_orders_loads`.
* C4 `test_order_persisted_before_send`: kill after step 3's save; the wallet
  has serials and `r`.
* C5 `test_resume_after_lost_response_unblinds_without_repaying`: drop the
  purchase response; `--resume` obtains stamps; the wallet paid exactly once.
* C6 `test_invalid_signature_is_dropped_and_reported`: a desk returning a bad
  signature yields fewer stamps and an error entry.
* C7 `test_quote_over_max_price_is_refused_without_paying`.
* C8 `test_desk_substituting_stamp_key_is_detected`: signatures valid only under
  a different key are rejected because the key comes from the witness.
* C9 `test_cli_buy_stamps_pays_all_desks_in_one_transition`: a constellation of n
  desks yields one `tid` with n desk outputs; each desk accepts only its own ref
  and the wallet ends with `COUNT` stamps per witness.
* C10 `test_cli_buy_stamps_starter`.
* C11 `test_cli_witness_without_desk_is_skipped_and_reported`.
* C12 `test_cli_resume_flag`.

**End to end (E, X, P)**
* E1 `test_end_to_end_python`: constellation with `--stamps`, desks, a wallet
  that obtains the starter at its home, pays for stamps, and then pays Bob; Bob
  verifies and receives; the witness redeemed exactly the stamps used.
* E2 `test_free_riding_is_closed`: an unauthenticated client cannot obtain a
  stamp; a spend without a stamp is `missing or spent stamp`.
* E3 `test_failed_spend_burns_stamp_and_wallet_records_it`: documents T11.
* E4/E5: E1 and E2 against the Rust witness, and a mixed Rust+Python
  constellation.
* X1-X4 (`tests/integration/test_desk_crash.py`): SIGKILL the desk at each
  crash-matrix row (using a test hook env var `SIGIL_DESK_CRASH_AT`), restart,
  retry; assert the table's outcome and a single charge.
* P1 `test_preflight_flags_open_sell_stamp`: preflight against a witness with
  public `sell_stamp` (a stub server) fails; against the real daemon passes.

## 12. Open questions

1. **(Bootstrap, from the owner's example.)** "Homes that do not require stamps
   for payments to a desk address" cannot work because witnesses are blind to
   destinations (section 7). Chosen: starter allowance. If the owner prefers no
   free stamps at all, the only remaining route is payee- or sponsor-bought
   stamps carried in payment files (needs a payment-file extension).
2. **(Scoped token.)** The owner's text says "operator/admin-authenticated
   path". Passing the full admin token to the desk would let a desk compromise
   freeze the witness. Recommendation: the scoped `--stamp-token` of section 8.
3. **(Per-witness desks.)** n desks per constellation, n payments (one
   transition with n outputs). A constellation-wide desk is out of v1 (section 3).
4. **(Deep confirmation at the desk.)** `Wallet.receive(deep=True)` costs one
   STATUS round per consumed input in the ancestry; for long histories this is
   slow and could make the desk an amplification target. Recommendation: deep
   confirmation always on, bounded by the V1_SCOPE 5.1 limits; measure.
   **Measured (section 14.5):** a payment with 1 000 hops of history costs the desk
   62 ms to refuse and 121 ms of CPU to accept, against 2 ms and 7 ms at one hop;
   the amplification is about 1:1 per hop the attacker has to build.
5. **(Refunds.)** *Answered by section 15:* a paid, undeliverable purchase is refunded by the desk
   on request, exactly once, never together with its stamps. A dishonest or dead desk still keeps the money
   (15.4).
6. **(Price unit and denomination.)** Price is per stamp in one asset chosen by
   the operator; which asset a real deployment uses is a product and legal
   decision (RELEASE_GATES B4).
7. **(Signing cost and the desk's quote storage; found by the measurements of section 14.)**
   The witness signs a blinded value with plain `pow(m, d, n)` (4.6 ms Rust, 23 ms Python), 13 to 18
   times the cost of honouring a stamp; signing with the CRT would be about four times faster
   and needs the prime factors in the stamp sidecar. The desk saves its whole wallet on every quote,
   so a quote costs more the more quotes are open (about 272 B each); appending would not. Both are
   product changes outside the measurement task.

## 13. Implementation notes and deviations

What the code does where it differs from the text above, and where the design was
completed while implementing it.

* **C9, one payment for all desks: implemented as designed (was a deviation).** Until
  this change the buyer paid each desk with its own transition (n payments, n quorum
  rounds, n times the stamps at the payer's home, and n partial-failure states).
  Section 9 now describes the code: all quotes first, one transition per asset with one
  output per order, the intent and pledge saved before the seal, each desk shown the
  payment and verifying only its output. A one-desk constellation is the same code with
  n = 1. Acceptance test C9 is `tests/test_stamp_multidesk.py`,
  `OnePaymentTests.test_all_desks_are_paid_with_one_transition` (one `seal` round, one
  transaction, n outputs, the stamps redeem at their witnesses) and, against real
  processes, `tests/integration/test_stamp_desk.py`.
* **Payment after expiry (new rule, section 5).** The design said an unpaid quote is
  refused after `expires`. With one payment for many desks that strands the money of a
  late desk, so the desk now honours a payment until `expires + pay_grace`. The buyer's
  60 s margin (DESK-9) stays: it protects against desks of another build.
* **Exact amounts.** A desk accepts a payment of exactly the quoted amount (not "at
  least"): an overpayment is refused with `payment does not match the quote` and takes
  nothing, so money is never donated silently. The buyer builds exact outputs.
* **`refs`.** The buyer lists only the desk's own output in `refs` (the dossier carries
  the whole transition, with the other desks' outputs, because the validator needs it);
  the desk still ignores any other refs it is shown.
* **`--max-price`** caps what is paid to each desk in one run (a total over desks would
  need one number per constellation size). **`--top-up`** is new: `COUNT` becomes the
  number of stamps to hold per witness, which is how the desks left out of a purchase are
  bought afterwards without buying from the others again.
* **At most 100 orders per transition.** More (large `COUNT` over a small `max_batch`)
  become several payments; the validator allows 256 outputs.
* **Launcher and drill (tasks 13, 14).** `python -m testnet.up --stamps` starts a desk per
  stamped witness; `testnet.preflight` checks each desk; the `paid_stamps` drill runs
  the whole flow with real processes and its commands are the ones in
  docs/OPERATOR_TESTNET.md "Paid stamps". With stamps on two or more constellations the
  first is the unstamped payment home (a desk needs somewhere to be paid that does not
  need stamps itself); `--no-desks` keeps the older all-stamped flavour. Preflight
  asks each desk for a quote, which leaves an unpaid row (`--no-desk-quote` skips it).
* **Crash sweep and one open observation.** Section 9.1 and `tests/test_stamp_crash_sweep.py` cover every crash point
  of the buyer and of the desk (and a new desk crash point, `after_sign`); the sweep found no defect. One chaos run
  (`--tls --stamps --bonds`, seed 1) ended with a paid order unfinished after the faults stopped; it did not
  recur in 3 reruns and 15 earlier runs, nor in 28 runs on this head, and its cause is **not known** (docs/VERIFICATION.md section 4c). The chaos
  violation now records where an order stopped, so a recurrence can be read.
* **Not done.** A payment to a desk that is gone for good, or to a dishonest one, cannot be recovered
  (section 15.4); a refund from a live desk is implemented (section 15). The
  buyer does not prove to a desk when it sealed (no trusted time in a transition).
  Section 6, item 4 stands: the desks of one constellation learn that the same payer
  bought from each of them, and each other's price and amount.

## 14. Measured costs, the price, and whether the defaults hold

This section answers task 16 with numbers. **Every number is from one core of a shared 4-vCPU
sandbox that was 90% busy with other jobs** (docs/BENCHMARKS.md, top box): they are noisy lower
bounds on throughput and the CPU figures are within about 10% run to run, but none is a
target-hardware figure. **Every dollar figure also rests on assumptions about the outside world**,
listed in 14.7; the code prints them with every result
(`python3 bench/economics_report.py bench/results.json [--flag value ...]`, flags for every
assumption). Where this section says "measured" it means a number in `bench/results.json`.

### 14.1 What one stamp costs the witness and the attacker, by request class

Measured on the witness's own socket, one core, plain HTTP, replayed bodies
(BENCHMARKS "The reject path"). CPU is the witness's CPU per request. The dollar columns apply
the assumed prices of 14.7: $0.04 per vCPU-hour, $0.08 per GB the witness sends, $0.05 per GB
the attacker sends, $0.10 per GB-month of disk kept for 36 months, and a stamp price of 5 units
of an asset worth $0.01 (the price is the operator's choice; 5 and $0.01 are placeholders).

| Request class | Reply | Rust CPU | Python CPU | Witness cost per request | Attacker cost per request | Attacker / witness |
|---|---|---:|---:|---:|---:|---:|
| valid spend with a valid stamp | 200 | 352 µs | 1 260 µs | $1.1e-5 (99% is the 3.2 KB record kept) | $0.050 (price) | 4 400 |
| valid stamp, wrong home ("burn") | 403 | 248 µs | 660 µs | $3.8e-7 (the 100 B redeemed serial) | $0.050 | 130 000 |
| replayed stamp | 403 | 36 µs | 260 µs | $1.5e-8 | $7.1e-8 | 4.7 |
| forged stamp | 403 | 140 µs | 400 µs | $1.6e-8 | $7.1e-8 | 4.4 |
| no stamp | 403 | 32 µs | 260 µs | $1.5e-8 | $4.2e-8 | 2.8 |
| not JSON | 400 | 20 µs | 240 µs | $1.7e-8 | $3.5e-8 | 2.1 |
| over the rate limit | 429 | 20 µs | 240 µs | $1.6e-8 | $4.2e-8 | 2.6 |

What this says:

1. **The stamp does what it is for.** A request that carries a valid stamp costs the attacker
   the price, about 4 400 times what it costs the witness at the placeholder price. A "burn"
   (valid stamp, wrong home) is the same for the attacker and cheaper for the witness. The break-even
   price (14.3) is so far below any price an honest payer would tolerate that cost recovery is
   never the question; the price is a deterrent and a revenue decision.
2. **The stamp does not price a request that has no valid stamp.** Replays, forgeries, missing
   stamps, garbage and 429s cost the attacker only bandwidth, about 2 to 5 times what they cost the
   witness, and both are around 10^-8 dollars. These are not priced at all; the defence is
   throughput, not price. Over TLS the picture is the same, except that an unauthenticated handshake
   costs the Rust witness 708 µs of CPU, so a flood of connection attempts is **17 times** dearer per
   request than a flood on a kept-alive connection, and costs the client about the same
   (client-side cost is not in the table).
3. **How much one core absorbs.** From the CPU column, a Rust witness core can reject about
   28 000 replays, 31 000 unstamped requests, 50 000 garbage or 429 replies and 7 100 forged
   stamps per second (the load generator on this machine reached 10 000 to 16 000 per second, see
   BENCHMARKS). At the default limit of 20 requests per second per client, **filling one core
   takes about 1 400 clients sending unstamped or replayed requests, 2 500 sending garbage or
   hitting the limit, and 355 sending forged stamps** (the costliest unpaid class, because of an
   RSA verify). A valid-stamp flood costs the attacker the price and fills a core at 2 840 per
   second, or 142 clients at the limit. A Python witness core has one eighth of that headroom
   (1 260 µs per valid spend; 800 per second): **40 clients at the limit fill it**. The
   per-client rate limit is therefore a per-client protection, not an aggregate one; sizing the
   aggregate is a deployment question (14.7).
4. **Selling a stamp is the expensive operation**, 13 times honouring one on the Rust witness
   and 18 times on Python (plain `pow(m, d, n)` signing, no CRT: 4.6 ms and 23.2 ms). That is a
   finding, not a recommendation made here: signing with the CRT would cut it roughly in four
   and is a change to witness code; it is listed in the open questions.

### 14.2 Buyer cost

Per order of 64 stamps, in the harness (BENCHMARKS "Stamp desk"): the buyer blinds 64 values in
15 to 19 ms, unblinds and verifies them in 44 to 54 ms and pays in 5 to 8 ms, **about 1.2 ms
and 1.6 KB per stamp** (request 1.09 KB, reply 0.52 KB), and keeps a 566 B stamp. A payment needs
one stamp per witness of the home per input, so for one input the buyer spends about 5 ms of
CPU and 6 KB for a 4-witness home, about 9 ms and 11 KB for 7, and about 38 ms and 50 KB for 31.
The stamp price is paid on top. The first payment of a deep coin costs the buyer one extra payment
per desk (14.6).

### 14.3 Break-even price

The price at which the witness's marginal cost of one delivered stamp is covered:

| | Rust witness | Python witness |
|---|---:|---:|
| Signing the stamp (CPU) | $5.1e-8 | $2.6e-7 |
| The desk's CPU per stamp (64 per order) | $8.2e-9 | $9.8e-9 |
| Honouring it later: CPU, reply, and **keeping the record** | $1.14e-5 | $1.54e-5 |
| **Break-even per stamp** | **$1.15e-5** | **$1.56e-5** |
| In units of an asset worth $0.01 | 0.0011 | 0.0016 |
| Share of the honouring cost that is storage | 99.5% | 99.6% |

**CPU is a rounding error; permanent storage is the cost.** The 3.2 KB (Rust) and 4.3 KB
(Python) a spend leaves on disk, capitalised for the assumed 36 months, are the whole price.
This is sensitive to the retention assumption: with compaction (docs/COMPACTION.md) or a
shorter retention the break-even falls proportionally, and with the price of disk. Python's
extra 2.1 KB per stamped input is unexplained (BENCHMARKS, "Storage").

### 14.4 The starter allowance

Defaults: 3 stamps per client key per 24 hours per desk; the client key is the IPv4 address, the
IPv6 /64, or, behind `--trusted-proxy`, the address the trusted proxy saw in `X-Forwarded-For`.

Each free stamp costs the witness its break-even, $1.15e-5 (Rust) or $1.56e-5 (Python). With
N distinct client keys an attacker gets **3N free stamps a day** from each desk, at no cost
to himself beyond the requests:

| Distinct client keys | Free stamps / day (one desk) | Cost to the witness / day (Rust, Python) | Disk / day (Rust) | Signing CPU |
|---:|---:|---:|---:|---:|
| 1 000 | 3 000 | $0.03, $0.05 | 9.5 MB | 0.0002 core |
| 100 000 | 300 000 | $3.5, $4.7 | 0.9 GB | 0.016 core |
| 1 000 000 | 3 000 000 | $35, $47 | 9.5 GB | 0.16 core |
| 10 000 000 | 30 000 000 | $346, $469 | 95 GB | 1.6 cores |

* **IPv6 makes identities nearly free.** The key is a /64, and one /48 allocation has 65 536 of
  them (196 608 free stamps a day, $2.3 a day); a /32 has 4.3 billion. IPv4 addresses cost money,
  so the allowance is only as strong as the address space the attacker can reach; it is not a
  Sybil defence and is not meant to be.
* **The desk's own throughput is the ceiling, not the allowance.** A starter request costs the
  desk 21.6 ms (Rust witness) to 81 ms (Python witness), almost all of it the witness signing
  three stamps one after the other. One desk therefore hands out at most about 139 free stamps a
  second (12 million a day, about $140 and 38 GB of disk a day) against a Rust witness, or about
  37 a second (3.2 million a day) against a Python witness, however many addresses the attacker has.
* **Behind `--trusted-proxy`** the analysis is the same with the proxy-reported address as the key.
  Without it, a desk behind a reverse proxy sees the proxy's address for every client and gives
  the whole world 3 free stamps a day; with it set too widely a client can choose its own key and the
  allowance is unbounded (a network of every address is refused at start-up, which is the
  right guard). Both are misconfigurations to check in the deployment guide.
* **Verdict.** 3 per 24 hours is a bootstrap, not a quota worth defending: it admits a new user
  to their first few payments at a cost of a fraction of a cent, and an abuser is bounded by the desk's
  signing throughput and costs the witness about $1e-5 a stamp. Nothing measured says it is
  wrong; no default changed. An operator who sees it abused has `--starter-count 0`.

### 14.5 The desk's own exposure

* **Quotes and open quotes.** A quote costs 2 to 4 ms with few open quotes and **rises with the number
  open**, because each quote saves the whole wallet with an fsync: 4.6 ms at 1 000 open (Rust
  witness run), 11.5 ms at 2 000, and at the 10 000 cap tens of milliseconds
  (extrapolated; the wallet file grows 272 B per open quote, 2.7 MB at the cap). An attacker needs
  1 250 client keys (8 per key) to fill the cap, then each quote costs the desk tens of ms of
  disk work until the quotes expire (`quote_ttl` 900 s). That is a throttle on the desk, not a
  loss of money. It is **not** clearly a wrong default, so `MAX_OPEN_TOTAL` is left alone;
  appending one row instead of rewriting the wallet would remove the growth, and that is a code
  change for the desk's owner, not for this task.
* **A payment with a long history costs the desk to refuse.** A wrong amount is refused after
  `verify_parcel`: 2 ms at one hop, 62 ms at 1 000 hops (a 301 KB, 122-transition payment) on
  the Rust-witness desk, and the same history submitted again costs 58 ms again. Accepting it costs
  121 ms of CPU and 424 STATUS calls to the home. The attacker pays the cost of building the
  history (one real hop each), so the amplification is about 1:1 per hop, not a multiple; the
  per-client rate limit is what bounds it. The desk's limits (2 000 transitions, 16 MiB) are not
  reached by these figures.
* **Capacity.** Each payment at the home needs one stamp per witness per input, so a witness's
  desk must deliver **one stamp per payment per second of load** (not n): sold stamps per second
  equals payments per second for a given witness.

  | Payments per second at the home | Rust witness: signing CPU (share of a core) | Python witness |
  |---:|---:|---:|
  | 1 | 0.5% | 2.3% |
  | 10 | 4.6% | 23% |
  | 20 | 9.2% | 46% |
  | 40 | 18% | 93% |
  | 100 | 46% (of which honouring: 3.5%) | 232%: not possible, the daemon is one process |

  A Rust witness core sells about 217 stamps a second and honours about 2 800, so if every payment
  bought fresh stamps it would carry about 195 payments a second; a Python witness core about
  40. The desk delivers at most about 130 stamps a second to a Rust witness (27 to a Python
  one) because it sells them one request at a time; buyers who buy in advance in orders of 64 pay
  one desk round of 0.5 s (2.4 s against Python).

### 14.6 What the multi-desk payment changes

The buyer was measured **before** the change that makes `buy-stamps` quote every desk and pay
them all in **one multi-output transition** (section 13) instead of one payment per desk. The
figures were then taken with one desk, whose `orders` rows describe the same single payment the
new buyer makes. With several desks, the change moves: the buyer's payment cost (one `pay` of
5 to 8 ms per desk before, so about 20 ms for 4 desks and 160 ms for 31, becomes one payment
with an output per desk), the size and verification cost of the payment each desk receives (the
transition now has an output per desk) and the deep-confirmation STATUS calls per payment. It does
**not** change any witness figure (14.1, 14.3, 14.4) or the desk's signing time, which dominates an
order. None of these was re-measured after the change.

### 14.7 Verdict, and what is an assumption

**Do the defaults hold?**

* **Price.** There is no default price; the toy 5 units in this section and 0.02 in
  docs/ECONOMICS.md are placeholders. By these measurements any price above about 0.002
  units of a $0.01 asset covers the witness's cost; the choice is a trade between deterrent
  and the cost to an honest payer, who pays one price per witness per input (4 times the price
  for a 4-witness home, 31 times for 31). **No change.**
* **Starter allowance of 3 per client per 24 h per desk.** It holds as a bootstrap and is bounded by
  the desk's own signing throughput; it is Sybil-cheap over IPv6 and cheap everywhere to the extent
  that addresses are. At about $1e-5 per stamp it is not worth tightening. **No change.**
* **Rate limit of 20 requests per second per client (burst 100).** It holds per client; one core absorbs
  about 1 400 to 2 500 such clients of unpaid traffic and 355 of forged stamps (Rust), 40 clients of
  valid spends on a Python witness. It is off on loopback by design. **No change**, and operators of
  Python witnesses should read BENCHMARKS before exposing one. The risk that matters for the
  desk is the open-quote rewrite above.
* **Nothing measured showed a default clearly wrong**, so none was changed.

**Assumptions about the outside world** (none is measured here; each is a flag of
`bench/economics_report.py`): the price of a vCPU-hour ($0.04), of egress ($0.08 per GB), of the
attacker's bandwidth ($0.05 per GB), of disk ($0.10 per GB-month) and how long a record is kept
(36 months, which sets the break-even); what one unit of the price's asset is worth ($0.01) and the
price itself (5); that 3 free stamps per client key per day is what the operator configures; that
attackers can obtain address space at the rate of 14.4; and that the hardware is a core like the
sandbox's. **Measured on this machine only:** CPU per request, bytes per request and per stamp,
signing times, durable bytes per input, orders, desk and buyer times.

**Not measured:** target hardware; real networks; concurrent buyers against one desk; a desk
with 10 000 open quotes; a witness under a mix of honest and attack traffic at once.

## 15. Signed advertisements and refunds

Two residuals of the first implementation, closed as far as the design allows. Both are code in `sigil/advert.py`,
`sigil/desk.py` and `sigil/stampdesk_client.py`; the wire is in docs/WIRE.md "Stamp desk".

### 15.1 The witness signs the advertisement

**The gap.** A buyer learns the desk's URL, key, price and batch size and the witness's stamp key from `GET /v0/info`.
Over https that is as authentic as the witness's certificate; over plain http a path attacker could replace
the advertisement and be paid for stamps that never come (T9).

**The authority.** The *witness key*: the charter names it, a buyer already trusts it for votes, and the desk and
the witness are one operator (T5), so nothing new is trusted and no charter change is needed (a charter-listed
desk key would have needed a charter format change; a directory-listed key would have moved the trust to a file
the buyer must obtain out of band). `info.desk_auth = {issued, expires, sig}` is the witness's Ed25519 signature,
domain `desk-advert`, over `{witness, constellation, version, stamps, desk, issued, expires}`. It covers the
**stamp public key** too, which was just as swappable. Both witnesses (Python, Rust) sign afresh on every `/v0/info`
(one signature, a few tens of microseconds); `tests/vectors.json` pins the signed bytes for both.

**Buyer rules** (`Buyer.advert_problem`):

* the witness must say it is a member of the constellation **the stamps are bought for**, with a key that
  constellation's current charter names (below, "Which charter");
* a `desk_auth` that is present must verify under the witness's key against exactly the advertisement and stamp key
  in the same reply, and `issued - 120 s <= now < expires` with `expires - issued <= 3600 s` (the witness signs 300 s). A bad signature is **never** excused, so a
  forged or replayed advertisement cannot be downgraded to "unsigned"; a `desk_auth` of any other shape is a bad one;
* the signature is read afresh at every run (`RemoteWitness.refresh_desk`): a cached one would expire;
* an advertisement with no `desk_auth` (a witness from before this change) is taken **only** over https, on loopback,
  or with `--allow-unsigned-desk`. On plain http from a non-loopback address a path attacker could just strip the
  signature, so it is refused with a message that names the remedies;
* the checks are per witness: one witness's bad advertisement skips that witness (an error with `paid: false`) and the
  others are bought from as usual; one witness's advertisement shown as another's fails (the signature names the witness).

**Which charter (fixed).** The membership rule used to be applied to the constellation the *witness named*, not to
the one asked for. A wallet learns charters from every dossier it verifies, so whoever could answer at a member's
address (a path attacker over plain http) and had shown the wallet a charter of a constellation of their own could
answer with their own witness: signature genuine, membership genuine, and the payment or the starter request went
to their desk. The rule now names the constellation asked for. No wire change; desks and witnesses are unaffected.
Tests: `tests/test_desk_constellation.py`; mutant `advert4_desk_of_the_constellation_the_witness_names`.

**Unsigned desks: a warning, and `--require-signed-desk`.** Where an unsigned advertisement is still taken (https,
loopback, `--allow-unsigned-desk`), `buy-stamps` and `refund-stamps` now say so: `warning:` on stderr and
`desk_warnings` in the result. `--require-signed-desk` (off by default) asks nothing of such a desk, wherever it is.

**Not downgrade-proof by a ratchet.** The wallet keeps no memory of "this witness used to sign". It does not need it
on the rule above, because the only unsigned adverts it ever takes are ones no network attacker can have written
(https, loopback) or ones the operator accepted by flag. A buyer using `--allow-unsigned-desk` is as exposed as before.

**What a replay can still do, and the challenge.** An attacker who captured an advertisement can show it for at most
300 s. It matters only if the desk changed in that time (a stolen desk key rotated), and then a payment can go to the old
desk. `GET /v0/info?nonce=N` now has the witness sign the buyer's nonce with the advertisement (`desk_fresh`, WIRE.md);
a buyer about to pay sends one. An older witness does not answer, and an attacker who strips the answer would look
exactly like one, so the witness says that it answers **inside what it signs**: its validity is 299 s instead of 300
(`FRESH_ADVERT_TTL`; `desk_auth` keeps its three keys, so older buyers, who check them exactly, see only a second less).
A buyer refuses silence from a witness that says so (also on a first purchase, and on a resumed run that still has a
quote to pay), or that has answered before (`--allow-stale-desk` overrides after a rollback), and from anyone with
`--require-fresh-desk`. The mark cannot be stripped or added without breaking the signature. **Residual:** an
advertisement captured before the witness was upgraded is still accepted for its 300 s, and a witness from before the
mark is bought from on its signature alone. That window is measured on the buyer's clock and does not grow: a buyer
whose clock runs `d` seconds slow sees it end `d` later, and one more than 120 s slow refuses every fresh advertisement
as dated in the future, so it is at most 420 s of real time. A buyer that has already seen this witness answer a nonce
refuses the capture at once. A proxy in front of a witness that drops the query string now makes
purchases fail until it is fixed. A second signature field in `desk_auth` was rejected (older buyers refuse an unknown
key), as was a new top-level key (it can simply be removed).

**What it does not do.** The witness's own key signs, so a dishonest operator can advertise a dishonest desk (T5: in
scope trust). The quote does not bind the blinded values: an on-path attacker on plain http *between buyer and desk*
can front-run a purchase of a buyer from before 15.5 (use https). The chaos harness and any tool that reads `/v0/info` are unaffected:
`desk_auth` is a new key.

Tests: `tests/test_desk_advert.py` (a man in the middle proxy that rewrites `/v0/info`: swapped desk, swapped stamp key,
lengthened validity, a stranger's signature, another witness's advertisement, malformed `desk_auth`, a witness the charter
does not name, an expired replay, a future date, an over-long validity, stripped signatures); the four-witness mixed
Rust and Python flow of `tests/integration/test_stamp_desk.py` (the Python buyer verifies the Rust signature); the mutants
`advert1`..`advert3` of `tests/mutants.py`.

### 15.2 Refunds

**What was guaranteed already.** A purchase is idempotent on the buyer's `purchase_id` and survives a kill of the desk
at every crash point (`tests/test_stamp_crash_sweep.py`, section 9.1): `paid` is resumable to `delivered`, signatures are
deterministic so a re-delivery returns the same ones, and nothing is charged twice. What it did not give is a way out when
the desk **cannot or will not** deliver (the witness is gone for good, the signing key is retired, the payment was shown
after `expires + pay_grace`).

**Design.** `POST /v0/desk/refund {purchase_id, blinded, address, payment?}`; the desk answers with a payment
`{purchase_id, refund: {dossier, refs}}` of the same amount to `address` (a fresh one-time address of the payer's at a
constellation the desk trusts). The state machine gains `refunding` and `refunded` (database schema 2):

* Only a purchase **the desk holds the payment of and has not delivered** is refunded: `paid`, or a `quoted` one whose
  `payment` the payer shows (the late payment, which is taken into custody exactly like any payment, only without the
  expiry check, and then returned). A `delivered` purchase is refused (the signatures are re-sent by repeating the
  purchase); an unpaid one has nothing to refund.
* **One payment, stamps or money, never both.** Binding the refund address (`paid` to `refunding`) is one durable
  transaction, and from then on `purchase` refuses (`refunded`): nothing is signed after it. The reverse holds too:
  `delivered` never refunds. In `paid` no signature has left the desk (it commits `delivered` before it replies, and a
  crash after signing, `after_sign`, discards the signatures), so the payer holds nothing yet to double-claim with.
* **Who may ask.** The requester must present the `blinded` list the purchase is bound to (a bearer fact of the buyer; an
  attacker on plain http can read it, which is why the payment also commits to a refund key, section 15.6). The first address bound is the
  only one the refund ever goes to; the same request repeated returns the same payment, another address is `conflict`.
* **Crash safety.** The refund is an ordinary payment of the desk wallet, written ahead: its record (in
  `wallet.stamp_orders["refund:<purchase_id>"]`, so it commits with the wallet's pledge) is saved before any witness sees
  the transition; `recover()` at start finishes every `refunding` row without the payer; an interrupted seal is resumed
  by the same status check the buyer uses (`reseal`, settled, or dead and redone). `REFUND_CRASH_POINTS` are swept in
  `tests/test_desk_refund.py`: a crash at each leaves the payer paid back exactly once and the purchase unable to sign.
* **Stamp blindness.** Nothing new reaches the desk: the refund request carries the blinded values the purchase already
  carried and an address; the desk learns no serial. The refund payment is a coin the desk spends, so the payer's
  linkability to the desk (section 6) is unchanged.
* **The buyer.** `sigil.cli refund-stamps CID [--purchase-id ID]` (`stampdesk_client.refund_stamps`) refunds every
  paid, undelivered order. The refund address is recorded in the order before the request leaves, so a lost reply is
  repeated with the same address; the refund is deep-confirmed like any payment; the order ends `done` with `refunded: true`.
  A later `buy-stamps --top-up` buys what is missing.
* **Where the refund address lives.** `refund-stamps CID [--purchase-id ID] [--change-home CID2]`. The desk refuses (HTTP 400,
  not retryable) a refund address at a constellation it does not trust, so a buyer whose wallet home is not one could never
  be refunded. The buyer takes the desk's trusted set from its advertisement (`/v0/info` `trusted`, checked as for a purchase)
  and picks the home of the new address: `--change-home` if given; else the wallet's home when the desk trusts it; else the
  home the order was paid at; else the first (sorted) constellation the desk trusts. Every candidate must also be trusted by
  the wallet's own policy, or it could not take the refund. With no acceptable home (or an explicit `--change-home` that is
  not one) the order is refused locally, **before anything is sent or recorded**. The first address bound is still the only
  one the refund ever goes to (a different address is `conflict`, 409): the buyer keeps a recorded address after any
  answer but a 400, which the desk gives while validating, before it binds anything, so after a 400 the recorded address
  was never bound and is forgotten, and a retry (with another `--change-home`) is not stuck with it. Choosing the home gives
  a third party nothing: a refund request must carry the purchase's blinded list, which only the buyer holds
  (`tests/redteam/test_desk_redteam.py` `Desk11RefundRedirect`; `tests/test_desk_refund.py` `RefundHome`).

### 15.3 A non-delivery proof

A verifiable proof that a desk *did not deliver* is **not possible** and is not built: non-delivery is a negative, and a desk
that is silent produces nothing to check. What the payer does hold is the converse, the desk-signed quote (the desk quoted
this price for this address, section 4.2) and the sealed payment to that address (the witnesses of the payment's home
attest it), which together prove *that the desk was paid*. That is evidence for an operator, a reputation system or a
court, not something the protocol can act on.

**Attribution (built).** `sigil.cli export-desk-evidence` writes that evidence as one file a third party can check
(`verify-desk-evidence`, `sigil/desk_evidence.py`, format in WIRE.md): signed quote, sealed payment, the blinded values the
payment's memo commits to, and the witness's signed advertisement (kept with each order from its quote on). A signed
receipt before payment was considered and not added: the quote is already the desk's signature on count, price, address and
deadline, given before anything is paid, and the values owed are fixed by the payer's memo, which the desk has no say in.
What the file proves is an obligation, never its breach. The desk answers it by publishing blind signatures on the listed
values, which anyone can check and only the payer can use; an operator or a market that demands them and gets none has
what it needs to stop trusting the desk. Limits: an order already delivered or refunded is not exported (the wallet drops
the quote); a payment from a buyer before the memo has `commits_to_blinded: false`; the quote does not sign `pay_grace`, so
a payment sealed after `expires` is reported as such and left to the reader.

### 15.4 What a dishonest desk can still do

* Take the payment and never answer, refuse the refund, or answer the refund with an error forever: the money is gone. Nothing
  in the protocol can make a desk pay (the coin is locked to a key only the desk holds), only make an honest one able to.
* Deliver stamps that do not verify (the buyer sees this and keeps the order, and can ask for a refund), or deliver and
  deny it (the signatures come back identical if the buyer repeats the purchase).
* Delete a purchase row (retention: delivered rows after 30 days, refunded rows after 30 days) and then say "unknown
  purchase": a buyer that comes back after the retention without stamps or refund loses the money. The buyer cannot
  prove it was owed.
* Refund to its own address if asked the first time with the wrong address: the address is the payer's choice. It is
  signed by the key the payment commits to (15.6), so only the payer can name it; a payment from a buyer before that
  commitment is still refunded to whatever address whoever knows `purchase_id` and the blinded list names first.
* A payment to a quote the desk has forgotten (unpaid quotes are forgotten after 24 h; the key goes with the row) is lost.
* A desk that is down for longer than the buyer's patience, then restarts: it recovers every purchase and every bound
  refund from its files (sections 5 and 9.1).

### 15.5 The payment commits to the blinded values (front-running)

**The gap.** The quote did not bind the blinded values (threat model: "front-run"): whoever saw the purchase
on an unauthenticated wire could send the same payment to the desk first with blinded values of their own, and be sold
the stamps the buyer paid for; the buyer's own purchase then got `conflict`.

**Fix (additive).** The buyer puts a **memo** in the payment transition: `desk-orders:` + `digest("desk-orders",
commitments)`, where `commitments` lists, in output order, `digest("desk-blinded", blinded)` of every order the
transition pays (the same value the desk binds, section 5). A purchase sends `commitments` next to `blinded`. The desk
checks, before it binds anything, that the memo equals the digest of `commitments` and that `commitments[i]` is this
order's own, `i` being the output it was shown. Anyone replaying the payment with other blinded values fails one of the two,
and the memo cannot be changed without changing the transition's id, which the witnesses sealed. The refund request carries
the same field (a late payment is taken through the same check). The commitments are hashes of blinded values (uniformly
random-looking numbers): each desk learns the other orders' hashes and their count, and it already learned that the
same payer bought from them (section 6).

**Downgrade.** A payment with no such memo (a buyer from before this change) is accepted as it always was, so it stays
front-runnable on plain http. A desk cannot require the memo without refusing those buyers; there is no `--require` switch
yet. A buyer of this version always sets it.

**What is safe by default for buyers.** The reference buyer requires a signed advertisement unless it arrived over https or
from loopback; `--allow-unsigned-desk` removes that and prints a warning each time. What no default of a new buyer can
change: a buyer from before signed adverts believes any advertisement on plain http (upgrade it, or use https), and a
buyer from before the memo is front-runnable as above. **Residual for every buyer:** the desk's own URL may be plain
`http://` (the desk needs `--insecure-http` to listen that way off loopback). Then someone on the path can read the
purchase (and, by replaying it first, make the desk deliver, which gives them nothing usable and the payer the same
signatures on repeating it), or take a starter allowance (15.7). A refund cannot be
redirected (15.6). https still protects privacy and availability. Over https the desk and buyer channel is authentic and the attack needs
the wire. Tests: `tests/test_desk_commit.py` (every variant of the attacker's request is refused, the buyer's goes
through; mutant `commit1`).

### 15.6 The payment commits to a refund key

**The gap.** A refund request named its address and nothing signed it; the first address bound wins. Someone on a
plain-http path could rewrite the payer's request, or send their own first, and be paid the refund.

**What the payment already commits to.** The memo seals a list of digests, one per order (15.5). Two things could be
added to it: the refund *address*, or a refund *key*. The address would have to be chosen before paying, and could
then not be changed, although the desk may refuse its home (`--change-home`, 15.2). So the buyer commits to a fresh
key per order and chooses the address when it asks for the refund, signing `{desk, purchase_id, blinded digest,
address}` with that key (WIRE.md "Payment commits to the refund key"). The key is kept in the wallet's key file and
dropped when the order is finished.

**Desk.** It reads the commitment from the sealed memo (of the payment it holds; for a late payment, of the payment
shown, before taking it; the transaction ID is the hash of the body, so the memo cannot be edited out). No new state
and no database change: an older desk rolled back onto the same database simply does not check.

| Buyer | Desk | Refund |
|---|---|---|
| new | new | only on the committed key's signature |
| new | older | as before (the desk ignores the extra list entries and the two new request fields) |
| older, memo with blinded digests only | new | as before: unsigned (the attack above remains for this payment) |
| older, no memo | new | as before |

**Replay.** A captured signed request only returns the same payment to the same address (the address is bound once);
with any other address it needs a new signature. It names the desk and the purchase, so it is good for no other.

**A forged answer** can still mislead the buyer (plain http): a 400 makes it forget the address it recorded, although
the desk may have bound it. The buyer now keeps such addresses (`refund_earlier`) and asks for them again when the
desk says it is refunding to another one.

**Ending the old behaviour (`deskd run --require-refund-key`, off by default).** While it is off, a buyer from before
the refund key is refunded as before, so whoever knows `purchase_id` and the blinded list can still name the address of
*that* buyer's refund first, whatever the desk's version. An operator who has waited long enough turns it on: the desk
then refuses to refund a payment whose commitments hold no refund key (no memo, or blinded digests only), and does not
take a late one into its wallet. Such a payment still buys its stamps: repeating `purchase` delivers. The cost is real
and falls on the old buyer: if the desk cannot deliver either, it keeps money that upgrading cannot recover (the
commitment was not made when the payment was sealed, and a payment the desk never took stays locked to the desk's
one-time key). Restarting without the flag restores the old refunds, for as long as the desk still holds the quote.

| Buyer | Desk without the flag | Desk with `--require-refund-key` |
|---|---|---|
| new | refund on the committed key's signature | the same |
| older (no refund key in the memo) | refunded as before (unsigned) | purchase delivers; refund refused |

Tests: `tests/redteam/test_desk_refund_auth.py` (rewritten address, a thief's request first, a late payment shown by a
thief, swapped blinded values, replays, another order's signature, old buyers with and without the flag, a forged 400),
`tests/integration/test_deskd.py` (the flag reaches the desk).

### 15.7 The starter allowance over plain http

**The gap.** A starter request is `{blinded}` and nothing else. The desk knows the sender only by network address (no
payment, no key), so whoever is on a plain-http path can replace the blinded values and receive the stamps, and the
victim's allowance for the window is spent.

**No desk-side or protocol fix exists for it.** What the attacker sends is exactly what a buyer sends, from the same
address. A buyer's key and signature over the values changes nothing: the desk has never heard of the key, and the
attacker signs their own values with their own key. Encrypting to the desk's key (which the advertisement
authenticates) hides the victim's request but does not let the desk tell it from the attacker's own. Binding the reply
to the request protects a request the attacker did not write, and they wrote the one that was served. Not counting a
request whose signatures the sender reports as bad would give everyone an unlimited allowance. The pinning test is
`tests/redteam/test_desk_redteam.py` (`Desk8StarterSwap`).

**What is done: the buyer does not ask.** `python -m sigil.deskd` already refuses to listen in plain http off loopback
unless `--insecure-http` says that TLS terminates in front of it, so a plain-http desk URL that names another machine
is not a deployment the desk supports. The buyer now holds itself to the same rule for the one request that nothing
else protects: `buy-stamps --starter` sends nothing to a desk whose URL is `http://` with a host that is not loopback,
and says so (`paid: false`), unless `--allow-insecure-starter`. The URL is the advertised one, which the witness
signs (15.1), so it cannot be turned from https into http on the way. Paid purchases and refunds are not affected:
they are bound to the payment (15.5, 15.6).

**What it does not prevent.** An attacker on the path between buyer and desk can open their own connection from the
buyer's address, over http or https, and spend that address's allowance: the desk's limit is per address, not per
person. So can anyone who shares the address (a NAT, a proxy the desk does not know as `--trusted-proxy`). A plain
hop between a TLS terminator and the desk is the operator's to protect. With the flag, the swap is as before. The
attacker gains at most `starter.count` stamps per window and no money.

| Buyer | Desk URL | Starter |
|---|---|---|
| new | https, or http on loopback | as before |
| new | http to another host | not asked for; `--allow-insecure-starter` asks as before |
| older | any | as before |

No wire change and no desk change: every desk version behaves the same towards both. A starter asked over plain
http by choice is also reported in `desk_warnings`.

**Could the charter authenticate the starter desk?** It already does, as far as it can. The desk's URL, key and price
are signed by a witness key that the charter of the constellation asked for names (15.1), so the *advertisement*
cannot be swapped. What is swapped here is the *request*, on the connection from the buyer to that genuine desk, and
no statement about who the desk is changes that:

* a desk key listed in the charter, or vouched for by a quorum of members, says the same thing the witness signature
  says (the desk and its witness are one operator, T5). A quorum would add protection only against the one member,
  who can already refuse or sell nothing; it would cost a charter format change, or a new round among members on every
  desk key change;
* a reply signed by the desk would be a genuine signature over the values the desk was sent, the attacker's. The buyer
  could tell that its values were not signed, which it can already (the signatures do not verify), after the
  allowance is spent;
* what would work is a channel to the desk that the path cannot write to. https to the advertised URL is that channel,
  and the advertisement fixes which URL it is.

So there is no addition to the wire here: use https, or leave the default refusal in place.

## 16. Stamps spent while a wallet recovers pending payments

A witness that requires stamps redeems the stamp a request carries when it arrives, before it looks at anything else, and
whatever it then answers (`Witness.spend`). A wallet's recovery pass (`Wallet.release_expired_pledges`: re-seal of pending
transitions, `top_up_seals`) asks every member of a pending payment's home again, a stamp each. With many pending payments and a
member that does not answer, every request is a stamp gone for nothing, and once the pool is empty recovery stalls with no
sign. Three changes (`Wallet`, `_StampLedger`; no wire change, no change in what a witness accepts):

* **Backoff.** In a pass, a member that did not answer is not asked (so no stamp is spent on it) for the next 1, 2, 4, ... at most
  8 requests of that pass; any answer, even a refusal, resets it. The backoff ends with the pass: the next pass asks again.
* **A stamp that provably never left is kept.** If the request failed with `ConnectionRefusedError` (the TCP connect was refused:
  no byte of the request went anywhere) the stamp goes back to the pool. Timeouts, resets and malformed replies might have
  arrived and are treated as spent. *Soundness:* the witness decides, not the client. It redeems a serial once and refuses it for
  ever after (`StampMint.redeem`), so a client that "returns" a stamp the witness did redeem gets `missing or spent stamp` on
  its next use and gains nothing; a client keeping a stamp the witness never saw has simply not used it. Reuse cannot let a
  client use one stamp twice at an honest witness. Not done: reuse after a timeout (the stamp may have been redeemed; the retry
  would burn another request for nothing) and a proxy's refusal (HTTP 502/503, which says nothing about whether the witness saw it).
* **A low or empty pool is reported.** `Wallet.stamp_alerts` (witness key to `{state: low|exhausted, left, message}`) is set when a
  spend leaves at most 3 stamps (in a recovery pass) or a request must go out with none to a witness that requires one. Every CLI
  command that loaded a wallet prints it on stderr as `warning: ...` and adds `stamp_warnings` (a list of those objects) to its
  JSON result. An alert goes away when the pool is refilled (`buy-stamps`). Memory only.

Tests: `tests/test_recovery_stamps.py`, `tests/test_cli.py` (`test_a_stamp_pool_that_ran_low_is_reported_to_the_caller`).

## 17. Not paying twice for a vote, and repairing without stamps

Re-sealing and repair used to send a paid SPEND to every member, those that had voted included. The wallet now asks a
stamped member STATUS before paying for a transition it has sent before, asks a short seal's repair only of the members
whose votes the seal lacks, and sends nothing to a member that does not answer STATUS (`request_seal`, `top_up_seals`).
The alternative, a witness that answers a held binding without a stamp, was not taken: STATUS already publishes the vote,
so it would add a second free path for nothing.

A payee with no stamps could not repair a short seal at all, the late bind being a SPEND. A stamped witness now admits that
one request unstamped (SPEC §5.1 step 4b): a full-quorum seal shows the home was paid for the transition. **Abuse.**

| Attempt | Cost to the attacker | Cost to the witness | Bound |
|---|---|---|---|
| no seal, short, padded, foreign, another transition | a request | structural checks, no signature | the daemon's rate limit |
| right shape, forged signatures | a request | `votes − q + 1` verifications (1 for a seal of exactly a quorum; more only with genuine votes of faulty members in front) | per client: 4 refused, then one a minute; 32 checks/s in all (burst 256), the last 64 kept for clients with no refusal in the last hour |
| genuine seal, bad authorisation | a quorum's stamps, once | the seal and ≤ 64 signatures | the same budgets; never the budget for binding |
| the same refused request again, from anywhere | a request | one hash | remembered (the last 4096); no token taken |
| replaying a real seal (anyone with the dossier and unlocks) | a dossier | one binding and one disk write | once per member; only the sealed transition; 4/s in all (burst 32) |
| replaying it at a bound member | a request | structure and a lookup | never served |
| exhausting the reserve | about 32 new addresses (never refused) a second, continuously (before: 8) | at most 32 failed checks a second | delays stampless repairs only; a stamp still works |

**Two shared budgets.** Until this change one budget (4/s) served both forgeries and genuine seals, so 240 addresses of
forgeries, each within its own limits, kept every honest stampless repair out. A forgery now costs one failed signature
check and is charged to a budget of its own; the 4/s are drawn on only by requests whose seal a quorum really signed and
whose authorisation holds. The seal is checked before the authorisation, which the sender sizes (a lock of up to 64 keys).

**Fairness.** Each client has a budget for verifications that end refused (`STAMPLESS_FAIL_RATE`, `STAMPLESS_FAIL_BURST`:
4, then one a minute), taken before the shared one and given back when the request succeeds or when the shared one has
nothing for it, so an honest client is not charged for an attack on others. Failed evidence is remembered by digest.

**Good standing and the reserve.** A client that has had a request refused after the work was done (one token, refilled
once an hour: `STAMPLESS_STANDING_RATE`) is served from the budget for checks only while that leaves at least 64
tokens in it (`STAMPLESS_CHECK_RESERVE`). A client with no refusal to its name may use those too. So addresses that
keep sending, however many, can take all of the refill except what the others need. The daemon without a rate limit
names no client and is unchanged. The verification rate is bounded as before (32/s, burst 256): the rule only takes
away, from clients that have been refused.

**Measured on a fake clock** (the budgets and verification code of one member; n = 4, q = 3; each steady address sends
a forged seal every 2 s, each "new" address four in the second it appears, at random moments; an honest repair at a
random moment of each 2 s; 300 s after 240 s of flood; "admitted": it passed the budgets; "with a refusal": the same
for an honest client that had one refusal in the last hour):

| Flood | Before: checks/s | admitted | with a refusal | After: checks/s | admitted | with a refusal |
|---|---:|---:|---:|---:|---:|---:|
| 8 addresses | 0.1 | 100% | 100% | 0.1 | 100% | 100% |
| 60 addresses | 1 | 100% | 100% | 1 | 100% | 100% |
| 240 addresses | 4 | 100% | 100% | 4 | 100% | 99% |
| 1000 addresses | 17 | 100% | 100% | 16 | 100% | 2% |
| 2400 addresses | 32 | 3% | 5% | 16 | 100% | 1% |
| 1 new address/s | 4 | 100% | 100% | 4 | 100% | 100% |
| 4 new addresses/s | 16 | 100% | 100% | 16 | 100% | 100% |
| 8 new addresses/s | 32 | 100% | 100% | 24 | 100% | 74% |
| 10 new addresses/s | 32 | 77% | 77% | 26 | 100% | 57% |
| 14 new addresses/s | 32 | 60% | 61% | 30 | 100% | 42% |
| 20 new addresses/s | 32 | 34% | 29% | 32 | 34% | 29% |
| 40 new addresses/s | 32 | 20% | 17% | 32 | 20% | 17% |

"Checks/s" counts the flood's signature verifications. The last two rows of "new" addresses are past the refill:
this model hands the tokens out in order of arrival, and there the reserve is empty.

**Measured on the daemons** (`bench/stampless_delay.py`: four stamped daemons of one implementation on loopback behind
a trusted proxy, the flood and the honest client on the same machine, 4 cores shared with other work; how long until
an honest repair that retries every 2 s is taken; 8 repairs each, patience 30 s; one run, so read it as an order of
magnitude):

Mean / worst wait in seconds; "(k of 8)" where the rest were still refused after 30 s.

| Flood (requests offered a second) | Python before | Python after | Rust before | Rust after |
|---|---|---|---|---|
| 240 addresses, steady (60) | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 |
| 2400 addresses, steady (60) | 9 / 16 | 0 / 0 | 12 / 28 | 0 / 0 |
| 9600 addresses, steady (200) | 9 / 20 | not measured | 21 / 30+ (5 of 8) | not measured |
| 10 new addresses/s (40) | 6 / 18 | 0 / 0 | 4 / 10 | 0 / 0 |
| 20 new addresses/s (80) | 7 / 20 | 0 / 0 | 12 / 30+ (6 of 8) | 0 / 0 |
| 40 new addresses/s (160) | 11 / 28 | 13 / 30+ (7 of 8) | 24 / 30+ (4 of 8) | 13 / 30+ (6 of 8) |

**The price, stated.** An honest client that had a refusal in the last hour (a mirror-ack hiccup at this member, or a
neighbour behind the same NAT sending rubbish) is now treated like the flood: above, 1000 addresses keep it out, where
before they did not (2400 kept everybody out either way). It can still repair with a stamp. In return, clients with no
refusal are no longer affected by any number of addresses that keep sending, and it takes four times the rate of new
addresses to delay them. When a flood begins, its addresses count as new until each has been refused once, which for A
addresses takes about A/32 s at least.

**Residual.** 32 new addresses (or IPv6 /64s) a second, continuously (115,200 an hour), or more than 65,536 addresses in
rotation (the limiters forget the least recently seen, standing included), still delay stampless repairs. The budget
for binding can still be used up, but only with genuine seals this member has not bound: one per binding, each costing
stamps at a quorum of members (or a faulty quorum), or with one such seal whose binding this member refuses for a reason
of its own state (no mirror acks, a time condition), 4 then one a minute per address. A larger constellation makes a
failed check dearer when faulty members' genuine votes are put first (at most about 2n/3 verifications). Clients behind
one NAT share a budget and a standing, spent only by refused requests. A daemon without a rate limit (loopback, or
`--rate-limit 0`) names no client and has only the shared budgets and the memory: 32 forgeries a second use up the checks.
A member cannot prefer repairs of transitions it "already knows about": it never saw this one, which is why it is asked;
and an authorisation proves nothing against a flood, since anyone can sign one for a lock of their own.

The stamps were not bought automatically by the wallet instead: that spends a user's money unasked, and fails for exactly
the payee who has none yet (no coin where the desk is paid, desk down).

