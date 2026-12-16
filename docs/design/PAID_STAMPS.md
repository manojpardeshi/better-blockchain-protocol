# Design: paid stamps (the stamp desk)

Status: implemented (tasks 1 to 15; task 16, measurement, is not done). Section 1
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
| T4 | Desk takes payment and does not deliver | n/a | Not preventable by protocol. Mitigations: purchase is idempotent and resumable (section 5); quote is signed by the desk key, so the payer holds signed evidence that the desk quoted a price for that address; reputation and the operator's accountability. A refund is a manual payment from the desk wallet. |
| T5 | Desk and witness collude | n/a | They are the same operator, so this is **in-scope trust**: the operator can already refuse service or log everything the witness sees. The design keeps the witness blind to value; the desk (not the witness) sees payments. See linkability, section 6. |
| T6 | Desk compromise: signs unlimited stamps | n/a | The desk holds only a token scoped to `sell_stamp` (section 8, "scoped token"), not the full admin token, which also authorises irreversible FREEZE/ADOPT. A stolen desk token still yields free stamps; it cannot rotate or freeze the witness. |
| T7 | Payer pays, then the coin turns out unspent-elsewhere / forged history | n/a | Desk uses ordinary holder-side validation (`Wallet.receive`), including the "unspent" STATUS quorum check, and deep confirmation (section 5, step 4). The parcel is locked to a fresh desk key, so after receipt the payer cannot spend it. |
| T8 | Resource exhaustion of the desk (huge dossiers, many quotes, replays) | n/a | Body cap, dossier limits (V1_SCOPE 5.1), quote cap per client and in total, rate limit per client (`ratelimit.RateLimiter`), starter quota per client. |
| T9 | Lying advertisement: fake desk URL or price | n/a | The desk URL comes from `/v0/info` of the witness. The client takes the stamp **public key from the witness**, never from the desk, and verifies each unblinded stamp against it (`stamps.verify_stamp`). A fake desk can only take payment, not forge stamps. The quote is signed by the advertised `desk.pk`. |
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
`refs` may list outputs for **other** desks (the client pays a whole
constellation in one transition, section 9); the desk acts only on the single
ref whose output's `sigil_of` equals the quote's sigil and ignores the rest.

Response: `{"ok": {"purchase_id": "...", "signatures": ["<hex blind signature>", ...]}}`
in the order of `blinded`. Replaying a delivered purchase returns **the same**
list (section 5).

Checks, in order (each failure leaves the purchase at its previous state):

1. Shape and size: else `400`.
2. Quote exists: else `403 "unknown purchase"`. A quote that is `delivered`
   answers immediately (idempotent) if `blinded` matches its stored binding, else
   `409 "purchase_id bound to a different request"`.
3. Not expired (`now <= expires`), unless the purchase is already `paid`:
   else `403 "quote expired"`.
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
rule S1). The client key is `ratelimit.client_key(peer address)`.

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
  `stamps` is true and write the token file; add an optional desk process per
  witness. `testnet/preflight.py`: GET `/v0/info`; if `stamps` is non-null,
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
```

Output (JSON): `{"stamps": {witness_pk: n_held}, "spent": {asset: amount}, "orders": [...]}`.

An **order** (persisted in `state.json` key `stamp_orders`):

```json
{"purchase_id": "...", "witness_pk": "...", "desk_url": "...", "count": 10,
 "asset": "...", "amount": 50, "sigil": "...",
 "serials": ["..."], "r": ["<hex blinding factor>", "..."], "blinded": ["<hex>", "..."],
 "state": "created|quoted|paid|done", "payment_tid": "<tid or null>", "ref": {"tx":"..","i":0}}
```

Flow for `buy-stamps CID COUNT` (no `--starter`):

1. Resume: for every order for `CID` not `done`, continue it from its state (so
   an interrupted run is finished, never repeated).
2. For each witness of `CID` with a non-null `desk`: check `desk.amount*COUNT`
   against `--max-price` (default: refuse if the quote exceeds the advertised
   price); `COUNT <= desk.max_batch`. Witnesses without a desk are skipped and
   reported.
3. For each desk: generate `purchase_id`, serials (`secrets.token_hex(16)`) and
   blinded values (`stamps.blind`), create the order, **save the wallet**, then
   `POST quote`; verify the quote signature with `desk.pk`, `amount`, `asset`,
   `sigil` (computed from the address), `expires`; state `quoted`; save.
4. Group quotes by asset. Per group build **one** transition: `payment_outputs_many`
   -> `prepare`, `authorise` (saved by `on_pledge`), `seal`, `finalise`: the same
   sequence as `cmd_pay`, so pledge and recovery rules apply unchanged. The
   desks' outputs are `refs[i]`. Record `payment_tid` and `ref` in every order of
   the group; state `paid`; save. If the wallet cannot cover the sum, nothing is
   paid and the orders are abandoned (`quoted` orders expire unused).
   A SEAL failure follows `cmd_pay`'s handling (`unpledge_if_unbound`).
5. `POST purchase` to each desk with the payment file
   (`{"dossier": ancestry([tid]), "refs": [all desk refs of the group]}`) and the
   blinded list. On 503/transport failure: keep `paid`, report, do **not** pay
   again. On success unblind (`stamps.unblind`), verify each with
   `stamps.verify_stamp(witness.stamps.public, ...)` where the key is the
   witness's from `/v0/info`, append valid stamps to `Wallet.stamps[witness_pk]`,
   state `done`, save. Invalid signatures are dropped and reported.
6. `buy-stamps --resume` performs step 1 only.

`--starter`: skip quotes and payment; for each desk with `starter`, send up to
`starter.count` fresh blinded values to `/v0/desk/starter`, persist the order
(serials and `r`, state `created`) **before** sending, then unblind, verify and
store. `--exact`: split a coin to the exact total first (separate transition).
`--change-home`: the change output uses a fresh address at that home.

Exit codes follow `cli.main` (1 on `CliError`/`SealFailed`).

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
5. **(Refunds.)** A paid, undeliverable purchase (witness dead for good) has no
   protocol refund. Recommendation: document it and refund manually.
6. **(Price unit and denomination.)** Price is per stamp in one asset chosen by
   the operator; which asset a real deployment uses is a product and legal
   decision (RELEASE_GATES B4).
