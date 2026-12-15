# Stamp pricing and bond sizing worksheet

This is an operator worksheet, not a protocol parameter or a claim that a
constellation is economically secure. The v0 protocol specifies how stamps are
redeemed and how bonds can be locked, but leaves payment for stamps and bond
amounts to operators ([SPEC §3.10 and §5.6](SPEC.md), [SPEC §9](SPEC.md)).

`research/economics.py` checks two narrow conditions using **operator supplied**
numbers. Run it before deciding to accept a given value at a home, and rerun it
when prices, exposures, bond homes, auditors or costs change. Keep the scenario
and the evidence behind each input with the decision.

## What the worksheet calculates

For *n* members of **one charter version**, the protocol uses
*f* = floor((*n* − 1)/3) and *q* = *n* − *f*. Two conflicting quorum seals for
the same sigil and generation **under that same membership** share at least
`2q − n` signing witnesses. The worksheet sorts the assumed
collectible bond amounts and adds the cheapest `2q − n`. This is a **conditional
lower bound** on collateral associated with such a pair of seals. It compares
that number with a supplied `max_concurrent_loss`, the total value that could be
lost across all simultaneous exposures before a response, in one monetary unit.
An individual payment limit is insufficient if many payments can be attacked at
once. A positive difference is only a screen; it is not proof of deterrence or
recovery. Conflicting seals involving different charter memberships or versions,
including retired-key attacks, are outside this calculation.

For each witness, the worksheet adds the estimated variable cost of one stamp
sale, one redeemed SPEND, and an allocation of fixed cost per redeemed stamp.
It compares that sum with effective revenue per redeemed stamp. The
quoted `stamp_price` counts as revenue only when `paid_stamp_gate` is true.
The [current witness code](../sigil/witness.py)
redeems and persists a stamp **before** later SPEND validation, so rejected
attempts can consume stamps and cost resources. The [reference wallet](../sigil/wallet.py)
asks every member for a vote, consuming up to *n* stamps for a one input payment
when all members require them. Each witness sells its own stamps.

`/v0/sell_stamp` is an operator call: the witness signs only for its operator or
the stamp desk, and the desk signs only after taking a Sigil payment (see
[WIRE](WIRE.md) "Stamps are sold through a desk"). A witness whose stamps are
sold any other way (an operator who hands out tokens, a starter allowance that
gives stamps away, a desk that is not running) has no such guarantee. Setting
`paid_stamp_gate` to `false` marks a witness as having zero effective revenue and
a negative margin against a caller who can get free stamps, regardless of the
quoted `stamp_price`. The desk's free starter allowance (a few stamps per client
per day, to bootstrap a wallet) is a cost the operator carries.
The worksheet does not
model network floods, invalid or reused stamps, Sybil addresses, or availability.
Rate limits and network controls remain necessary.

## Scenario file

The worksheet calculates exact sums and differences. It starts with 28
significant digits and retries with up to 4,096 digits when rounding would
discard a nonzero digit. If the calculation still exceeds its precision or
decimal exponent range, the command reports an error and produces no worksheet.

List the witnesses of one charter version only. All amounts must use the
**same unit and valuation date**. `assumed_collectible_bond`
is an intentionally conservative amount: use zero when a bond is absent, expired,
homed in a compromised constellation, unavailable to the intended claimant, or
otherwise not demonstrably collectible. Do not enter a bond's face amount merely
because it exists. Give every positive amount a non-empty `bond_id` that identifies
the underlying bond parcel. A bond ID may have a positive amount on only one witness
row: if several witnesses share one bond, allocate its collectible amount to one
row and enter zero for the others. Zero rows may omit `bond_id` or repeat the
shared ID. Count separate positive amounts only when they are backed by genuinely
separate bond parcels with distinct IDs. The worksheet checks ID uniqueness, but
cannot verify that the parcels are independent or collectible. Record the bond
parcel, home, lock, unbond time, auditor independence and claim procedure outside
this file. The current auditor signed
lock prevents the original self claim bug, but the lock alone does not promise
that auditors sign, that a claim wins, or that victims receive the proceeds.

```json
{
  "max_concurrent_loss": "40",
  "witnesses": [
    {"id": "A", "bond_id": "bond-A", "assumed_collectible_bond": "25", "paid_stamp_gate": true,
     "stamp_price": "0.02", "variable_sale_cost": "0.002",
     "variable_spend_cost": "0.006", "allocated_fixed_cost_per_stamp": "0.004"},
    {"id": "B", "bond_id": "bond-B", "assumed_collectible_bond": "25", "paid_stamp_gate": true,
     "stamp_price": "0.02", "variable_sale_cost": "0.002",
     "variable_spend_cost": "0.006", "allocated_fixed_cost_per_stamp": "0.004"},
    {"id": "C", "bond_id": "bond-C", "assumed_collectible_bond": "25", "paid_stamp_gate": true,
     "stamp_price": "0.02", "variable_sale_cost": "0.002",
     "variable_spend_cost": "0.006", "allocated_fixed_cost_per_stamp": "0.004"},
    {"id": "D", "bond_id": "bond-D", "assumed_collectible_bond": "25", "paid_stamp_gate": true,
     "stamp_price": "0.02", "variable_sale_cost": "0.002",
     "variable_spend_cost": "0.006", "allocated_fixed_cost_per_stamp": "0.004"}
  ]
}
```

These are **toy inputs**, not recommended amounts or measured costs. For *n* = 4,
*q* = 3 and the minimum intersection is 2, so this example reports 50 of
assumed collectible collateral against 40 of maximum concurrent loss. A member's
illustrative stamp cost is 0.012 against a price of 0.02. The result does not
establish that 25 is an adequate bond or 0.02 is an adequate price.

Save the JSON as `scenario.json`, then run:

```sh
python3 research/economics.py scenario.json
```

The CLI rejects repeated JSON keys at any level. A repeated exposure, bond or
price field would otherwise be silently replaced by the last value during JSON
parsing, making the retained scenario ambiguous. Keep the original scenario file
with the worksheet output for review.

## Local stamp operation probe

Run the reference Python witness's stamp paths with a real SQLite `WitnessStore`
on the host you want to characterize:

```sh
python3 research/stamp_cost_probe.py --count 100 --stamp-bits 2048 > stamp-probe.json
```

To include the Python server and client HTTP path over loopback, run a separate
trial with `--http`. `--concurrency` sets the number of simultaneous requests
within each phase (the witness still serializes calls that change its state):

```sh
python3 research/stamp_cost_probe.py --http --concurrency 4 --count 100 --stamp-bits 2048 > stamp-http-probe.json
```

The script creates a temporary, one-member witness and removes its store at the
end. Each phase reports elapsed and process CPU seconds, per-operation
milliseconds, and the change in checkpointed SQLite database bytes, log row
counts, and encoded log payload bytes. `sale_sign` times witness RSA blind
signing for twice `--count` fresh stamps. `spend_accepted` times distinct valid
one-input requests with stamps. `spend_rejected_valid_stamp` presents fresh
valid stamps on requests with the wrong home: those stamps are persisted as
redeemed before the request is rejected. `spend_rejected_replay` retries the
accepted requests with already redeemed stamps, so it should add no rows.
The script checks these outcomes and fails if an operation has an unexpected
result. HTTP mode also reports the concurrency setting and verified outcome
counts. Each HTTP phase now reports `request_latency_ms` with the count, minimum,
50th percentile, 95th percentile, and maximum elapsed time of individual client
calls. Percentiles use nearest rank. These timings include loopback HTTP and
client work, but exclude time waiting for a worker in the probe's thread pool.
`wall_ms_per_operation` is the phase wall time divided by its operation count:
under concurrency it is an amortized throughput measure, **not** a request
latency. The existing default mode still invokes the witness directly.

Request construction, RSA key generation, client blinding and unblinding, and
store checkpoints are outside the timed phases. Default mode invokes the witness
in process and omits HTTP; HTTP mode includes loopback transport and client/server
work in the same process, so its CPU time is process-wide and cannot separate
client from server cost. Both modes omit production network transfer, payment
collection, wallet work, key storage, and fixed operations. The HTTP mode measures
the Python server only.
Its wrong-home rejection is an early validation failure, not a worst-case malformed
request. The SQLite byte
delta is **database file growth after a checkpoint**, not bytes written to the
WAL or storage device; it can be zero for a phase that writes rows when existing
pages have room. CPU time is process-wide. Run several trials on the intended
hardware and retain the platform, workload, and raw JSON with any cost decision.
These measurements are resource observations, **not monetary prices**. To fill
`variable_sale_cost` or `variable_spend_cost`, measure the missing production
work and apply the operator's actual CPU, storage, bandwidth, payment, and
maintenance costs. The open sale endpoint still collects no payment.

### Rust witness loopback probe

To exercise the release Rust daemon's stamp paths through its HTTP API, build it
and run the separate opt-in probe:

```sh
cargo build --release --locked --manifest-path rust/Cargo.toml -p sigil-witness
python3 research/rust_stamp_cost_probe.py --count 100 --stamp-bits 2048 --concurrency 4 > rust-stamp-http-probe.json
```

This starts a temporary one-member Rust witness on loopback with stamps enabled
and a redb store. It checks sold signatures, accepted SPEND votes, wrong-home
rejections carrying fresh valid stamps, and replays of already spent stamps.
Each phase reports client request latency (minimum, nearest-rank p50/p95,
maximum), elapsed phase wall time, amortized wall milliseconds per operation,
and the change in the redb file's size. The output includes verified outcome
counts and the release binary's SHA-256 hash. Client request preparation,
blinding and unblinding, RSA key generation, and daemon startup are outside the
timed phases. As above, request latency excludes waiting for a probe worker;
amortized wall milliseconds per operation is a throughput measure when requests
run concurrently.

The redb file-size delta is a footprint observation, **not** bytes written or a
count of durable rows. It can be zero after committed operations when redb uses
already allocated space. This probe does not report per-phase daemon CPU or
disk-write bytes; those require separate daemon or host instrumentation. It also
omits production networking, payment collection, fixed operations, and workload
mixes beyond these four paths. Run repeated trials on the intended host and
retain the raw JSON before using the observations in a cost model. The Rust
probe does not by itself close the production cost or paid stamp release gates.

## How to populate it with evidence

1. **Measure spend cost under load.** Use the local stamp operation probe and
   existing benchmark as starting points, but measure CPU time, durable write
   bytes, disk space, bandwidth and operational overhead on the actual host and
   workload, with stamps enabled.
   [BENCHMARKS.md](BENCHMARKS.md) measures votes with fresh one input payments
   and no stamp cost. Its single machine throughput numbers are not a cost per
   stamp. Include valid SPENDs, malformed requests with valid stamps, repeated
   requests, and storage growth over the intended retention period.
2. **Measure sale and payment cost.** Include RSA blind signing, payment processor
   charges, refunds or failed payments, and key operations. Only set
   `paid_stamp_gate` to `true` only for a witness whose stamps are sold through
   a running stamp desk (`sigil.deskd`), which enforces payment before the
   witness signs; the desk's payment is in a Sigil asset, so payment processor
   charges and refunds do not apply, but the cost of keeping the desk's wallet
   and its starter allowance does.
3. **Allocate fixed cost.** Divide the operating cost you intend stamps to fund
   by a conservative count of paid, redeemed stamps over the same period. If
   expected demand is low, the allocation rises. The worksheet reports only a
   cost floor, not a demand curve or a spam resistant price.
4. **Set exposure.** Bound the total value that could be accepted under a
   conflicting seal before detection, halt and recovery. Include simultaneous
   payments across all homes that rely on the same bond and asset conversion at
   a stress valuation; document the horizon and independently enforce the limit.
   `cli bonds CID` verifies the bonds a constellation's witnesses publish
   (`GET /v0/bonds`, a signed side document, not a charter field) and prints the
   cover `B(C)`, the sum of the cheapest `2q - n` verified bond values per asset;
   `cli exposure` compares what a wallet holds at each home with half of that
   cover and can write a worksheet scenario holding the *verified* bond values
   (`--emit-scenario`; `max_concurrent_loss` stays your assumption). Witnesses
   cannot see value, so this is an estimate by whoever holds the parcels (and an
   optional wallet cap, `--wallet-cap`), not network enforcement.
5. **Audit collectibility.** Verify each bond's home, asset, lock, expiry,
   auditors and claim path. Haircut the amount for asset price moves, costs and
   uncertainty; use zero where the claim cannot be demonstrated. Check that
   every bond remains locked longer than the witness term plus the deep
   confirmation horizon, as [SPEC §9](SPEC.md) recommends.

## Limits that a passing worksheet cannot clear

* The quorum intersection applies to **two conflicting seals for one sigil and
  generation**. Charter forks, unavailable witnesses, unproved misconduct,
  key compromise, and long range forgery need separate analysis. Fork signatures
  do not unlock the present equivocation bond ([WIRE gossip](WIRE.md)).
* `assumed_collectible_bond` is an assumption about a successful independent
  claim, not an amount automatically transferred to a victim. A bond may be
  slashable yet have little deterrent effect if the attacker can recapture the
  proceeds or auditors cannot act in time.
* Pricing above measured cost may cover service expense but cannot guarantee
  availability. An attacker willing to pay, or one who can get stamps without
  paying, can still exhaust capacity. Non-SPEND calls do not require stamps.
* The worksheet does not set stamp denominations, quote currencies, refunds,
  exposure enforcement or risk tolerances. Those are deployment decisions that
  should be tested with independent operators before real value is accepted.
