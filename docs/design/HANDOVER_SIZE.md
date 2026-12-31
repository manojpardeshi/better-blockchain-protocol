# The size of a hand-over

A rotation or takeover moves every unsettled sigil's evidence to the next version in one request (ADOPT,
STANDBY), of at most 256 MiB. FREEZE and SUCCEED each answer one snapshot under the same limit.

## Measured

`bench/bench_handover.py`: a home of four members, one plain one-input payment per sigil (a `bind` with the
owner's authorisation and one vote per signing member), three signers, no successor committee. Real daemons
on one shared, loaded 4-vCPU sandbox (load average 16 to 18), one run each, so times are only indicative.

| Sigils | One snapshot | ADOPT body, snapshots as they are | ADOPT body, merged | Rust: ADOPT time / peak RSS (merged) | Python (merged) |
|---:|---:|---:|---:|---:|---:|
| 1 000 | 1.3 MB | 3.9 MB | 2.3 MB | 0.18 s / 31 MB | 0.35 s / 49 MB |
| 10 000 | 12.9 MB | 38.8 MB | 23.5 MB | 1.5 s / 211 MB | 3.4 s / 163 MB |
| 100 000 | 129 MB | 388 MB (refused) | 235 MB | 16 s / 2.0 GB | 41 s / 1.3 GB |

Sent as they are, unmerged: 1.8 s / 274 MB (Rust) and 4.1 s / 213 MB (Python) at 10 000. The client's merge
takes 6 s at 100 000.

Per sigil: 1.29 kB in one snapshot, 3.88 kB in the ADOPT body as it was sent before, 2.35 kB merged. So the
256 MiB limit was reached at about **69 000** unsettled sigils (about 40 000 with a committee of four, by
addition, not measured), and is now reached at about **114 000**. A snapshot alone reaches it at about
200 000. Larger committees are worse, since every signer's votes travel: about 0.43 kB per signer per sigil.
Settled sigils are left out by a compacting rotation (docs/COMPACTION.md) and do not count.

Before this, a home over the limit found out at ADOPT, **after** FREEZE: the old version had stopped voting
and no new one could be formed.

## What is in place

1. **Merged hand-over.** The client sends the union of the snapshots as one (`merge_snapshots`). It is the
   first thing ADOPT and STANDBY compute, so they end with the same records; no wire change, and every build
   reads it. Shown byte for byte on the stores (`tests/test_handover_size.py`) and on Python and Rust
   adopters (`tests/integration/test_handover_daemons.py`).
2. **Refused while the home is whole.** `rotate` and `succeed` ask HANDOVER_SIZE (WIRE.md) before anyone
   freezes or fences. The estimate is the bindings once and a quorum's votes, plus 15 %; at 100 000 sigils it
   agrees with the table. Figures are taken at the (*f*+1)-th largest report. A version already frozen or
   fenced is completed, not refused.
3. **Warning.** `cli check-home CID --admin-token FILE`, from half the limit.

Not covered: a driver that calls FREEZE itself; a home whose members are all older builds (no estimate);
entries far larger than a plain payment's are counted by size, but members that disagree widely about what
they hold can make the union larger than the estimate.

## Design for chunked hand-over (not implemented)

The adoption rule works sigil by sigil, so a hand-over can be cut **by sigil** without changing what is
adopted: a page holds, for a set of sigils, the merged log of each.

* `freeze` / `succeed` with `paged: true` answer `{sig, manifest: {sigils, pages}}`; `snapshot_page {index}`
  answers one page of at most 16 MiB, pages cut in sorted sigil order. The frozen log does not change, so
  pages are stable.
* The client merges the signers' logs per sigil and cuts pages again, each sigil wholly in one page.
* `adopt_page {constellation, version, index, page}` stages a page (not persisted as records);
  `adopt {..., manifest: [digest of each page]}` activates only if it holds exactly those pages, in one atomic
  batch as now. A restart loses the staging, and the client sends it again. STANDBY the same.
* A daemon that answers "unknown method" gets the single request, as now, if it fits.

What needs care before building it: the atomic batch and the adopter's memory (the records still have to be
held at once, about 16 kB of RSS each in Rust, which is then the next limit: about 2 GB at 100 000); staging
is memory an operator token can fill, so it needs its own cap; and both implementations and the mixed cases
need the equivalence test above.
