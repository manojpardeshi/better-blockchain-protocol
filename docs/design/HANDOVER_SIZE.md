# The size of a hand-over

A rotation or takeover moves every unsettled sigil's evidence to the next version. ADOPT and STANDBY take it in
one request of at most 256 MiB, and FREEZE and SUCCEED each answer one snapshot under the same limit. Members that
announce `paged-handover` also take and give it in pages, up to 1 GiB in all (WIRE.md "Hand-over in pages").

## Measured, one request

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

## Measured, in pages

`python3 bench/bench_handover.py --sigils 100000 --how merged,paged` and `--sigils 300000 --how paged`: the same
home, on a shared 4-vCPU, 15 GB sandbox (load average 3 to 13), one run each. "Peak RSS" is the daemon's
`VmHWM`. Pages are 8 MiB. The FREEZE columns are the new member then answering a FREEZE of what it adopted, in
pages, with its peak reset first.

| Sigils | Daemon | One request (merged): time / peak RSS | Pages: bytes, count | Pages: time / peak RSS | FREEZE in pages: time / peak RSS |
|---:|---|---:|---:|---:|---:|
| 10 000 | Rust | 1.4 s / 210 MB | 22.6 MB, 3 | 1.7 s / 191 MB | (one page) |
| 10 000 | Python | 3.0 s / 165 MB | 22.6 MB, 3 | 3.3 s / 154 MB | (one page) |
| 100 000 | Rust | 11 s / 1.8 GB | 226 MB, 27 | 19 s / 1.2 GB | 7 s / 1.2 GB |
| 100 000 | Python | 33 s / 1.3 GB | 226 MB, 27 | 39 s / 0.9 GB | 7 s / 0.6 GB |
| 300 000 | Rust | refused (over 256 MiB) | 678 MB, 81 | 65 s / 3.4 GB | 20 s / 3.2 GB |
| 300 000 | Python | refused | 678 MB, 81 | 123 s / 2.6 GB | 13 s / 1.8 GB |

Pages cost some time (a request per page, and the pages are read again at the commit) and save about a third of
the adopter's peak memory. What remains is the records themselves, about 11 kB of RSS per sigil in Rust and 9 kB
in Python at 300 000. The 1 GiB limit on a hand-over is about 475 000 plain sigils at four members; by
proportion (not measured) a Rust adopter of that many needs about 5.3 GB. A larger home needs compaction
(settled sigils are left out), not a larger limit.

## What is in place

1. **Merged hand-over.** The client sends the union of the snapshots as one (`merge_snapshots`). It is the
   first thing ADOPT and STANDBY compute, so they end with the same records; no wire change, and every build
   reads it. Shown byte for byte on the stores (`tests/test_handover_size.py`) and on Python and Rust
   adopters (`tests/integration/test_handover_daemons.py`).
2. **Refused while the home is whole.** `rotate` and `succeed` ask HANDOVER_SIZE (WIRE.md) before anyone
   freezes or fences. The limit is 1 GiB if every new member and standby member takes pages, else 256 MiB. The estimate is the bindings once and a quorum's votes, plus 15 %; at 100 000 sigils it
   agrees with the table. Figures are taken at the (*f*+1)-th largest report. A version already frozen or
   fenced is completed, not refused.
3. **Warning.** `cli check-home CID --admin-token FILE`, from half the limit.
4. **Pages** (below).

Not covered: a driver that calls FREEZE itself; a home whose members are all older builds (no estimate);
entries far larger than a plain payment's are counted by size, but members that disagree widely about what
they hold can make the union larger than the estimate.

## Hand-over in pages

The wire is in WIRE.md "Hand-over in pages"; the code is `sigil/paging.py` and
`rust/sigil-witness/src/paging.rs`.

**Why the state is the same.** ADOPT and STANDBY first take the union of their snapshots, sigil by sigil, and
look at nothing else in them. Pages are that union cut in ascending sigil order. The adopter reads them back one
at a time, keeps the entries of the last sigil of a page until the next page (a sigil may span pages), and judges
every sigil once with all its entries, then writes everything in the one atomic batch a single request writes.
A page that would bring an earlier sigil back is refused, so no sigil can be judged twice on part of its log.
This keeps what the certificate rules need to survive a hand-over: the `bind` entry per `(gen, tid)` and stored
release certificates are entries of a sigil's log like any other.

**Binding.** `handover_begin` names the constellation, version and charter hash, the digest of every page and
the total size; the hand-over's name is the digest of that. A page is taken only at an index whose digest it
has, and the commit needs every index and the exact size. The digests are the sender's: FREEZE signs the
successor charter and never the snapshot, for one request too, so the admin-token holder is trusted with the
evidence as before. Pages do not add or remove that trust.

**Source side.** A FREEZE or SUCCEED with `page_bytes` cuts the pages at once and holds them; they are served
only while the member has stored nothing but charter chains since. A frozen or fenced member stores nothing, so
today this never triggers after the cut. If a later change lets such a member store something (a certificate
arriving late, say), the held pages are dropped and the client asks again, and gets the new state; a member
written to without pause could then never be paged, which that change would have to consider.

**Bounds.** Page 32 MiB at most (the client sends about 8 MiB), 4096 pages, 1 GiB. One staged hand-over and one
held snapshot per daemon, in memory, dropped after 10 minutes idle or 10 minutes plus the size at 64 KiB/s.
Only the admin token opens them.

**Crashes.** Nothing is stored before the commit, and the commit is one batch: after a crash a member has adopted
everything or nothing (`rust/sigil-witness/tests/crash_sweep.rs` script `paged`, `tests/test_crash_sweep.py`
`PagedAdoptSweep`). A restart forgets the staging and the sender starts again.

**Not covered.** The sender holds the union in memory as canonical bytes (about the size of the pages, plus
overhead). A driver that calls FREEZE itself must ask for pages itself. A home with a snapshot over 256 MiB
needs a quorum of the old members that serve pages. `RemoteNetwork` sends pages only if every new member and
standby member takes them; one old daemon among them means one request, and the 256 MiB limit.
