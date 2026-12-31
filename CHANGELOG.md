# Changelog

All notable changes to this project are documented in this file. The format is based on
[Keep a Changelog](https://keepachangelog.com/en/1.1.0/).

## [Unreleased]

### Security
- **TLS certificate, key and CA files are judged alike by both daemons** (WIRE.md "Files"). **Check yours before
  upgrading:** a daemon now refuses to start with an expired server certificate, more than one private key in the key
  file, a key type other than RSA 2048/3072/4096, ECDSA P-256/P-384 or Ed25519, PEM with a byte order mark,
  indentation, headers or broken blocks, `TRUSTED CERTIFICATE` blocks, or a CA bundle with no certificate in date.
  Certificates of a CA bundle that are not in date are left out.
- **An operator's large request body is time-bounded** (WIRE.md "Request framing"): 30 s per read and
  30 s + length / 64 KiB/s in all, in both daemons. The Rust witness waited without limit.
- **Reverse proxy:** a tested nginx configuration and its pitfalls are in OPERATOR_TESTNET.md.
- **Both witnesses read HTTP requests by one strict rule** (WIRE.md "Request framing"; wire-visible). The Python
  daemons ignored `Transfer-Encoding`, ran a body cut short of its `Content-Length`, ran a request whose headers were
  cut off, and took folded header lines; the Rust witness decoded chunked bodies and served pipelined requests. Now
  any `Transfer-Encoding`, a repeated `Content-Length`, `Host`, `Authorization` or `Expect`, bare line feeds, folded
  lines, a `%` in a path, a query on a `POST`, more than 64 headers or 16 KiB of head, and a `POST` without
  `Content-Length` are refused alike, and **every connection serves one request** (`Connection: close`). The reference
  wallet, desk, daemons and standby prober are unaffected. A client that pipelines, reuses connections without
  honouring `Connection: close`, sends chunked bodies or `POST`s without a length must change; a client that reuses
  connections pays a TCP (and TLS) handshake per call against the Rust witness, which the Python one already did.
  The stamp desk and auditor take the same request heads.
- **Operator files have one form each, and anything else stops the start** (WIRE.md "Files"). The two daemons read
  tokens, keys, stamp keys, desk configs and registries differently (a token with blanks, an upper-case seed, a
  repeated member, `0x` in a stamp key, a desk URL with a trailing slash). **Check your files before upgrading:** a
  token with a blank or non-ASCII character, a key or stamp key file with extra members, and a desk URL ending in `/`
  were accepted by at least one daemon and are now refused. Files written by `keygen`, `init-store` and the testnet
  launcher are unaffected. An encrypted TLS key is refused (the Python daemons prompted for its passphrase), and the
  Python standby reads `--ca-file` at start instead of at its first probe.
- **A member that does not answer no longer uses up an authorisation's lifetime** (reference wallet). The expiry was
  fixed before the members were asked STATUS and they were asked to vote one after the other, so with a short
  `pledge_ttl` a payment could expire before anyone voted. The expiry is now fixed after the checks, and members
  reached over the network are sent SPEND and MIRROR at once.
- **STATUS never sends an authorisation larger than a SPEND takes** (SPEC §5.3; Python and Rust). One with a header,
  lock or salt over 32 KiB, which only a handover could bring in, made an honest member's reply too large to read.
  Its binding is now reported without evidence. The wallet refuses to sign such an authorisation.
- **Old daemons in a home can be seen** (WIRE.md "Features"): `/v0/info` lists the protections of the build,
  `cli check-home CID` says which members and standby members lack which, and whether the home is exposed, and the
  wallet warns when it releases a payment with no release certificate. Daemons of earlier builds show as lacking them (`release-receipts` marks the builds that can still end in two seals of one coin).
- **The Python and Rust witnesses accept and refuse the same spellings** (WIRE.md "Canonical forms"; wire-visible).
  They differed, so one request could split a quorum of mixed daemons: the reference accepted blanks inside hex
  (signatures, keys, preimages), release proofs and votes whose generation or version was `1.0` or `false`,
  `adopt` retried with such a version, header inputs that were not `[string, integer]`, charter chains with such a
  version, request bodies in UTF-16/32 or with a byte order mark, an unportable value hidden by a repeated key, and
  `Content-Length: +5`. Both now also refuse what both took before: upper-case hex (a key spelled two ways could
  count twice in a `multi` lock or toward a charter quorum), stamp numbers with leading zeros, votes without an
  integer `time`, header generations outside `[0, 2**62)`, and release certificates whose `sigil` or `tid` is not
  64 lowercase hex characters; the reference now refuses seal entries with extra keys, as the Rust witness did.
  The reference wallet, desk and daemons only ever send the canonical forms, so no upgrade order is needed. A value
  someone locked to an upper-case or blank-padded key or preimage hash cannot be spent.
- **A faulty member can no longer revive a released payment in a later version** (SPEC §5.8; Python and Rust). It could put the expired
  authorisation back into its FREEZE snapshot or mirror log; the next version then held, and a replay completed, a payment the holder had been told
  failed. A release now leaves a certificate, signed by every member of the home and of its successor committee, at all of them; handovers carry it,
  and whoever carries it votes for nothing it released. Once every one of them has also signed that it stored it (a **final** certificate), later
  versions drop the replayed binding, unless a seal shows it was bound by a quorum. A binding one honest member holds is still inherited (that
  member refuses to sign). New calls `unheld`, `receipt` and `expire` and log entry `expired` (WIRE.md). A release now needs every member's and
  standby member's signature, so one that refuses holds it, as one that does not answer already did.
- **A release certificate stored in part could lead to two seals of one coin** (found in the first, unreleased, certificate builds: any certificate,
  however few had stored it, dropped bindings from honest logs). One faulty witness of four and a hostile owner were enough. Only a final
  certificate drops now; a bare one only vetoes. **Upgrade every witness and standby member, then wallets:** a member still on those builds drops on
  a bare certificate.
- **A stamp refund cannot be redirected over plain http** (PAID_STAMPS 15.6). The payment's commitment list now also
  holds a fresh refund key of the buyer's per order; the desk refunds such an order only on a request that key signed.
  Additive: older desks ignore the extra entries, older buyers are refunded as before.
- **A first stamp purchase can no longer be served a replayed advertisement with the nonce answer stripped** (PAID_STAMPS
  15.1). A witness that answers nonces signs a validity of 299 s instead of 300; buyers then insist on the answer.
  Behaviour change: a proxy that drops the query string of `/v0/info` now makes purchases fail.
- **A few addresses can no longer use up the budget for stampless repairs** (SPEC §5.1 step 4b, PAID_STAMPS 17; Python and
  Rust, no wire change). Evidence that failed verification is remembered and not verified again, and a client's refused
  verifications are limited to 4, then one a minute. Forged seals and authorisations are checked under a budget of their
  own (32 per second, the first bad signatures ending the check); the 4 per second for binding are drawn on only by a
  request a quorum really signed. A client that has been refused within the hour is served only while 64 checks
  are left in that budget, so no number of addresses that keep sending can use it up; delaying a client that was not
  refused takes about 32 new addresses a second (before: 8 addresses; with the per-client limit alone 240). The price:
  a client that was refused competes with the flood (PAID_STAMPS 17). A genuine seal with a bad authorisation is still "malformed request or lock not satisfied".
- **The free starter stamps are not asked for over plain http off loopback** (PAID_STAMPS 15.7). Whoever is on that path
  can swap the blinded values and keep the stamps, and no desk can tell. Behaviour change: `buy-stamps --starter` to an
  `http://` desk on another host now needs `--allow-insecure-starter`. No wire change.
- **A desk is paid only for the constellation asked for** (PAID_STAMPS 15.1; buyer only, no wire change). The rule that
  a desk's witness be in the charter used the constellation the witness named: a path attacker over plain http whose
  own constellation's charter the wallet had seen in a dossier could answer with a genuine, signed advertisement of
  theirs and be paid.
- **Unsigned desks are reported, and can be refused** (`buy-stamps` / `refund-stamps --require-signed-desk`, off by
  default; `desk_warnings` in the result and `warning:` on stderr).
- **A desk can stop refunding payments that commit to no refund key** (`deskd run --require-refund-key`, off by
  default; PAID_STAMPS 15.6). Buyers from before the refund key then get stamps for such a payment but no refund.

### Tests
- The admission test of the per-client limit asserts the limiter's bound instead of a ratio that depended on machine speed.
- Test ports are held on every local address (and by the end-to-end clusters), which closes a `PortConflict` seen under load.

### Fixed
- **STATUS no longer loses the evidence of a binding behind a padded handover log** (Python and Rust witness; SPEC §5.3,
  §4 rule 3b; no wire change). ADOPT keeps every verified `bind` entry, so one faulty predecessor could repeat one old
  authorisation of a coin 64 times; STATUS read only the first 64 `bind` entries, so every later member reported its
  live binding of that coin without evidence, and a wallet that had lost its pledge, at an evidence-required home, set
  the report aside and signed a second transition over it (never two seals: Lemma 1). The scan now counts distinct
  transitions at the reported generations only, and the 4 entries of a reply keep the witness's own votes first. Upgrade
  every member; an old witness cannot be told apart by any wallet.
- **A faulty predecessor can no longer silence later members' STATUS, or grow their logs** (Python and Rust witness;
  SPEC §5.3, §5.4; no wire or store change). The parts of an owner authorisation no signature covers could be padded in a
  FREEZE snapshot; ADOPT stored them, the STATUS reply passed the 256 KiB a wallet reads, every honest member counted as
  silent, and a wallet that had lost its pledge signed a second transition over the live one (never two seals:
  Lemma 1). Votes of a re-used key could be padded the same way. ADOPT and STANDBY now store one entry per meaning
  (`(gen, tid)` for a binding, keeping the latest expiry) with unsigned padding removed from anything over 32 KiB, and
  STATUS reduces what an older store holds. Upgrade every member. What remains (an owner who signs more than 64
  transitions at one generation, or a huge signed header only a faulty member accepts; a contested candidate below the
  record's generation) affects only the coin's own holders and is in SPEC §4 rule 3b (c) to (e), pinned by
  `tests/test_evidence_bounds.py`.
- **A released payment could be revived by a late STANDBY (SPEC §4 rule 3, §5.5).** A standby member that had not entered
  standby for the current version answered STATUS with nothing, so the wallet released the expired pledge; a late handover
  (after `RotationIncomplete`, with FREEZE snapshots collected again from another quorum) then gave it the binding, and a
  successor adopted and sealed it, with no faulty member. No sigil was sealed twice. The wallet now releases only once every
  member and standby member of the current version says in `/v0/info` that it serves that version (the same hole existed
  for a re-used key that had not adopted), and a standby member refuses STATUS before its first STANDBY (Python and Rust),
  which also protects older wallets from a member that never entered. No wire or store change; an older wallet is still
  exposed to a standby member left at the previous version. A pending ADOPT or STANDBY now holds back pledge releases in
  that home until it is completed.
- **A short seal is topped up on a home with a successor committee** (`Wallet.top_up_seals`; no wire, witness or standby change).
  The top-up sent the stored request without mirror acks, so every member that had missed the seal refused it
  (mirror before vote, SPEC §5.5): the missing vote was never collected while the authorisation was live, and on a stamped
  home each attempt burned a stamp. It now collects the acks as sealing does. This was a liveness defect only: the
  witness enforces mirror before vote, so no vote was ever created unmirrored.

### Documentation
- SPEC §4 rule 6 says why the check before signing asks witnesses and not standby members (unlike the release of rule 3):
  it cannot lead to two seals, and refusing would freeze a coin whose lost transition nothing can complete. Pinned by
  `AHolderWithoutItsPledge` (`tests/test_standby_expiry.py`) and the TLC probe `MC_lrot_witness_rival`.

### Added
- **Rust verification: more of the shipped witness is proved, and the wallet proof's assumptions are checked on it** (docs/VERIFY_RUST.md §2 and §3.5; no wire or behaviour change).
  Pure functions extracted from `witness.rs` and `locks.rs` (`seal_names`, `release_outcome`, `lone_choice`, `select_evidence`, `status_reported`,
  `match_evidence`, `eval_tree`) let Kani prove log-entry classification, the choice among release outcomes, the late-bind field comparison and the
  evidence STATUS attaches on the code that ships. Further pure parts were extracted from `proofs.rs`, `witness.rs`, `locks.rs` and `json.rs`
  (`seal_common`, `seal_entry_vote`, `valid_signers`, `classify_entry`, `eval_node`, `plain_run_end`, `hex_quad`, `surrogate_pair`), with harnesses on
  them and on `status_reported` (small shapes). 37 of 47 harnesses complete; `votes_of_seal` over `Json` and the parser as a whole still do not and are
  stood in for by exhaustive tests. The `Faithful` assumptions of `SigilWalletProofs.tla` are checked on every reachable state of a small world, each with a mutant
  that must be killed.
- **Stamped homes: no stamp is spent for a vote that exists, and a payee with no stamps can repair a short seal (SPEC §5.1 step 4b,
  PAID_STAMPS 17).** Re-seals read held votes with STATUS; repair asks only the missing members; a stamped witness (Python and Rust)
  admits, without a stamp and at a bounded rate, a request that newly binds on a full-quorum seal. No wire change.
- **Desk advertisement challenge** (`/v0/info?nonce=`, `desk_fresh`; `--require-fresh-desk`, `--allow-stale-desk`): closes the 300 s
  replay window for buyers that expect an answer. `desk_auth` is unchanged.
- **Evidence against a desk that was paid and did not deliver:** `export-desk-evidence`, `verify-desk-evidence`.
- `--allow-unsigned-desk` now warns each time it is used.
- **Formal: the late bind is machine-checked together with rotation and succession** (docs/VERIFICATION.md §1e). New
  `formal/SigilLateRotProofs.tla` (TLAPS, 468 obligations, all sizes): a run with expiry, the late bind and the release
  of pledges is a run of the succession proof's machine, so its theorems hold; a pledge released in a version is never
  held or sealed by that version; a member of a later version already holds what an earlier one sealed. New
  `formal/SigilLateRot.tla` with `MC_lrot*.cfg` (TLC, with mutants and reachability probes). The proof and most instances
  are part of the default `formal/check.sh` run.

- **Formal: a released pledge is never sealed by any later version (docs/VERIFICATION.md §1e).** New `formal/SigilLateRotAll.tla` (TLAPS, 2,354
  obligations, all sizes, in the default `formal/check.sh` run): no honest key votes for a transition whose pledge was released, in any version from the
  releasing one on, no version seals it, and it never completes, where the release left a certificate (see Security; without one, provided no faulty signer
  re-adds the released binding to a later handover). The previous proof stopped at the releasing version because its machine let a late standby member take any freezing quorum's
  snapshots; with three versions TLC finds the replay that leaves (`MC_lrotp_standby_mutant`, 11 steps). The code allowed it (see Fixed); the module now
  also proves the machine the code implements (`LSpec3`, `CodeRefines`: the release waits for the committee to stand by). `MC_lrotp*.cfg` model-check it
  on three versions, each guard has a refuted mutant.

### CI
- The nightly Kani and fuzz steps run with `pipefail`, so a failure is no longer hidden by `tee`; the Kani toolchain is installed on every run instead of being
  restored from a cache that left it incomplete. The `rust` job also runs clippy on the proofs crate and its bounded exhaustive tests.

### Fixed
- **A released pledge can no longer be revived across a succession (SPEC §5.5, MIRROR).** A standby member stored an
  *expired* authorisation that nobody had seen; if the home was then succeeded, the new members adopted it and could seal
  a payment the wallet had released as failed, with no faulty member (no double spend). Python and Rust both did this.
  Now MIRROR stores a binding it does not hold only while its authorisation is live by the member's clock, or on a seal
  of exactly that binding by its own version (the evidence of the late bind; the wallet passes `seal` on to MIRROR).
  Bindings already mirrored are acknowledged as before; STANDBY, SUCCEED and ADOPT are unchanged. **Wire:** one optional
  MIRROR request key, additive; see WIRE.md "MIRROR expiry: mixed builds" (the protection needs upgraded standby
  members). Formal: `MC_lrot_replay` holds, the old rule is the mutant `MC_lrot_mirror_mutant`, and
  `SigilLateRotProofs.tla` (now 468 obligations) proves `LateReleaseNoReplay`. SPEC §5.1 step 4a point 3 now says what
  is proved where.
- **A validly sealed payment is no longer undeliverable for good when its seal needed a convicted member's vote (SPEC §5.1 step 4a, "late bind").**
  A seal formed with exactly a quorum, one vote of it from a member later convicted of equivocation, lost its quorum for a holder that
  discounts the convict (SPEC §3.6); the members that never bound the transition could not bind it once the owner's authorisation had
  expired, so nothing could ever repair it (chaos class `known:seal-short-by-conviction`, 41 entries in 410 plain runs, and in every mode).
  Now a SPEND request may carry `seal`, and a member with no binding for the sigil binds and votes for exactly the transition a valid seal of
  its own constellation and version shows sealed at that input, whatever the authorisation's expiry; `Wallet.reinforce_seals` (run by
  `receive`) sends the short seal as that evidence. No rotation and no cooperation of the payer are needed. Evidence is a seal of at
  least *q* distinct members' valid votes for exactly `(sigil, gen, tid)`, at most 64 KiB, checked only when the request would otherwise be
  refused for expiry. Safety: Lemmas 1 and 2 and the theorem do not use expiry; rule 3's pledge release still holds because a seal needs
  *f* + 1 honest holders, which a released pledge never has (TLAPS `SigilWalletProofs.tla`, now with the `LateBind` action, 354
  obligations; new TLC model `SigilLate.tla` with mutants and probes; `SigilExpiry.tla` and `SigilWallet.tla` extended). **Wire:** one optional
  request key, additive in both directions (an older witness ignores it and behaves as before; an older wallet sends none); Python and
  Rust answer identically (`vectors.json` `witness` script, 21 new steps; `tests/integration/test_late_bind_daemons.py` on a mixed home).
  Tests: `tests/test_late_bind.py` (23, red-team included), `rust/sigil-witness/tests/late_bind.rs` (8), the proofs crate's refinement
  alphabet (`sealed` ops, two new mutants). The chaos classifier no longer excuses the old shape: the same refusal is a failing
  `payment-undelivered`; the one unavoidable remainder (fewer than a quorum of non-convicted members can still carry the transition, which
  only an owner that signed another transition or a later generation at them can cause) is `known:seal-short-no-binder`, with a self-test.
  Chaos with the rule (docs/VERIFICATION.md §4f): 0 `payment-undelivered` or `known:seal-short-*` entries in 123 plain, 20 `--tls`, 20 `--stamps`
  and 20 `--bonds` runs (the old class: 13 entries in 5 of 186 plain runs, 41 over 410); the harness's S6b invariant
  (no vote after the expiry) now excuses exactly a late bind backed by a seal the harness verifies itself, 9 such late binds seen in the
  runs with the updated harness, and its mutants (`noexpiry`, new `lateanyseal`) are still caught. Two load-induced harness entries
  (`STAMPS-paid-order-lost` under load average 22, `pledge-unsettled`) did not reproduce on an idle machine.
  Existing tests that asserted the stuck behaviour were replaced: `test_seal_reinforcement` (the home must have rotated;
  `reinforce_seals` after expiry returns nothing), `test_seal_topup` (refused for good; the strict rule after expiry),
  `test_undelivered_class` (the residual mechanism and its classifier).

### Changed
- **Chaos harness: a settle step that runs out of the harness's own time says so.** Each step of the settle phase gets a second,
  patient window (`tests/integration/chaos/gaveup.py`). What only that window finishes is `harness:settle-gave-up` with the class it
  would have been (counted, printed; it fails the run unless the machine was loaded); what is still wrong fails as before. A short
  budget produces `STAMPS-paid-order-lost` with `STAMPS-desk-income-mismatch`, and `pledge-unsettled`, on demand. A soak of 150
  idle-ish and 40 loaded runs showed none of these classes; its one failure was the `--bonds` report below. No product code
  changed (docs/VERIFICATION.md §4g).
- **Chaos harness: two false reports fixed.** `--bonds` stopped settling at the first claimer that saw the bond spent, although another
  claimer held the sealed, unfinished claim (`bond-unclaimed`, seed 29 of the soak); `op_mallory` crashed with `IndexError` when no
  member answered. Still not explained: the original S6 hit, the seed-3 `final-payment-failed`, the older `STAMPS-paid-order-lost`.
- **CI: the `integration` job is a matrix of three parallel parts** (`chaos-core`, `chaos-rest`, `e2e`). The suite had grown past the
  job's 50-minute limit (about 54 minutes on one runner). Each part has its own timeout at about twice its expected time, and the
  modules of each part are listed in `tests/ci_parts.py`; `tests/test_ci_parts.py` fails if a `tests/integration` module is in no part or
  in two. Same build, cache, environment and soak (180 s) as before; no test changed.

### Fixed
- **`refund-stamps` can name the refund address's home (`--change-home`) and picks one the desk trusts by itself** (PAID_STAMPS 15.2).
  Before, the refund address was at the wallet's home, and a desk that does not trust it answered a non-retryable 400, so such a
  buyer could never be refunded. Now: `--change-home`, else the wallet's home if the desk's advertised `trusted` set has it, else
  the home the order was paid at, else the first trusted one the wallet also trusts; with none, refused locally before sending.
  A 400 forgets the unbound recorded address, so a retry is not stuck with it. `stampdesk_client.refund_stamps(change_home=)`.
  The expected-failure test in `test_product_defects` now passes and its marker is gone. No wire change.
- **A wallet's recovery pass no longer burns its stamp pool on unreachable members, and says when the pool is low** (PAID_STAMPS 16).
  Bounded per-pass backoff per member; a stamp whose request failed with a refused connection goes back to the pool; low or
  exhausted pools are reported in `Wallet.stamp_alerts`, as `warning:` lines on stderr and as `stamp_warnings` in the JSON result of
  any CLI command (additive output field). No wire change.

### Added
- **Chaos harness, round 3** (docs/VERIFICATION.md §4c "Chaos round 3"; harness only, no product change). Two variants: `--evidence`
  (charters carry `evidence: true`, wallets have no `evidence_required`, a Byzantine member that fabricates STATUS reports in every
  run, with a vacuity check) and `--refunds` (`refund-stamps` / `POST /v0/desk/refund` under desk kills at each refund crash point,
  invariant: one payment buys stamps or a refund, never both, never neither once settled; desk mutants `refunddelivered`,
  `refundnever`), each with self-tests (`test_chaos.StatusEvidence`, `test_refunds`). The seal-short class now needs the convicted
  member to be a Byzantine one and no longer fails a payment with one unrepairable and one repairable short seal (plain seed 50);
  a kept failed run keeps its wallets. On product head 5d8a8c6: 410 plain runs (184 on seed 3; 71 on the harness of that head, 162 on this round's earlier harness commits, 177 on 664c1c4; 4.2% chance of no S6 hit at the old 1-in-130 rate), 41 `--stamps`, 40 `--tls`, 40
  `--bonds`, 30 `--evidence`, 30 `--refunds`: no safety violation, no S6 entry, no anomaly; the open items (S6 hit, `bond-unclaimed`,
  seed-3 `final-payment-failed`, `STAMPS-paid-order-lost`) did not recur and are not explained. Finding for the product (expected-failure
  test `test_product_defects`): `refund-stamps` cannot name the refund address's home and so cannot be refunded to a desk that does not
  trust the wallet's own home.
- **Chaos harness: open items re-examined** (docs/VERIFICATION.md §4c "Chaos open items re-examined"). New liveness class
  `known:seal-short-by-conviction` (the documented residual of a seal whose quorum counted a since-convicted member), with a
  strict detector and tests (`test_undelivered_class`); a deterministic proof of run 43's deep-confirmation refusal
  (`test_deep_confirmation`); S3 no longer counts a swap complete at the witnesses that one party never finalised twice
  (`test_supply`); a refused final payment is an undelivered payment, not a failed final payment; `--stamps` revives a desk
  still armed with a crash point or found dead, kills no desk after the heal and tops a wallet up in stamps between settle
  passes (`test_stamps_settle`); the chaos cluster moves a process whose port was taken (`test_port_conflict`); integration
  helpers hold the ports they pick and move a first start on a taken port (`test_port_hold`). Diagnostics added to
  `STAMPS-paid-order-lost`, `bond-unclaimed`, `pledge-unsettled` and `final-payment-failed`. Chaos on this code: 186 plain
  runs, 64 `--stamps`, 63 `--tls`, 52 `--bonds`: no safety violation; the original S6 hit, `STAMPS-paid-order-lost` and
  `bond-unclaimed` are not reproduced and not explained. No product code changed.
- **WIRE CHANGE (additive): the stamp desk's advertisement is signed by its witness (WIRE.md "Signed advertisement", PAID_STAMPS 15.1).**
  `GET /v0/info` carries `desk_auth: {issued, expires, sig}`: the witness key's signature (domain `desk-advert`) over the witness,
  constellation, version, stamp public key, desk advertisement and a 300 s validity, signed afresh on every call by both the Python
  and the Rust witness (golden vectors regenerated: a new `desk_advert` section, the others unchanged). The buyer
  (`buy-stamps`, `Buyer.advert_problem`) refuses a signature that does not verify, a witness the charter does not name, a replay past
  `expires`, and a stripped signature over plain http from a non-loopback address; an unsigned advertisement (an older witness) is taken
  only over https, on loopback, or with the new `--allow-unsigned-desk`. No charter change. Old buyers ignore the field. Operators:
  upgrade witnesses before buyers that use plain http across a network.
- **WIRE CHANGE (additive): refunds (`POST /v0/desk/refund`, `sigil.cli refund-stamps`, PAID_STAMPS 15.2).** A paid, undelivered purchase, or
  a payment shown after `expires + pay_grace`, is paid back to a fresh address of the payer's, exactly once and never together with
  the stamps (`paid` to `refunding` to `refunded`, bound durably; a delivered purchase never refunds; a refunded one never signs).
  Written ahead and finished by `recover()` after a crash; every refund crash point is swept. Desk database schema 2 (upgraded in
  place; an older desk refuses it). A dead or dishonest desk still keeps the money (PAID_STAMPS 15.4).
- **WIRE CHANGE (additive): a desk payment commits to its orders' blinded values** (transition memo `desk-orders:<digest>`, `commitments` in
  `purchase` and `refund`), so a purchase seen on a plain-http wire cannot be sold again with an attacker's values (PAID_STAMPS 15.5).
  Payments without the memo (older buyers) are accepted as before.
- A real `macos-latest` CI job runs the durability primitives unmocked (`tests/test_durability_darwin.py`, `rust/sigil-witness/tests/file_flush.rs`) and the
  store tests of both languages. It has not run yet: no macOS was available when it was written.
- Mutants `advert1` to `advert3`, `commit1`, `refund1` to `refund3` in `tests/mutants.py`.

### Fixed
- **Test flake: `test_sell_stamp_is_not_a_door_to_a_big_body` could die with `BrokenPipeError`.** Both daemons refuse an over-cap body
  with a 400 and close without draining it (a bounded drain would not remove the race, only move it), so a client still writing its 2 MiB
  could get EPIPE before reading the reply. The reply is readable regardless (probed: 200/200 on both daemons), so the product is
  unchanged; the red-team `raw` helper now tolerates a peer close during send and reads the reply, and the test also asserts the daemon
  stays healthy and still serves the next stamp request.
- **TLS host names agree in Python and Rust** (WIRE.md "Client verification"): the URL host must be ASCII (an IDN is written as its A-label; no
  IDNA mapping, whose tables differ between stacks), and one trailing dot is the root label and is dropped before verification (RFC 1034);
  `https://w.example.` now verifies in both stacks, a U-label host is refused by both (and by `split_member_url` and the Rust probe-URL validator).
  The two `expect_py`/`expect_rust` overrides of `tests/tls_name_cases.json` are gone; 6 rows and a name-normalisation table, run by both suites, were added.
  A Python buyer or client given a non-ASCII host URL that used to work (IDNA-encoded) must now use `xn--`.

### Verification
- **Rust witness proofs.** `tests/refinement_bfs.rs` compiles again (the model's `Record.settled` and `Loaded`'s new fields) and
  passes: the variant without the one-second-later SPEND (150 ops) reaches the same fixpoint as before, 521 states and 78,150
  transitions, and now runs in CI (`test.yml`, `rust` job, with `restart_equivalence`); the 171-op variant (6,067 states) is the
  new nightly `bfs` job. No divergence was found. Its comments no longer claim that the record `log` is write-only (STATUS
  evidence and the contested RELEASE read it). New Kani harnesses (13 of 24 complete, was 5 of 16; 11 still do not): the rules
  behind the contested RELEASE and the lone-survivor binding are checked against the TLA+ guards on the shipped functions, which
  were extracted unchanged from `release_inner`, `sealed_candidate` and `lone_survivor` (`after_kills`, `skip_own_votes`,
  `abstains_at`, `votes_not_above`, `lone_top`), as are the clock leaves of locks (`time_after`, `time_before`). The
  whole-evaluator lock, `votes_of_seal` and parser harnesses were re-tried with stubs and tighter bounds and still do not finish
  (VERIFY_RUST §2). STATUS with a generation is checked at every step of the exhaustive search (entries never fabricated,
  capped, only for what the record reports). Under `cfg(kani)` only, `json::Parser::err` omits the byte position from its
  message; no other production behaviour changed.

### Changed
- **Evidence by default through the charter; release records across charter changes; standby STATUS evidence; a proof of the wallet guard.**
  *Charter flag (additive, SPEC §3.7, §4 rule 3b, WIRE.md).* A charter body may carry `"evidence": true`: a declaration that every
  member serves STATUS evidence. A wallet then sets aside evidence-less reports of that home under rule 3a's count with no
  local setting (`cli evidence --require` remains and is now only for homes whose charter lacks the flag). A body without the
  key hashes exactly as before and an older build ignores it, so old charters, old wallets and old witnesses keep today's
  behaviour; an older witness also refuses FREEZE for the version that introduces the flag (its body is not one it knows).
  `/v0/info` announces `features: ["checkpoint", "evidence"]`; `RemoteNetwork.rotate`/`succeed` carry the flag over (or set/drop it,
  `evidence=True/False`) and refuse if a new member does not announce the feature; `witnessd genesis --evidence` (Python and Rust).
  The wallet can no longer turn the posture on for a home that nobody upgraded, which removes the holder's "enabled too early"
  error mode; it does **not** prove the claim: a charter that declares evidence of a home with an honest un-upgraded member
  still lets that member's live binding be set aside (split votes, never two seals), which SPEC §4 rule 3b "What remains" (b)
  states. Golden vectors regenerated (`evidence` script: FREEZE with the flag, without it, with malformed flags; standby STATUS
  steps), 2 real-daemon tests (`tests/integration/test_evidence_charter.py`: Rust and Python `genesis --evidence` agree; a mixed
  flagged home pays and rotates with the flag).
  *Release records survive a rotation or succession (SPEC §4 rule 3a).* The record names the charter hash at release; it now
  counts under that charter or any later version of the same constellation (it must be in the home's chain). A binding the new
  members inherited by ADOPT from one faulty old member shows in their own reports and is counted, so the "at most f" count
  decides: a lone late report after a rotation is set aside, a binding that all honest new members hold blocks. Changed test:
  `tests/test_byzantine_late_vote.py::StillBlocks.test_a_release_made_under_an_earlier_charter_does_not_count` asserted the old
  behaviour and is replaced by two tests (a lone report is set aside; an inherited binding blocks).
  *Standby STATUS evidence (WIRE.md, SPEC §5.3).* `POST /v0/status` of a standby member takes `gen` and returns `auths` for its
  mirrored bindings at that generation (Python and Rust); the wallet ignores a standby claim of the pledged binding whose
  authorisation does not verify (a faulty member) and still treats a claim with valid or no evidence as a hold.
  *f reports plus one silent member still blocks: inherent.* The silent member may be the honest holder of a transition that
  sealed with the reporters; `MC_wallet_guard_silent_mutant` and `MC_walletp_silent_mutant` show a count that ignores silence signs
  over a sealed transition. Nothing was weakened.
  *Proof.* `formal/SigilWalletProofs.tla` (TLAPS, 324 obligations, `SIGIL_WALLET_PROOF=1 formal/check.sh`, CI job `wallet-proof`)
  proves `GuardSound`, `GuardNoLive` and `UnpledgeSound` for every n and f under stated assumptions, also with ADOPT; TLC instances
  and four guard mutants in `MC_walletp*.cfg`.
- **WIRE CHANGE (additive): STATUS returns the authorisation behind a binding or vote (SPEC §4 rule 3b, §5.3, WIRE.md).**
  `POST /v0/status` takes an optional `gen` and then also returns `auths: [{gen, tid, auth}]` (at most 4, `auth` = the stored
  `{home, lock, salt, unlock, header}` of the `bind` log entry, byte for byte); without `gen` the reply is unchanged, and a
  witness that predates this ignores `gen`, so old wallets and old witnesses keep working (their reports read as having no
  evidence). Python and Rust answer identically (golden vectors regenerated, 24 STATUS steps in the golden scripts and 17 twin-compared HTTP cases added). **No store
  migration**: the evidence is the `bind` entry every record has always logged; a checkpointed record (§5.7) has no log and
  reports none, and a witness never invents one. The wallet (`Wallet._bound_elsewhere`) verifies the evidence, so a faulty
  member that *invents* a binding or vote for a transition nobody signed (with evidence that does not verify) no longer
  freezes a coin; it is dropped and kept in `Wallet.false_reports`. A genuine report (valid evidence) still blocks. A report
  with **no** evidence still blocks by default, because an honest member of an older build has none, so a faulty member
  claiming "unavailable" can still freeze a coin until the owner declares the constellation evidence-required once every
  member is upgraded (`cli evidence --require CID`, `Wallet.evidence_required`, kept in `state.json`); the report is then set
  aside under rule 3a's count (at most f members that reported or are silent). Operators: upgrade every witness (Python and
  Rust) of a constellation before anyone requires evidence of it; nothing else to do (no store step). The wallet model gained
  the rule (`MC_wallet_evid*`: reports of invented tids never block, safety invariants hold; mutants and the residual are
  caught); the chaos Byzantine double gained `fabricate` and `fabricate_bad` STATUS behaviours (in the default modes; chaos
  wallets require evidence of every home). The safety argument is in SPEC §4 rule 3b; nothing changes how a seal is formed.
  Chaos on it: `--bonds` seed 1 20 runs, plain seed 3 20 runs, plain seeds 1-20 once: 0 violations, 0 uncertain, 0 anomalies,
  no `final-payment-failed`.
- **SPEC §4 rule 3a: a lone late report of a transition the wallet released no longer freezes the coin.** Before authorising a
  spend with no pledge, the wallet asks the home's members for a binding or vote at its generation for another transition
  (`Wallet._bound_elsewhere`) and refused on any report, so one faulty member that voted a released transition late (it
  ignores expiry) froze the coin for good (chaos `--bonds` seed 1 `final-payment-failed`). The wallet now remembers each
  authorisation it released (`Wallet.released`, kept in `state.json`, with the home's charter hash) and sets a report of
  such a transition aside when the charter is unchanged, every reported transition is a released one, and the members that
  reported plus those that did not answer number at most f. A report of any other transition, a contested record, a report
  under another charter, or more than f reports/silences blocks as before. Safety argument in SPEC §4 rule 3a; the wallet model
  (`formal/SigilWallet.tla`) gained the rule with `MC_wallet_guard*` and three mutants. What it does not fix: a faulty member
  that answers STATUS with a transition the wallet never signed still blocks (indistinguishable from an honest binding of a
  lost authorisation, SPEC §4 rule 3a step 5). `tests/test_byzantine_late_vote.py` now pins the new behaviour and each case
  that must still block. Chaos on it: `--bonds` seed 1 20 runs, plain seed 3 20 runs and seeds 1-20 once: 0 violations,
  0 uncertain, 0 `final-payment-failed`.

### Added
- Chaos S6 decided by event order: the fault proxies stamp request arrival and reply end in the same sequence as
  the wallets' sweep, release and renewal events, record every authorisation (`unlock.expires`) and every STATUS
  answer per witness, and the check attributes a vote to the authorisation that created it, so a run gives a
  definite violation or pass instead of `S6-vote-order-uncertain` (an order that still cannot be shown stays
  `uncertain`, never a pass). Any `violations` or `uncertain` entry now keeps the whole run directory whatever the
  flags, writes `evidence/ledger.json` and the wallets' files into it, names it in the result (`kept_dir`) and on
  stderr. Tests: `tests/integration/chaos/test_s6_ordering.py` (mutations, controls, a real-process mutant wallet),
  `tests/test_pledge_drop_paths.py` (every path that drops, forgets or loses a pledge). A 400-run plain soak on
  it: 0 violations, 0 uncertain ((1 - 1/130)^400 = 0.046).
- Chaos: on a refused delivery every wallet holding death proofs (not only the payer) re-presents them against
  the payee's dossier; `tests/test_represent_releases.py` pins the intermediate-payer case.
- A crash sweep of paid stamps (`tests/test_stamp_crash_sweep.py`, fault injection in `tests/stamp_sweep.py`): the real `sigil.cli buy-stamps` against real desk servers, the buyer killed at every event of a whole run (each atomic wallet write, each desk request before it leaves and after the desk answered, each witness seal request before and after; plain and encrypted wallets), each desk killed at each crash point and before each of its wallet-file and database writes, every request lost once, a payment bound at only some witnesses, the clock moved past the quote and the pledge, three orders at one desk, and random fault sequences from a seed. The killed side is rebuilt from its files, `--resume` runs, and the sweep requires: no paid order unfinished, charged once, desk income equal to the stamps held. Two mutants show it fails. It found no defect. `docs/design/PAID_STAMPS.md` section 9.1 lists every crash point with its verdict.
- Desk crash point `after_sign` (blind signatures made, not yet recorded), in `sigil.desk.CRASH_POINTS`, the chaos stamps mode and the real-process crash matrix (`tests/integration/test_desk_crash.py`); `Desk.crash_hook` lets a test die at a crash point without SIGKILL.
- Chaos stamps mode: `STAMPS-paid-order-lost` now carries the buyer's record of the order and its payment, each desk's row for the purchase and 12 kB of the client's log; new `STAMPS-delivered-stamps-mismatch` (a CLI buyer holds what its finished orders delivered); the final resume makes at least five rounds and reports `settle-rounds`, `settle-cli-failed-runs` and `settle-seconds`.
- Durability evidence: a Rust crash sweep (`rust/sigil-witness/tests/crash_sweep.rs`, `crash_sweep_init.rs`) with
  test-only failpoints (feature `failpoints`, absent from release builds, which a test checks) at every store write
  and commit, three crash models (process kill, power loss dropping unsynced writes, a random torn subset) and
  mutants; stamp redemption added to the Python crash sweep; the sweep also runs the SQLite DELETE-journal fallback.
- `sigil/durability.py`: SQLite journal mode and `synchronous` are read back at open (witness, desk, auditor
  stores) and a store that is not WAL+FULL (or the logged DELETE+EXTRA fallback) is refused; `F_FULLFSYNC` and
  `PRAGMA fullfsync` on macOS (mocked tests only; production witnesses are Linux only, OPERATOR_TESTNET).
- `tests/test_docs_links.py`: every relative Markdown link and `#anchor` resolves (GitHub's slug rule), and no document repeats a section number. It found and fixed 15 dead anchors in `docs/AI_THREAT_MODEL.md`.
- A cost suite (`python3 bench/run_all.py --suite costs`, folded into the default run; `--quick` for a
  smoke run) and `bench/economics_report.py`. It measures, on one pinned core and with machine, load and
  raw samples recorded in `bench/results.json`: SPEND over plain HTTP and TLS for both daemons (with and
  without `--batch-verify`, 4 to 31 witnesses), the reject path by request class (valid, replayed,
  missing, forged and burned stamps, garbage, 429), stamp primitives, the stamp desk (quote, order,
  starter, payment depth, open quotes) and the buyer, holder-side dossier verification and memory by
  depth and committee size, store growth per input, cold start at 10^3 to 10^5 records, payment latency
  by committee size, and one auditor claim. `sigil-bench http` gained TLS (`--tls-ca`), a replay mode for
  recorded bodies (`--bodies`) with a status tally, byte counts and more percentiles; `micro` gained stamp
  primitives; `bench_python.py dossier` takes `--witnesses`. `tests/test_benchmark_costs.py` runs the
  suite at toy sizes and checks only the shape of the JSON.
- `docs/design/PAID_STAMPS.md` section 14 and `docs/design/BONDS.md` section 12: the stamp-pricing and
  bond-sizing scenarios with measured costs, the break-even price, the starter allowance for N identities,
  desk capacity, a worked bond scenario, and the verdict on the defaults (none changed). Assumptions about
  the outside world are listed and are flags of `bench/economics_report.py`.
- One payment for all stamp desks (docs/design/PAID_STAMPS.md section 9, test C9; it was a deviation): `buy-stamps` quotes every desk first, then makes ONE transition per asset with one output per desk and batch, saving the intent and the pledge before the seal, and shows each desk the payment so that it verifies only its own output. A desk that is down, refuses or answers late leaves only its own order unfinished (`--resume`, never a second payment); a payment's history is kept until every desk it paid has delivered, and `cli pay` does not hand it out as a file meanwhile. New: `buy-stamps --top-up`, `payments` in its output, `pay_grace` in `/v0/desk/info`. A desk now honours a payment for a quote that expired until `expires + pay_grace` (12 h by default) instead of refusing it (docs/WIRE.md "Payment after expiry").
- `python -m testnet.up --stamps` (two or more constellations) starts a real `sigil.deskd` per stamped witness with the payment home, price asset (`STAMPCOIN`), funded treasury wallet and ports wired as docs/OPERATOR_TESTNET.md describes (restart keeps desk state; `--no-desks` keeps the old operator-token-only flavour); `testnet.preflight` checks each advertised desk (reachable, agrees with its witness, quote obtainable; `--no-desk-quote`); `testnet.drills` has a `paid_stamps` drill (starter, one payment for four desks, spend, a desk killed mid-purchase and resumed) whose commands are the runbook's.
- Tests `tests/test_stamp_multidesk.py` and three mutants for the new checks.
- Fuzz targets `server_router` (the real router with the admin/public listener gate, the admin and
  stamp tokens and percent-encoded paths), `store_open` (the store-open and record-restore path on
  arbitrary rows) and `bonds_body` (the `GET /v0/bonds` file read), and `rust/sigil-witness/proofs/kani.sh`.
- `--trusted-proxy CIDR` (repeatable) on `witnessd run|standby`, `sigil-witness run|standby` and `sigil.deskd`: behind a proxy you operate, the client for the rate limit and the starter allowance is read from `X-Forwarded-For` (docs/WIRE.md, admission control).
- Shared TLS name-case table run against both stacks, a dossier cost benchmark, and tests for hostile certificates, directories and a malicious stamp desk.
- `containers` CI job: builds both Dockerfiles, runs the four-witness compose lifecycle (now also a deleted
  data volume that is refused and not re-created, with quorum intact), the Rust image and the one-operator
  compose template (TLS, admin listener, healthcheck, restart, SIGKILL, lost volume), and the Rust systemd unit
  on a runner (`init-store`, start, restart, SIGKILL, lost store, preflight). Scripts in `deploy/tests/`
  (`container_smoke.py`, `systemd_smoke.sh`, `https_smoke.py`, `fixture.py`).
- Lint (ruff, clippy), dependency audit (pip-audit, cargo-audit) and nightly fuzz and Kani
  workflows.
- `SECURITY.md`, `CONTRIBUTING.md` and this changelog.
- `docs/AUDIT_PACKAGE.md`: the hand-off index for an outside auditor (scope, architecture map, evidence and its limits, findings history, residual-risk ranking, reproduction commands, unexecuted items). Status documents (README, ROADMAP, PROJECT_ANALYSIS, V1_SCOPE, BENCHMARKS) updated to the current code; no code changed.
- Witness bonds (docs/design/BONDS.md): `GET /v0/bonds` and `--bonds` in both daemons, `witnessd
  bonds-sign`, `sigil/bonds.py`, the auditor service, and the CLI commands `bonds`, `gossip`,
  `claim-bond` and `exposure`. Wallets now collect equivocation proofs from the votes they see.

- The bond claim runs end to end with real processes: `tests/integration/test_bond_claim_daemons.py`
  (Rust and Python daemons for the equivocator's constellation and the bond home, the chaos suite's
  equivocating witness process, three auditor processes with the secure defaults, CLI wallets with encrypted
  keys; forged proofs, wrong payouts, a withheld claim and a second claim are refused) and the `bond` drill
  of `testnet.drills` (gate B2: post, publish, verify cover, equivocate, collect as a third party, JSON
  evidence). The launcher can start auditors and per-witness extra arguments.
- CLI: `bond-address` (an address locked as a witness bond) and `unbond` (the operator takes a bond back after
  its unbond time; a retry after a refusal repeats the same transition). The chaos suite's Byzantine
  process serves `--bonds`.

- Chaos harness: three opt-in modes, `--tls`, `--stamps` and `--bonds` on `python -m tests.integration.chaos.run`
  (combinable; off by default, so the seeds of a plain run keep their meaning; pass the flags to include them in a
  seed sweep). `--tls`: the whole cluster over HTTPS under a throwaway CA with separate operator listeners, a
  witness, desk or auditor restarted with a certificate from an untrusted CA (clients must treat it as down; it
  rejoins), operator calls on the public listener never accepted. `--stamps`: a stamped constellation, real
  `sigil.deskd` processes, wallets and CLI buyers killed mid-purchase (after the quote, after the payment, after the
  blind signatures), desks killed at their crash points: no double charge, no paid order lost, no over-issue, no
  stamp redeemed twice, the starter allowance never exceeded across restarts. `--bonds`: bonded witnesses (bond
  parcels homed elsewhere, three auditor processes, secure defaults), an equivocator, claimers and auditors killed
  mid-claim: a bond never paid out twice or to other shares, never claimable against an honest witness, never
  unbonded early, gone from every holder's view after a claim, and an observed equivocation is claimed once the
  faults stop. Every invariant has a mutation test in `chaos/test_chaos.py` (`TlsMode`, `StampsMode`,
  `BondsMode`: desk, client, witness and auditor mutants) and each mode a smoke test; VERIFICATION section 4c has
  the tables and AUDIT_PACKAGE section 8 the limits.

### Fixed
- `Wallet.unpledge_if_unbound` (and `abort`) dropped a pledge that had changed while the sweep ran: a renewal of the
  same transition during the members' answers (a second thread, a re-entrant call) was deleted with the old pledge
  while its new unlocks could already be on the wire. Both now compare the pledge to the one they judged and keep it
  if it differs (`tests/test_pledge_drop_paths.py`, fails before). Whether this was the cause of the one
  `S6-release-despite-prior-vote` seen in about 130 runs is not proven: that hit showed a vote already visible
  before the sweep, which this race does not produce.
- Chaos stamps mode: a CLI buyer's driver thread could start one more `buy-stamps` just after healing began (a window of microseconds), leaving a process that held the wallet lock while the final resume ran; it now refuses under a lock (`StampsBuyerDriver` tests).
- Chaos harness, after a failed succession: a successor some standby member had signed is now deferred and
  completed after the faults heal instead of being abandoned (SPEC §5.5; it left the old home unable to collect its
  acknowledgement quorum, seen as `pledge-unsettled` at `--tls` seed 4), reporting `succession-unfinished` if it
  cannot; successor members are retired before they are killed and `ChaosCluster.restart` refuses a retired
  process under its lock; the operator client starts from the verified local chain (`unknown constellation` under a
  partition); the final sweep skips retired processes. The two liveness observations were harness bugs
  (`test_chaos.FailedSuccession`). `RemoteNetwork.succeed` and `Network.succeed` now say when members signed and
  fenced and that the same successor must be completed.
- Chaos harness: `--bonds` builds the clock shim even when the seed draws no clock faults, so the mode can move
  the auditors' and claimers' clocks past a claim blocked by an unfinished one (BOND-4). Seed 9 of
  `--tls --stamps --bonds` ended with `bond-unclaimed` twice before (regression test
  `BondsMode.test_bonds_without_clock_faults_can_still_warp_past_a_blocking_claim`).
- Final-head verification recorded in `docs/VERIFICATION.md` (section 4c) and `docs/AUDIT_PACKAGE.md` (section 8): 120
  plain chaos runs with no safety violation, the mode runs, three suites; two liveness entries remain open
  (`pledge-unsettled` at `--tls` seed 4, `status-sweep-failed`), neither with a safety consequence.
- `tests/integration/test_admission.py`: the "wallet over its own limit" test failed intermittently (about 2 runs in 3 under CPU load). Payer and payee share one rate bucket, so the empty bucket could meet the payee's unspent check instead of the payer's seal; the payee then refused closed ("not now", as documented) and the test, which expected only `SealFailed`, errored. The test now accepts either, delivers the refused payments after the documented refill (burst / rate), and checks the refusal took nothing. No product change.
- Test support: `MultiDeskWorld` and `DeskWorld` no longer fail with `EADDRINUSE` when a picked desk port is taken before it is bound; the desk is moved to a fresh port and its advert rebuilt (restarts keep their port).
- **A payee accepted a seal for another transition.** `Verifier._check_spend` did not check `seal.sigil` and
  `seal.tid` against the spend it validated, so a valid seal of T2 filed under `(s, T')` made a never-sealed `T'`
  acceptable to a payee that does not deep-confirm. It now refuses (SPEC §6 rule 4; `tests/test_seal_redteam.py`).
- **Pledge release (SPEC §4 rule 3) fails closed** (`S6-release-despite-prior-vote`, pre-existing; the charter refresh
  closed only the plain case): `unpledge_if_unbound` keeps the pledge when the refresh fails, when a member or
  standby reports it is retired (`frozen` / `fenced` in `/v0/info`, new `retired()` on the member clients), and when a
  record is contested (`tests/test_pledge_release_currency.py`).
- The rotation and succession TLA+ specs and TLAPS proofs contain the lone-survivor binding (SPEC §5.2), with a
  reachability probe and three mutants (`formal/MC_rotp_lone_*`); golden vector scenario M pins that an unsealed
  same-generation sibling stays contested.
- `claim-bond` did not pass the directory's CA to the auditors it contacts, so with HTTPS auditors under a
  private CA it reported "no reachable auditor of this bond" and no bond could be claimed over TLS (found by
  the chaos harness's `--tls --bonds` run; regression test `BondCliTlsAuditorTests`).
- `Wallet.unpledge_if_unbound` learns the newest charter (`refresh_charters`) before its all-member STATUS sweep: a wallet that had missed a rotation freed a pledge after asking only the retired members (chaos `S6-release-despite-prior-vote`, once in about 130 runs; `tests/test_review_fixes.py`).
- **A seal one vote short after a conviction, on a home that cannot rotate (chaos `--bonds` and `--tls --stamps --bonds` seed 1:
  `payment-undelivered`, `seal lacks a quorum of valid votes`).** Root cause (kept run directory): a three-input transition of
  the four-member bonded home was sealed by the Byzantine member and two honest ones while the third honest member restarted;
  its authorisation (4 s in the harness) expired before that member came back, so it could never bind; once the payee knew the
  equivocation proof the seal had two counted votes of three for ever, and 28 later payments descending from it were refused.
  The documented residual (OPERATOR_TESTNET) applies and the remedy, a rotation, is off for the bonded constellation. The strict
  rule is unchanged (a relaxed payee rule was rejected: it would accept a seal without a quorum of members not convicted).
  `Wallet.top_up_seals` makes the payer ask the members that missed a seal to vote again while the authorisation is live (at its
  next `transact`, in `release_expired_pledges`), only for a completed transition or a live pledge, never one aborted
  (`tests/test_seal_topup.py`, which also pins the residual after expiry). The top-up is limited to the authorisation's life (no skew margin) and to a held pledge or a completed transition. Chaos with the final rule:
  `--bonds` seed 1 20 runs (and the combined mode 10 runs on the earlier form) with no `payment-undelivered`, violation or S6 entry; 2
  `final-payment-failed` ("already bound to another transition", no pledge; 2 more in 34 runs of earlier forms, none in 10 control runs),
  attributed to a Byzantine member's late vote after a `delayed_expiry` scenario, which the wallet refuses on one report
  (`tests/test_byzantine_late_vote.py`, reproducible without the top-up), and one `bond-unclaimed` (not examined). These counts do not show the rate fell (1 run in 12 before).
- **Three wallet and witness liveness gaps behind the chaos seed-3 failures** (`payment-undelivered`, `final-payment-failed`,
  `pledge-unsettled`; about one run in seven before; none in 34 runs afterwards, ten of them consecutive on the final code, and seeds 1-10 clean; no safety violation in either case). The
  harness's `last_error` field and a new per-payment seal/registry diagnosis found them:
  1. *A seal that lost its quorum to a conviction.* A payer seals while one honest member is away: exactly a quorum, one vote
     a Byzantine member's. When a holder later learns that member equivocated, its votes stop counting (SPEC §3.6), the seal
     has no quorum for that holder and the payee refused the payment ("seal lacks a quorum of valid votes") for ever.
     `Wallet.receive` now asks the home's current members for a fresh seal before refusing (`Wallet.reinforce_seals`: they hold
     the binding, a successor's members adopted it, and an expired authorisation does not matter for a binding already held),
     keeps it only if it verifies under its own policy, and lets it replace a weak seal it already held (`Dossier.merge` keeps
     our own entries); a wallet that knows a proof no longer seals through the convicted vote. Only a seal that is valid without
     the exclusion triggers a request, at most 32 per receipt.
  2. *A contested record nobody could heal.* After a dead-man takeover the new members found a coin contested whenever its
     release had never reached the standby committee, and a payee that deep-confirms the payment was refused for ever, because
     only the payer holds the death proof and the wallet forgot it when it spent the coin. The wallet now keeps the proof of a
     spent sigil (bounded, `ABORTED_KEPT`, saved with the wallet), `Wallet.represent_releases` shows it again (`pay` does before
     it hands a payment over; the chaos harness does when a payee reports a failed deep confirmation) and the existing
     re-presentation also reaches contested records.
  3. *A contested record that stayed contested after its last rival died.* When the proof killed the old candidate and the
     payment at the next generation was still unsealed, the record stayed contested and rejected every spend, so the payment
     could never be sealed. RELEASE of a contested record now binds to the one live binding left when ADOPT would have inherited
     it from the same evidence (the top of the evidence, no vote of our own above it; SPEC §5.2), in the Python and the Rust
     witness (new golden-vector steps, `rotation` script, sigil L). The TLA+ models were not changed or re-run for this rule.
  New tests: `tests/test_seal_reinforcement.py`, `tests/test_represent_releases.py`, the `rotation` golden vectors.
- A stamp was burned in a commit of its own before the vote it paid for, so a crash between the two lost the stamp
  without serving the request (Python and Rust). The burn is now in the same transaction as the vote; the promise
  is documented as at most once (WIRE). A persistence failure un-redeems the stamp in memory so a retry can pay.
- Key files, the stamp-key sidecar and `init-store`/`restore` renames were not followed by a directory flush, and
  key files could be left half written by a crash; they are written to a temporary file, synced, linked and the
  directory is flushed (both implementations). The wallet's atomic write also flushes its directory.
- `sigil-witness run --unsafe-memory-store` (benchmarks only) waited for ADOPT instead of joining the
  constellation on its command line since `init-store` took over joining (the memory store has no marker
  row), so `/v0/info` reported `constellation: null`. It joins again, and is now also refused on a
  non-loopback `--host` and when `--store` names an existing file, so it cannot replace a real witness by
  accident (`witnessd` has no such flag). `sigil-bench http` exits with a clear message instead of
  panicking when the witness has no constellation. Regression test in `tests/integration/test_daemon_ops.py`;
  the memory-store HTTP row of docs/BENCHMARKS.md is measured again.
- The nightly fuzz and Kani workflow was written without being run. Its commands were run on the
  current tree (eight cargo-fuzz targets, no crash; the five completing Kani harnesses with Kani
  0.68.0, all successful, the dalek 3 and TLS dependencies compile unchanged) and the workflow
  corrected: pinned cargo-fuzz and Kani, caching, `fuzz/run.sh` and the new `proofs/kani.sh` exit
  non-zero on a crash, timeout, out-of-memory or failed harness, crash and Kani logs are uploaded,
  60 s per target on a pull request, and a temporary `pull_request` trigger (to be removed after
  its first green run). `docs/VERIFY_RUST.md` records the measured Kani results (the harness
  `quorum_of_empty_charter_is_one` was misnamed in the table; the `votes_of_seal`, lock and parser
  harnesses still do not complete) and the fuzz results.
- The Python TLS client context sets `VERIFY_X509_STRICT` and clears `VERIFY_X509_PARTIAL_CHAIN` explicitly (both were defaults only from Python 3.13): a lone leaf in the CA file is no longer a trust anchor on any supported Python, as in the Rust prober.
- **A Python witness could stop voting for good on a small volume.** SQLite checkpoints its
  write-ahead log after 1000 pages (4 MiB) and a checkpoint has to grow the database file, so a
  store on a volume smaller than the log refused every write ("database or disk is full") for
  ever, even after space was freed elsewhere, until restarted on a bigger disk. This was the
  cause of the chaos harness's `final-payment-failed` liveness entries (two Python members of
  the constellation on 2 MiB tmpfs stores held no vote for the last payments). The store now
  checkpoints every 128 pages and rolls back whatever fails, including a failed COMMIT, which
  could leave the connection inside a transaction. New `tests/test_store_full.py` (a full disk
  injected at every write point of SPEND, RELEASE, FREEZE, SETTLE, ADOPT, and a 1 MiB tmpfs) and
  `tests/integration/test_disk_full.py` (both daemons on a real tmpfs); the Rust witness already
  aborted on a failed commit and starts again on the same store. The chaos harness gives its
  store volumes 8 MiB and reports a store that outgrew its volume (`store-volume-exhausted`).
  `docs/OPERATOR_TESTNET.md` has a disk-exhaustion section.
- An auditor with the secure defaults refused every claim against a bond within 90 days of its unbond time,
  even for an equivocation that happened while the bond had more. The horizon is now judged at the time
  `f + 1` members other than the accused attest (`Auditor._attested_time`); an equivocation inside the last
  90 days is still refused. BONDS.md section 11.
- Red-team pass (docs/AI_THREAT_MODEL.md section 3.2): the buyer delivers a resumed paid order only to the desk whose key signed its quote (DESK-10); the Python clients no longer accept a certificate with only a common name (TLS-2); member URLs with user info, backslashes, whitespace, zone ids, empty ports, queries or fragments are refused in the Python clients and the Rust prober (NET-1); a directory refuses an `admin` entry that names no member, duplicates, or a plain-http admin URL for an https member, and an unusable `ca` (NET-2, NET-3). Regression tests for the first pass's fixes were strengthened where a mutation survived, and `tests/test_mutants.py` keeps the check.
- `deploy/README.md`: the documented first start did not work as written (`/etc/sigil-witness` was 0750 root so
  the service could not read `registry.json`; `init-store` ran as a user that cannot create `/var/lib/sigil-witness`
  or read the root-only credentials). Steps corrected: the directory is 0755, the credentials directory 0700, and
  `init-store` runs as root followed by a `chown` to the service account.
- `deploy/compose/docker-compose.witness.yml`: the secrets and config directories are `SIGIL_SECRETS_DIR` /
  `SIGIL_CONFIG_DIR` (defaults unchanged).
- Red-team pass (docs/AI_THREAT_MODEL.md section 3.1): the desk caps concurrent quotes, no longer
  learns stranger charters, prunes unpaid quote keys, bounds in-flight purchase bytes and uses the
  validator limits; the buyer refuses to pay a quote about to expire or a history the desk does
  not trust; bonds reject a home that shares operators with the witness's constellation; the vote
  index only holds relevant votes; the Rust daemon answers 404 to a POST path containing `%`;
  the wallet detects a swapped or stale `keys.json`, bounds `restore` archives, and the CLI
  applies the policy limits to bond files.

### Changed
- Documentation facts corrected against the code and CI: the TLC version note in `docs/VERIFICATION.md` (counts recorded with 1.8.0, runner pins 1.7.4), the bug-table count in `docs/AUDIT_PACKAGE.md` (19 rows, not 18), the removed `nightly-verify.yml` pull-request trigger and its recorded GitHub run, the third red-team pass, stale "never built/never run/not yet drilled" statements (`README.md`, `PROJECT_ANALYSIS.md`, `docs/ROADMAP.md`, `docs/RELEASE_GATES.md`, `docs/design/PAID_STAMPS.md`), `cli bonds --export-dir`, the auditor's `--directory`, the `receive` size check in `docs/V1_SCOPE.md`, and the multi-desk payment note in `docs/BENCHMARKS.md`.
- `CONTRIBUTING.md` documents the formatting policy (`cargo fmt --all --check` enforced in CI once the tree has had its one-time format pass; the CI step is not added yet).
- The research RV32 guest (`research/rv32_cycles/guest`) moved from `ed25519-dalek` 2 / `curve25519-dalek` 4.1.3
  (RUSTSEC-2026-0620) to `ed25519-dalek` 3 / `curve25519-dalek` 5.1: no source change was needed, all 10
  vectors still match the Python digest, and Ed25519 verification is still 3.29 M instructions (the guest and
  `plonky2_pcd` lockfiles also lost their yanked `serde` and vulnerable `serde_json` versions). No
  `curve25519-dalek` 4 remains in any lockfile, and CI audits the research lockfiles too.
  `research/results/rv32_cycles.json` was not regenerated (the counts moved by under 1 %).
- Dependencies: the yanked `serde`, `serde_core`, `serde_derive` 1.0.229 and `pin-project-lite` 0.2.17 are
  replaced by 1.0.228 and 0.2.19 in `rust/Cargo.lock` and in the proofs and fuzz lockfiles (all three audit
  clean; the Rust 1.89 minimum and the Kani nightly still build). CI job `audit` now runs
  `cargo audit --deny yanked` on all three lockfiles, so a yanked version fails it.
- `docs/BENCHMARKS.md` was rewritten from a re-run on the current tree. It says at the top that the
  figures are noisy lower bounds from a loaded shared sandbox, reports medians with ranges, replaces
  the figures that predated TLS, `ed25519-dalek` 3, single verification by default, validation limits
  and the store-init changes, and marks the 600 s soak table stale. `bench/run_all.py` gained
  `--suite all|classic|costs`; the memory-store HTTP configuration is back (see Fixed).
  `bench/economics_report.py` is the single place that turns the JSON into
  dollars.
- The Rust witness and standby verify each signature on its own by default, so they accept
  exactly the signatures the Python reference accepts. `--batch-verify` opts into Ed25519
  batch verification; `--no-batch-verify` is accepted and does nothing.
- **A witness or standby never starts from a store it did not initialise (both daemons).** `run` and
  `standby` refuse a missing, empty, deleted or foreign store (another key, constellation or role)
  before opening a listener; a witness that restarted with no memory of its votes could equivocate.
  A store is created only by the new one-time `init-store` subcommand (`--adopt` for a witness joining
  by rotation, `--standby [--wait]` for a successor-committee member, `--stamps` to create the stamp
  key), which writes the join and finally an `init` marker `{role, pk, constellation, join}`; it is
  idempotent, so a crash during it is retried by running it again. Stores written before the marker
  count as initialised when they hold a joined identity. `--require-existing-store` is now a no-op
  (the default), and `--adopt` and `--wait` on `run`/`standby` are no-ops (`init-store` records them).
  Launchers, the compose files, the systemd units and the test harnesses call `init-store` once; the
  lost-store drill now asserts the refusal and records the explicit-re-init finding. See
  docs/OPERATOR_TESTNET.md "Lost store".
- Bond auditor, BOND-4: it no longer refuses every other claim of a bond for ever after signing one. `auditor.db` keeps the signed `expires` with the transition (older stores migrate in place and their rows keep blocking), and a different claim is signed once `now > expires + 120` s (`Auditor(max_skew=)`); the same claim may be signed again with a new expiry. A claim withheld by an equivocator can no longer block slashing until unbond.
- The bond auditor is secure by default: it signs only for a bond with at least 90 days before its
  unbond time, at least 3 auditors with k >= 2 and a deep-confirmed ancestry (the holder's defaults),
  and refuses to start weaker unless `--allow-short-horizon`, `--allow-few-auditors` or
  `--no-deep-confirm` (`Auditor(allow_short_horizon=, allow_few_auditors=, allow_shallow=)`) is given.
  It used to verify with no horizon, one auditor, k = 1 and no deep confirmation.
- Rust witness: `ed25519-dalek` 2 to 3 (`curve25519-dalek` 4.1.3 to 5.1.0), which removes
  RUSTSEC-2026-0620; the `cargo audit --ignore` for it is gone. The minimum Rust version rises
  from 1.75 to 1.89 (required by the new crates' dependencies). Verification verdicts are unchanged
  and are pinned by new `ed25519_edge` golden vectors (non-canonical S, small-order and
  mixed-order keys and R, bad lengths) checked against the reference for single and batch
  verification.
- Removed unused imports and variables flagged by the linter.
- `TrustPolicy.convict` and gossip admit an equivocation proof only for a charter the holder
  knows that lists the witness (`verify_equivocation(proof, registry)`); a lock still checks
  signatures only.
- `Wallet.authorise` takes an optional `expires`.

## [0.1.0]

- Initial research prototype: Python reference implementation, Rust witness, TLA+ models.
