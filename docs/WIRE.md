# Sigil Wire Protocol — v0 (draft)

Transport for the witness protocol of [SPEC.md](SPEC.md) §5. v0 uses JSON over HTTP/1.1 because it is easy to inspect and has no dependencies. A binary encoding over HTTP/2 or QUIC is planned for the Rust witness (Phase 2), carrying the same messages.

Nothing a witness sends is trusted. Clients verify votes, seals, charters and proofs exactly as they do in-process. Before that, the reference client (`RemoteWitness`, `RemoteStandby`) treats each of the following as no answer (`Unreachable`):

* a reply larger than its cap: 256 KiB for an ordinary call (a STATUS holds at most one vote per generation), 16 MiB for a charter chain or a gossip pull, and 256 MiB for the operator calls, whose snapshots hold every binding a member has;
* an exchange (connect, request, status line, headers and body) not finished within 4 socket timeouts, or 60 for the operator calls. A watchdog shuts the socket down at the deadline, so a trickled status line or header, or endless `100 Continue` lines, cannot hold a client;
* a redirect, which is never followed;
* a body that is not JSON or not `{"ok": …}`. Memory is bounded by the caps alone: no reply is refused for its content's density, since snapshots, mirror logs, proofs and charters carry what clients sent. Parsed JSON can take about twenty times its size, so at most about 5 MiB for an ordinary reply;
* an `ok` result not of the shape the table below gives for that call, for example a vote with a missing or non-integer `gen`, an INFO whose stamp key is not hex, or a FREEZE snapshot that is not an object of lists;
* a malformed error reply, such as a `conflict` whose `vote` is neither a vote nor null. Any error reply to a GET also counts as no answer.

STATUS votes that are not vote objects are dropped, beyond the first 256 too, and a gossip pull keeps only well-shaped collections. So one Byzantine witness within *f* looks, at worst, like one that is down. A standby member asks every member for a heartbeat at once, so a member that stalls its reply never delays hearing the others. The Rust standby member's probe reads at most 64 KiB, within the same 4-timeout deadline.

A wallet trusts by default only its home and the constellations its directory names (`RemoteNetwork.configured()`), and a client learns only the chain of a constellation it asks about (`GET /v0/charters/<cid>`). It never trusts a chain merely because a witness served it: gossip admits any valid genesis chain from anyone, so an outsider could otherwise plant a constellation whose every key it holds.

## Calls

| Method | Path | Body | `ok` result |
|---|---|---|---|
| GET | `/v0/info` | — | `{pk, constellation, version, frozen, stamps: {n, e} \| null, features, desk}`; `features` lists protocol features the daemon understands (`"checkpoint"`, SPEC §5.7); a daemon from before compaction has no such key; `desk` is the stamp desk the witness advertises ("Stamp desk" below), or `null`; a daemon from before the desk has no such key and counts as having none |
| GET | `/v0/charters` | — | `{cid: [charter, …]}`: every charter chain the witness knows |
| GET | `/v0/charters/<cid>` | — | `[charter, …]`: the chain of constellation `cid`, `[]` if unknown. Clients ask for the chains they are configured with this way, since gossip admits any valid genesis chain, so `/v0/charters` can grow past what a client reads |
| POST | `/v0/spend` | `{request}` (SPEC §5.1; `request.mirror` carries the mirror acks a version with a successor committee needs, §5.5) | vote |
| POST | `/v0/release` | `{sigil, proof}` (SPEC §5.2) | new generation (int) |
| POST | `/v0/status` | `{sigil}` (SPEC §5.3) | `{gen, tid, votes}`; `rejected` ("witness not active") from a witness that has not joined a charter version (awaiting ADOPT), whose "unbound" would otherwise read as a member's answer |
| POST | `/v0/sell_stamp` (admin) | `{blinded: hex}` | blind signature (hex); an operator call, authorised by the admin token or by the scoped stamp token ("Stamps are sold through a desk") |
| POST | `/v0/heartbeat` | `{challenge}`: a string of 1 to 128 characters (SPEC §5.5) | `{constellation, version, witness, challenge, sig}`; only an active, unfrozen witness answers |
| POST | `/v0/settle` | `{settlement}`: a settlement certificate `{header, inputs: [{parcel: {home, lock, salt}, seal}]}` (SPEC §3.12, §5.7), at most 512 KiB encoded, every seal from its home's current version | `{settled: [sigil, …]}`: the inputs living here that the witness held bound to exactly the certificate's binding, now settled (rate limited like every public call) |
| GET | `/v0/bonds` | — | the witness's signed bonds document (below), or `null` if it publishes none |
| POST | `/v0/freeze` (admin) | `{charter, checkpoint?}`: the next charter's body (SPEC §5.4) and, if it carries `checkpoint`, its checkpoint set `[[sigil, gen, tid], …]` (§5.7) | `{sig, snapshot}`; the snapshot leaves out the sigils of the checkpoint set |
| POST | `/v0/adopt` (admin) | `{constellation, version, snapshots: [snapshot, …], checkpoint?}` (SPEC §5.4; `checkpoint` is required when the charter carries one) | `{constellation, version}` |
| POST | `/v0/settled` (admin) | `{}` | `{settled: [[sigil, gen, tid], …], checkpointed: [[sigil, gen, tid], …]}`, sorted by sigil (SPEC §5.7) |

Every reply is one JSON object:

* success (HTTP 200): `{"ok": result}`;
* failure: `{"error": kind, "message": str, "vote": vote | null}`. `kind` is one of the following:
  * `conflict` (HTTP 409). The sigil is already bound to another transition at that generation, and `vote` holds the existing vote.
  * `rejected` (HTTP 403). The request was well formed but refused, for example because the lock was not satisfied or the stamp was missing. A client over its rate limit gets `rejected` with HTTP 429, the message `rate limited` and a `Retry-After` header (seconds), before the call runs (see "Admission control").
  * `bad_request` (HTTP 400). The request was malformed.
  * `internal` (HTTP 500). Also what the Python daemon answers when it cannot store a state change (for example a full disk): nothing was stored and no vote left, and the next request is served normally once the write works again. The Rust daemon does not answer in that case: it aborts the process (its commit failed, so memory is ahead of the disk) and the client sees a dropped connection until the supervisor restarts it.

Big integers (RSA stamp values) are lowercase hex strings. Request bodies are capped at 1 MiB (the admin calls: 256 MiB, read only after the token is checked; `sell_stamp` stays at 1 MiB even then, since it needs nothing more). Within that, a SPEND's authorisation `{home, lock, salt, unlock, header}` is at most 32 KiB encoded, a sigil is newly bound only below generation 16, and a RELEASE's death proof is at most 128 KiB (SPEC §5.1, §5.2): anything larger is `rejected` and changes nothing, so no request can make a witness store more than about its own size. A witness handles its calls one at a time and persists state before it answers (SPEC §5). An unlock carries at most 64 equivocation proofs (SPEC §3.5), so one lock evaluation verifies at most 64 of them, far fewer than the ~1,400 a 1 MiB body could hold.

**Portable JSON.** Both daemons refuse (`bad_request`) a request body that is not *portable*: every integer in [−2¹²⁷, 2¹²⁷), no `NaN`/`Infinity` and no float out of range, no string or key holding a lone UTF-16 surrogate, and no value nested more than 256 levels under the body (the admin calls: 272). The Rust parser cannot represent anything else, so the reference refuses it too: a witness of either kind never binds, releases or stores what one of the other kind could not read back from a handover. A FREEZE or SUCCEED snapshot from a Byzantine predecessor may still hold such values; the reference client (`RemoteWitness.freeze`, `RemoteStandby.succeed`) drops every entry that would not be portable inside an `/v0/adopt` or `/v0/standby` body (`portable_snapshot`) before relaying it. Such an entry can never verify, and relaying it would make every adopter refuse the whole handover.

## Rotation

FREEZE is irreversible, so `/v0/freeze` and `/v0/adopt` are operator calls. They need `Authorization: Bearer <token>`, where the witness reads the token from `--admin-token FILE`. A witness started without one refuses them (`rejected`), and so does a request with a wrong token.

* `freeze` answers the witness's signature on the charter body and its evidence `{sigil: log ‖ [{kind: "vote", vote}, …]}`. The witness freezes for exactly one successor: asked again for the same body it answers the same, and for any other it answers `rejected`. A frozen witness never votes or releases again, also after a restart.
* `adopt` runs once, on a witness that has joined no charter version. A retry for the version it adopted answers the same; anything else is `rejected`. The witness must already know the charter `version` (send it by `/v0/gossip` first), and must be a member, else `bad_request`. Malformed parts of a snapshot are skipped, like any other unverifiable evidence, and a sigil left with no verifiable entry gets no record.
* **Checkpoints** (SPEC §5.7). A charter body may carry `checkpoint`: `H("checkpoint", S)` of a checkpoint set `S` (a list of `[sigil, gen, tid]`, sorted by sigil, distinct sigils). `freeze` then needs `S` in the request and answers `rejected` unless every entry matches a record the witness holds settled and every record it holds checkpointed is in `S`; `adopt` needs `S` and answers `rejected` without the exact set. A body without `checkpoint` is hashed as before; `checkpoint` is sent only when the charter has one, so a rotation without settlements reaches older witnesses unchanged. Every member of the next version (and of its committee) must be upgraded before a rotation that carries a checkpoint: an older daemon would adopt such a charter and ignore the set (SPEC §5.7). `RemoteNetwork` checks the `features` each new member announces in `/v0/info`, but that is the daemon's own claim. Never downgrade a witness or standby daemon to a build without checkpoints once its store holds a settled or checkpointed record (store format 2): current Python builds refuse such a store, but a Rust build from just before compaction opens it silently and would treat a checkpointed record as an ordinary binding with no evidence.
* **First start is explicit.** A daemon never creates its own store: `run` and `standby` start only from a store made by `init-store` (both daemons, the same flags) and refuse a missing, empty or foreign one before opening a listener (`--require-existing-store` is accepted and does nothing). `init-store` writes the key, the join and finally an `init` entry `{role, pk, constellation, join}` binding the store to its key, constellation and role (`join` is `genesis`, `adopt` or `wait`); it is idempotent and refuses a store of another key, constellation, role or join mode. A store from before the entry counts as initialised when it holds a joined identity. See OPERATOR_TESTNET "Lost store".
* `init-store` joins version 0 directly. A witness for a later version is initialised with `init-store --adopt` (both daemons): it votes on nothing until ADOPT, and keeps waiting across restarts. Plain `init-store` refuses a constellation that has rotated. (`run --adopt` is accepted and does nothing.)

`RemoteNetwork.rotate(cid, new_urls, admin_token, compact=True)` drives a rotation like `Network.rotate`: it first asks every member for `/v0/settled` and offers the current checkpoint set plus every entry all answering members hold settled (never entries only some hold: those members would refuse to freeze) (a member that does not answer, or an older witness without the call, counts as holding nothing settled); every reachable member freezes for the next charter and signs it; signatures that do not verify are dropped with their evidence; with a quorum, the new chain is gossiped to old and new members, and every new member adopts the union of the signers' evidence. A re-used key whose old process did not sign is left waiting (`RotationIncomplete`), because it must bring its own votes. Every witness and standby member keeps the charter chains it learns (by gossip, ADOPT or STANDBY) in its store (`charter` entries) and merges them into its registry file's chains at start, so a member restarted before its registry file holds the new chain still knows its own version; operators should still add the new chain to their registry files (fresh processes, and proofs and fork evidence learned by gossip, are not persisted).

## Succession

A standby member of a successor committee (SPEC §5.5) is served like a witness (same replies, caps and admission control), by `python -m sigil.witnessd standby` or `sigil-witness standby`:

| Method | Path | Body | `ok` result |
|---|---|---|---|
| GET | `/v0/info` | — | `{pk, role: "standby", constellation, version, fenced, dead, frozen: false, stamps: null}` |
| GET | `/v0/charters`, `/v0/charters/<cid>`, `/v0/proofs`; POST `/v0/gossip` | as for a witness | as for a witness |
| POST | `/v0/mirror` | `{request}`: a SPEND request plus the `version` it is for | mirror ack `{constellation, version, member, sigil, gen, tid, sig}` |
| POST | `/v0/note_release` | `{sigil, entry}`: a release entry `{kind: "release", gen, tid, header, proof}` for a binding it holds | `true` if new, `false` if held already |
| POST | `/v0/status` | `{sigil}` | `{bindings: [[gen, tid], …]}`: every binding of the sigil in its mirror log (holders ask before releasing a pledge, SPEC §4 rule 3) |
| POST | `/v0/standby` (admin) | `{constellation, version, snapshots: [snapshot, …], checkpoint?}`: the handover of a later version, with its checkpoint set if its charter carries one | `{constellation, version}` |
| POST | `/v0/succeed` (admin) | `{charter, sigs?, checkpoint?}`: the next charter's body, the members' signatures on it for a cooperative rotation, and its checkpoint set (it must keep every entry of the version's own set, and equal it for a dead-man takeover, SPEC §5.7) | `{sig, snapshot}`: its signature and its mirror log minus the checkpointed sigils |
| POST | `/v0/settled` (admin) | `{}` | `{settled: [], checkpointed: S}`: the version's checkpoint set |
| POST | `/v0/probe` (admin) | `{urls?}`: member URLs to challenge now (default: `--members`) | `{answered}`: how many valid heartbeats came back |

* Clients collect acks before they ask witnesses to vote: one ack per standby member for the `(constellation, version, sigil, gen, tid)` of the request, and the acks serve every witness of the version. A witness of a version with a committee refuses to create a vote without acks from a quorum of the committee (`rejected`, nothing stored); it checks at most one ack per member. MIRROR refuses an authorisation over 32 KiB, a new binding at generation 16 or above and a fifth transition of one `(sigil, gen)` (SPEC §5.5).
* `--members URL …` and `--probe-every S` make the standby member challenge the members of its version for heartbeats in the background (`--probe-every` 60 in a deployment). The Rust standby heartbeat client requires each member URL to be a root `http://host:port` or `https://host:port` origin (or bracketed IPv6); startup rejects unsupported or malformed URLs. An operator-supplied `/v0/probe` URL is checked the same way. It signs a successor only cooperatively (`sigs` holds a quorum of the version's members' signatures on it) or once fewer than a quorum of members answered during the last `dead_man` seconds and it has stood by that long; a restart starts a new observation window.
* `RemoteNetwork.probe` forwards the directory's member URLs to each standby's `/v0/probe`. It returns a count only when every configured standby answers; a refusal or unreachable standby raises instead of being reported as zero live members. With a Rust standby and a public HTTPS client directory, call its `/v0/probe` without `urls` to use its configured private HTTP `--members` list.
* A standby member signs one successor per version and fences for it (also after a restart): asked again for the same body it answers the same, for any other `rejected`; once fenced it acknowledges and stores nothing for that version. A store made by `init-store --standby` stands by for version 0 at once; for a later version make it with `init-store --standby --wait` and send the handover with `/v0/standby`. `standby`, `succeed` and `probe` are operator calls (`--admin-token FILE`), never rate limited.

`RemoteNetwork(directory, committees={cid: [standby URL, …]})` sends acks with every payment. `RemoteNetwork.succeed(cid, new_urls, admin_token, committee_urls=…, dead_man=…)` drives a dead-man takeover in two phases: it first reads `dead` from each standby member's `/v0/info` and sends SUCCEED only if a quorum reports the version dead (a member that signs fences at once, so a minority must never be asked alone; a successor body some member signed must be completed, never abandoned); then each standby member signs the next charter only if the dead-man condition holds for it; with a quorum, the new chain is gossiped, the new members adopt the signers' mirror logs, and the new committee (if any) enters standby with the same handover. `RemoteNetwork.rotate` of a version with a committee also asks the committee to co-sign, passing the members' signatures as the request. A charter's `successor` clause is set at genesis with `witnessd genesis --committee K … --dead-man S` (both daemons).

## Transport security

Votes, seals and proofs are signed and verified end to end, so TLS is not what makes a payment safe. It protects what signatures do not: the operator token on the rotation calls, a client's choice of witness, and the privacy of who asks about what. Both daemons implement it identically.

**Server TLS.** `witnessd run` / `witnessd standby` (and `sigil-witness run` / `standby`) accept `--tls-cert FILE --tls-key FILE` (PEM; the certificate file may hold the full chain, the key is PKCS#8, PKCS#1 or SEC1). Given both, the listener speaks HTTPS and nothing else, with TLS 1.2 as the minimum version. Giving only one of the two is an error. The handshake of a connection counts against the same connection caps and idle timeout as a plain request, so a client that stalls its handshake is dropped like any other. The certificate is read once at start; a renewed certificate needs a restart.

**Insecure exposure is refused.** A daemon asked to listen on a non-loopback address (`--host`, and `--admin-host` below) without TLS refuses to start with an error naming the address, unless `--insecure-http` is given. Loopback (`127.0.0.1`, `::1`, `localhost`) without TLS stays allowed, for tests and a local testnet. `--insecure-http` exists for a deployment that terminates TLS in front of the daemon (a reverse proxy or a service mesh); it is never a default. It is a refusal, not a rewrite: the daemon never falls back from TLS to plain HTTP.

**Client verification.** A client that is given an `https://` URL verifies the server certificate against its trust roots and checks that it covers the host in the URL (a DNS name or an IP address in the certificate's subjectAltName). There is no option to skip verification. The trust roots are the system's by default; `cafile` (`RemoteWitness`, `RemoteStandby` and `RemoteNetwork` take it, as a path or as PEM text) replaces them with one CA bundle, which is what a constellation with its own CA wants. A failed verification is an unreachable witness, like any connection failure. Redirects are never followed, so a certificate error cannot be steered around.

**Directory `ca`.** The network directory may carry an optional top-level `"ca"`: the path of a CA bundle (relative paths are relative to the directory file) or PEM text itself (anything containing `-----BEGIN`). It becomes the `cafile` of the `RemoteNetwork` built from the directory (`RemoteNetwork.from_directory`). Without it, system trust applies.

**Admin separation.** The operator calls are the ones marked `(admin)` above: `freeze`, `adopt`, `settled` and `sell_stamp` on a witness, `standby`, `succeed`, `probe` and `settled` on a standby member. By default they are served on the main listener, authorised by the bearer token (unchanged, for compatibility). With `--admin-host H --admin-port P` the daemon opens a second listener (same TLS settings) and serves the operator calls only there: on the main listener they are answered `403 rejected` ("operator calls are served on the admin listener only") before the token or the body is read, even with a valid token. The admin listener serves `GET /v0/info` (so a client can identify the member) and the operator calls, and answers anything else `404 bad_request`; the bearer token is still required for every operator call and `--admin-token` is required with `--admin-port`. The intent is a loopback or private-network address. `--admin-host` defaults to `127.0.0.1`; `--admin-port 0` picks a free port. A client reaches it with `admin_url` (`RemoteWitness`, `RemoteStandby`) or, for a whole network, the directory's optional `"admin": {"<witness url>": "<admin url>"}` map: operator calls for a listed URL go to its admin URL, everything else to the public one.

**Standby probes.** Both standby implementations probe `http://` and `https://` members (`--members`). Certificates of `https://` members are always verified, against `--ca-file` when given and the system trust roots otherwise. Plain `http://` members must be on a protected private network or loopback.

## Admission control

A witness on the open network must not serve every request of every client (SPEC §5.6). Both daemons apply these rules, with the same defaults:

* **Rate limit.** Each client has a token bucket of `--rate-burst` tokens (default 100) that refills at `--rate-limit` tokens per second (default 20). Every call costs one token, except the rotation calls, which are refused before their body is read unless they carry the admin token. A call with no token left is answered HTTP 429 (`rejected`, `rate limited`, `Retry-After`) and never reaches the witness, so it changes no state. A client is an IPv4 address, or an IPv6 /64 (one subscriber usually holds a whole /64). At most 65,536 buckets are kept; the least recently seen is forgotten first, which only ever gives that client a full bucket again.
* **Default.** The limit is on when the daemon listens on a non-loopback address (`--host 0.0.0.0`, a public address, a hostname other than `localhost`) and off on loopback, so tests and the local testnet (`testnet/`) run unlimited. `--rate-limit 0` turns it off anywhere; `--rate-limit R` turns it on anywhere. The Docker testnet (`docker-compose.yml`) listens on 0.0.0.0 inside its containers but publishes on 127.0.0.1 only, so it passes `--rate-limit 0`.
* **Connections.** At most 256 connections are open at once, and, with a rate limit, at most 16 from one client; a connection over a cap is closed unread. A connection whose client sends nothing (no request, or a stalled body) or accepts nothing for 30 seconds is closed (the Rust witness gives a request body 30 seconds in all, and an authorised ADOPT body unlimited time).

Why a rate limit and not stamps by default: stamps (SPEC §3.10) price attention, and each sale costs the witness an RSA signature, so selling them needs a payment, which the witness neither sees nor checks. A per-client bucket needs no payment system and bounds what one address can make a witness do. It does not stop an attacker with many addresses; a deployment that can take payment should also require stamps (`--stamps`) and sell them through a stamp desk (next section), and put the witness behind a network-level filter. A reverse proxy in front of a witness makes every client the proxy's address; give the proxy its own limits and run the witness with `--rate-limit 0`.

**Stamp key recovery.** Back up `<store>.stamps.json` with the witness store: losing it invalidates stamps already sold. Both daemons pin its public key in store format 3 when `--stamps` first starts, then refuse startup if the sidecar is missing or changed. Older daemons refuse format 3, so they cannot silently rotate the key after a rollback. `init-store --stamps` creates and pins the key for a new witness; an existing store without a sidecar requires `run --init-stamps` to enable stamps for the first time. Stores from before key pinning adopt an existing sidecar on their next stamped start; if that sidecar was lost, restore the original before starting. Use `--init-stamps` only when that store has never sold stamps; a store with redeemed stamps refuses this flag.

## Stamps are sold through a desk

`/v0/sell_stamp` is an operator call: it is refused (`rejected`, HTTP 403) unless the request carries a bearer token (`Authorization: Bearer <token>`) that is either the admin token (`--admin-token`) or the *stamp token* (`--stamp-token FILE`, same file format: the token, one line). The stamp token opens `sell_stamp` and nothing else: with it `freeze`, `adopt` and `settled` are still `rejected` ("bad admin token"). A daemon with neither token answers every operator call `rejected` ("admin calls are disabled on this witness (no admin token)"). The token is checked before the body is read and compared in constant time against every token that applies to the call. `sell_stamp` is not subject to the rate limit (it is authorised, like the other operator calls) and its body is capped at 1 MiB. With an admin listener (`--admin-port`) it is served only there, like the other operator calls.

A daemon started with `--stamps` and neither token refuses to start ("--stamps needs an admin or stamp token: stamps are sold only through the desk"), so no witness can sell stamps to the public by accident.

The witness advertises its desk with `--desk-config FILE` (requires `--stamps`): a JSON object with exactly the keys `url` (where buyers reach the desk, `http://` or `https://`), `pk` (the desk's Ed25519 public key, 64 lowercase hex characters), `asset` (the asset id the price is in), `amount` (the price of one stamp, a positive integer) and `max_batch` (1 to 1024). `GET /v0/info` returns it as `desk`, or `null`. A client treats a `desk` of any other shape as no desk. The desk checks at start that its own configuration equals what the witness advertises, so a buyer can trust the advertised price and desk key as much as it trusts the witness's key. The stamp public key a buyer uses always comes from the witness's `/v0/info`, never from the desk.

## Stamp desk

The desk (`python -m sigil.deskd`) is a separate process, one per stamp-selling witness, that holds an ordinary wallet and the witness's stamp token. It sells stamps for a Sigil payment and uses the same envelope as the witness calls (`{"ok": result}`, or `{"error", "message", "vote": null}`), with these additions: HTTP 503 with kind `rejected` and `"retryable": true` for a condition that clears by itself (the request can be repeated unchanged), and `"retry_after"` (seconds) on a refused starter request. Bodies must be portable JSON, at most 16 MiB for `purchase` and 64 KiB for the others. The desk applies the admission control above (rate limit and connection caps) to its own listener and can serve TLS (`--tls-cert`, `--tls-key`).

| Method | Path | Body | `ok` result |
|---|---|---|---|
| GET | `/v0/desk/info` | — | `{pk, witness_pk, constellation, stamp_key: {n, e}, price: {asset, amount}, payment_home, max_batch, quote_ttl, trusted, starter: {count, window} \| null}`; `trusted` lists the constellations whose coins the desk accepts as payment |
| POST | `/v0/desk/quote` | `{purchase_id, count}`: `purchase_id` is 64 lowercase hex characters chosen by the client, `count` an integer from 1 to `max_batch` | `{purchase_id, count, asset, amount, address: {home, lock, salt}, expires, desk, sig}`: `amount = count * price.amount`; `sig` is the desk's Ed25519 signature (domain `desk-quote`) over `{purchase_id, count, asset, amount, sigil, expires}` with `sigil` the sigil of `address`. The same `purchase_id` and `count` return the same quote; another `count` is `conflict` (HTTP 409) |
| POST | `/v0/desk/purchase` | `{purchase_id, payment: {dossier, refs}, blinded: [hex, …]}`: `blinded` holds exactly `count` distinct integers in `(0, n)`; `refs` may list outputs for other desks, the desk acts only on the one addressed to its quote | `{purchase_id, signatures: [hex, …]}`, in the order of `blinded`. A replay returns the same list; a different `blinded` for a bound `purchase_id` is `conflict` |
| POST | `/v0/desk/starter` | `{blinded: [hex, …]}`: 1 to `starter.count` values | `{signatures: [hex, …], remaining}`; `rejected` ("starter allowance used", with `retry_after`) beyond the quota of the client's address per `window` |

A purchase passes through `quoted`, `paying`, `paid` and `delivered`, each written to the desk's database (`desk.db`, SQLite, synchronous) before the next step, so the desk can be killed at any point and the buyer repeats the same request. The checks of `purchase`, in order: shape and size (`bad_request`); the quote exists (`rejected` "unknown purchase"); a delivered purchase answers at once if `blinded` matches the stored binding, else `conflict`; the quote has not expired, unless the payment was already taken (`rejected` "quote expired"); the payment holds an output addressed to the quote (`rejected` "payment not addressed to this quote"); the payment is within the limits (the wallet policy `Limits` of the validator: at most 2000 transitions the desk does not hold yet, the validator's bounds on charter chains and versions, inputs, outputs and votes per seal, and no more seals than inputs; `rejected` "payment too large"); the parcel verifies without the desk taking custody and matches the quote exactly in asset, amount, home and lock (`rejected` "payment does not match the quote"; an invalid dossier is `rejected` "invalid payment: …"); the desk binds `blinded` to the purchase, receives the parcel with deep confirmation and saves its wallet; only then does it ask the witness to blind-sign each value. If the parcel's home cannot be reached, or the witness does not answer, the reply is 503 `retryable` and the purchase stays where it was. Blind RSA signing is deterministic, so a purchase signed twice returns identical signatures and a payment is never charged twice. A payment cannot buy two batches: the quote's address is used once. The desk reads at most 64 MiB of purchase bodies at a time; beyond that it answers 503 `retryable` "busy" and closes the connection. The desk forgets the keys of quotes that were never paid once they are long expired. A buyer does not pay a quote with under 60 seconds left, nor a coin whose whole history touches a constellation outside the desk's advertised `trusted` set and the payment home; both are checked before anything is paid.

A buyer records the order (`purchase_id`, serials, blinding factors, the quote, and the transaction id of its payment) in its wallet before each request leaves, verifies the quote's signature under the desk key the witness advertises and its terms against the advertised price, pays, and unblinds the signatures; a signature that does not make a valid stamp under the witness's key is an error. `sigil.cli buy-stamps` does this (SPEC §3.10); a lost reply is repaired by running it again.

## Client behaviour

* A witness that cannot be reached counts as crashed. It does not vote, and it can never be assumed to hold no vote (see the wallet's `unpledge_if_unbound`).
* A request may be delayed in flight and reach a witness after the client gave up on it. Witnesses refuse to newly bind on an authorisation whose `unlock.expires` has passed (SPEC §5.1), so a wallet releases a failed pledge only after `expires` plus a clock-skew margin, and only if every current member answered STATUS with no binding or vote for it (SPEC §4 rule 3).
* Constellation sizes come from the verified charter, never from how many witnesses answered.
* Charter chains fetched from witnesses are verified against the constellation id (SPEC §3.7) before use. Invalid or forked chains are ignored.
* A `rejected` reply with HTTP 429 means "not now": the reference client raises `Rejected("rate limited")`, like any refusal, and the witness counts as not having voted.

## Gossip

Charter rotations (SPEC §3.7) and equivocation proofs (SPEC §3.8) are public facts that every participant needs. Each one verifies on its own, so they spread by anti-entropy gossip and need no ordering. Witnesses store and serve what they are given. Clients (wallets, or daemons acting for witnesses) run the rounds.

| Method | Path | Body | `ok` result |
|---|---|---|---|
| GET | `/v0/proofs` | — | `{proofs: [proof, …], forks: [fork, …]}`: everything the witness holds |
| POST | `/v0/gossip` | `{charters?: {cid: [charter, …]}, proofs?: [proof], forks?: [fork]}` | `{charters, proofs, forks}`: how many items were new and verified |

* `proof` is `{a: vote, b: vote}` (SPEC §3.8). Only the signed vote fields and `sig` are kept.
* `fork` is `{constellation, prefix: [charter, …], a: charter, b: charter}`. Here `a` and `b` are different charters for version `len(prefix)`, and each is signed by a quorum of `prefix[-1]`. Quorum intersection means at least one member of that version signed both, so a fork shows that the old quorum signed two successors.

**Admission.** Every item is verified before it is stored. Items that fail are dropped silently, and the counts in the reply show what was accepted.
* A chain is accepted only if `Registry.add_chain` accepts it, which means it verifies from the cid and extends the known chain. A chain whose bodies match the known chain but whose signature subsets differ is treated as the same chain, not as a fork. A chain that diverges is never adopted. If both branches verify, the divergence is stored as fork evidence, one item per constellation.
* A proof is accepted only if `verify_equivocation(proof, registry)` holds: the accused key belongs to the charter versions the receiver knows (`a.constellation`/`a.version` and `b`'s). The receiver keeps one proof per witness key.
* A fork is accepted only if both branches verify against the shared prefix. The receiver keeps one fork per constellation, and at most 10 000 forks in all (anyone can fork a constellation whose keys they minted).

On a witness, gossip uses the witness's own charter registry, so a verified rotation is served from `/v0/charters` straight away. Gossip state is not persisted, because it can be learned again from peers.

**Round** (`gossip_round(network, store)` in `sigil/gossip.py`):
1. Pull `/v0/proofs` and `/v0/charters` from every reachable witness.
2. Admit what was pulled, in this order: charters, then forks, then proofs. That way a proof against a member of a rotation learned in the same round is not dropped.
3. Push to each witness the longer chains, proofs and forks it lacks, in batches within the caps.

A wallet builds its store as `GossipStore(network.registry)`, so newly learned charters reach its `TrustPolicy`. It then calls `store.apply(wallet.policy)` to convict every proven equivocator, and from then on that witness's votes no longer count toward seals. `equivocations_in(votes)` extracts proofs from any votes the wallet sees, such as STATUS replies or death proofs. The reference wallet does so itself (`Wallet.note_votes`): the votes of every STATUS reply, of the seals it receives and of the seals and conflicts of its own spends go into a bounded index (100 000 votes), the first proof per witness is kept in `state.json` (`proofs`) and convicts the witness. `cli gossip [--scan N]` runs a round for a wallet; `--scan` first asks the witnesses about the input sigils of the last N transitions the wallet holds, so a witness that showed one vote to a payer and another to someone else is caught. Detection needs someone to see both votes: an equivocator whose victims never compare notes is not caught.

**Caps.** A message holds at most 64 charter chains, 1024 versions per chain, 64 proofs and 16 forks, within the 1 MiB body limit. A message over any cap is refused as a whole with `bad_request`. A charter names at most 128 witnesses and encodes to at most 64 KiB (SPEC §3.7); a chain holding a larger one does not verify, so it is dropped like any invalid item. A store accepts at most 10 000 new constellations, while extensions of known constellations are always accepted. A client reads at most 16 MiB from one witness per pull. If a witness holds more chains than that, the client asks for the chains of the constellations it is configured with one by one (`GET /v0/charters/<cid>`).

**Threats.**
* *Spam.* Genesis charters need no signatures, so anyone can mint constellations. The constellation cap bounds how many, the charter caps how large each version is (before them, one message registered a 14,000-witness charter), and the rate limit how fast. Proofs against keys outside every known charter are refused, so throwaway keys cannot grow the store. Verification costs at most the signatures that fit in one 1 MiB body.
* *Forgery.* Every item is checked against signatures that chain back to the cid or the vote key. A forged chain, proof or fork is dropped and never forwarded, because only stored items are served.
* *Withholding.* A witness can refuse to serve or forward what it knows. A fact reaches a participant as long as one honest path exists to that participant. Clients pull from every witness, and any single honest relay is enough.
* *Forks.* The first branch seen is kept, so different participants may hold different branches of a forked constellation. Fork evidence then spreads to all of them. A fork proves that the quorum of the forked-from version is compromised, and `fork_signers(fork)` names the keys that signed both branches. Holders should stop trusting that constellation. This is a policy decision, and gossip does not make it automatically. Signing two charters is not a §3.8 vote equivocation, so it does not unlock an `equivocation(witness)` bond.
* *Staleness.* Until a participant learns a rotation, it counts votes against the older charter. Seals made under older versions stay valid (SPEC §9 covers long-range forgery and deep confirmation), so delayed gossip affects liveness, not safety.

## Bonds

A witness may publish the witness bonds that back it (docs/design/BONDS.md). The document is *discovery*, never evidence: a holder re-derives every fact from the bond parcel (its lock names the witness, its history proves it exists, a STATUS quorum proves it is unspent), so a wrong or missing document costs convenience, not safety.

`GET /v0/bonds` replies `{"ok": doc}`, or `{"ok": null}` when there is no document. Both daemons serve the file named by `--bonds FILE` **byte for byte** (surrounding ASCII whitespace trimmed) inside `{"ok":` ... `}`, re-reading it on every request, so a bond can be added or rolled over with no restart; a file that is missing, larger than 4 MiB, or not a JSON object is served as `null`. The witness does not parse or trust the document. A client reads at most 4 MiB + 1 KiB.

```json
{"manifest": {"witness": "<pk>", "constellation": "<cid the witness serves>", "seq": 7, "issued": 1780000000,
              "bonds": [{"home": "<cid>", "ref": {"tx": "<tid>", "i": 0}, "asset": "<id>", "amount": 50000, "unbond_time": 1795000000}]},
 "sig": "<Ed25519 by the witness key over the manifest, tag 'bonds'>",
 "dossier": {"transitions": {}, "seals": {}, "charters": {}}}
```

* `sig` is `KeyPair.sign("bonds", manifest)`. It shows that the witness's own key stands behind the listing; it says nothing about whether a bond is good. At most 16 entries; `asset`, `amount` and `unbond_time` are hints (verification uses the parcel).
* `dossier` carries the history of every listed `ref` (`Dossier.ancestry`).
* `seq` rises with every edit. A client remembers the highest `seq` it has seen per witness (wallet `state.json`, `bond_seqs`) and refuses a lower one.
* `witnessd bonds-sign --key KEY --constellation CID --bond TID:I [--bond ...] --dossier FILE --out bonds.json` writes the document (its `seq` is one more than the file's, if it exists).

**Auditors** (`python -m sigil.auditor run`, not a witness) serve `GET /v0/audit/info` -> `{pk, payout: {beneficiary: {home, lock}, claimer_bps}}` and `POST /v0/audit/sign` with `{bond: {ref, dossier}, proof, header, body, expires}` -> `{sig}`, the auditor's signature over `unlock_message(bond sigil, tid, expires)`. It signs only a claim that spends exactly the bond, pays `floor(amount * claimer_bps / 10000)` to the claimer and the rest to the beneficiary's `{home, lock}` (a fresh salt per claim), expires within the next hour, accuses the bond's witness with a proof about a charter it knows (`verify_equivocation(proof, registry)`), and is the first transition it ever signed for that bond (kept durably).

**Proofs and charters.** `verify_equivocation(proof)` checks two valid conflicting votes and nothing else, because a lock cannot know any charter. With a registry (`verify_equivocation(proof, registry)`) both votes must also name a `(constellation, version)` charter that lists the accused witness. `TrustPolicy.convict`, `GossipStore.add_proof`, `Wallet.add_proof` and the auditor pass one, so an operator cannot convict, or have an auditor pay for, a witness on a constellation it invented.

## Files

**Network directory**: how a wallet finds witnesses, and the standby members of a home that has a successor committee (SPEC §5.5), from which a wallet collects mirror acks before witnesses will vote.
```json
{"constellations": {"<cid>": ["http://host:port", "..."]},
 "committees":     {"<cid>": ["http://host:port", "..."]}}
```
`committees` is optional. Optional top-level `"ca"` and `"admin"` entries are described under "Transport security"; a directory without a `"constellations"` key may carry them next to its constellation ids (they are the only non-list values).

**Charter registry**: the verified charter chains a participant starts from.
```json
{"<cid>": [{"body": {...}, "sigs": {...}}, "..."]}
```

## Reference implementation

`sigil/server.py` provides:
* `WitnessServer`, which serves one `Witness` over HTTP, and `StandbyServer`, which serves one standby member (`sigil.succession.Standby`);
* `RemoteWitness` and `RemoteStandby`, clients with the same interfaces as `Witness` and `Standby`;
* `RemoteNetwork`, which has the same interface as the in-process `Network`, so `Wallet` runs unchanged against a real network.

`tests/test_wire.py` runs payments, swaps, stamps, conflicts, deep confirmation and crash tolerance over real HTTP, `tests/test_rotation_wire.py` runs rotations, and `tests/test_succession_wire.py` successions.

The Rust witness (`rust/sigil-witness`) serves every call above with the same semantics, and `sigil-witness standby` every standby call. `bench/interop.py` checks this with the Python wallet against Rust witness processes and mixed Rust+Python constellations, including rotation, stamps, gossip, and a dead-man takeover of a mixed home by a mixed committee.
