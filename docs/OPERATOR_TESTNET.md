# Independent operator testnet: readiness runbook

This is a checklist for a **testnet with no real value**. It describes what an
operator must arrange around the current witness daemon; it is not a deployment
template or a claim that the protocol is ready for public funds. Start with the
[local multi-process testnet](../testnet/README.md) to learn the commands.
The repository's [Docker Compose file](../docker-compose.yml) is a local fixture:
one volume holds *all* witness keys, and its witnesses disable rate limiting.
Do not publish those containers on an open network. For one operator's one
witness (TLS, admin listener, supervised restarts) start from the
[deployment templates](../deploy/README.md) instead.

## Before inviting outside operators

1. **Agree on membership and control.** Each witness gets a distinct Ed25519
   key and a distinct operator, host, storage volume and administrative
   credential. Exchange only the `.pub` files for genesis. Check that the
   generated charter contains exactly the agreed public keys and threshold
   before distributing its constellation ID and registry. A second
   constellation should have independent operators too; several witnesses
   controlled by one person are not independent fault domains.
2. **Plan the network boundary.** Both daemons terminate TLS themselves
   (`--tls-cert FILE --tls-key FILE`, PEM; see
   [transport security](WIRE.md#transport-security)) and refuse to listen on a
   non-loopback address without it, unless `--insecure-http` says TLS ends in
   front of them (a reverse proxy or mesh you operate; never use the flag to
   silence the refusal). Publish `https://` URLs in the client directory only
   after testing them from another host: clients always verify the certificate
   chain and host name, against the system trust roots or, for a constellation
   with its own CA, the directory's top-level `"ca"` (a path relative to the
   directory file, or PEM text). There is no option to skip verification.
   Do not send an admin bearer token across plain HTTP.
   Keep the operator calls (`/v0/freeze`, `/v0/adopt`, `/v0/settled`,
   `/v0/standby`, `/v0/succeed`, `/v0/probe`) off the public listener: start
   the daemon with `--admin-host 127.0.0.1 --admin-port P` (plus
   `--admin-token FILE`) and it serves them only there; the public listener
   answers them `403` even with a valid token. Reach that listener through an
   SSH tunnel or a private network, or name it in the directory's `"admin"`
   map so the Python client sends operator calls there. Without an admin
   listener the calls share the public port and are protected only by the
   bearer token (and your network boundary); they are exempt from the request
   rate limit and some can freeze or fence a member.
3. **Isolate state.** Put each private key, admin token and durable store in
   storage readable only by its operator process. Keep the store on persistent
   storage; a vote is written before it is returned. Protect the registry and
   directory against accidental changes, and record the key, constellation ID,
   charter version, store path and public endpoint for each member.
4. **Set an abuse budget.** On a non-loopback bind, the Python daemon defaults
   to 20 requests per second per observed client with a burst of 100. Do not
   pass `--rate-limit 0` to an exposed daemon unless the front end enforces
   its own limits. A reverse proxy can make every request appear to come from
   one address; either apply limits at the proxy, or start the daemon (and the
   stamp desk) with `--trusted-proxy CIDR` for the proxy's address so that the
   `X-Forwarded-For` header the proxy sets names the client (the proxy must
   append the real peer and be the only route to the daemon; see
   [admission control](WIRE.md#admission-control)). Clients themselves never
   use `HTTP_PROXY`-style variables, follow redirects or honour `Alt-Svc`;
   if a proxy is needed it belongs in the network path. The current
   `--stamps` flag does not establish pricing by itself: `/v0/sell_stamp` is
   an operator call (it needs `--admin-token` or `--stamp-token`), and prices
   exist only if you run the stamp desk (`python -m sigil.deskd`, WIRE.md
   "Stamp desk"). Back up each desk's wallet directory and `desk.db` with the
   witness store: the wallet holds the payments received. The local launcher
   (`python -m testnet.up --stamps`) starts one desk per stamped witness the way
   this runbook describes; see "Paid stamps" below.
5. **Agree on recovery before startup.** Back up private keys, wallet data
   and registry material securely. Wallet keys are encrypted at rest when a
   passphrase is given at `init` (`--passphrase-file FILE`,
   `$SIGIL_WALLET_PASSPHRASE`, or a prompt; `--no-encrypt` is for tests).
   `sigil.cli --wallet DIR backup --out FILE` archives a wallet (refusing
   plaintext keys unless told otherwise) and `--wallet NEWDIR restore FILE`
   unpacks it into a new directory. A restore is a snapshot: pledges, parcels
   and addresses made after the backup are unknown to it, so restore only to
   recover from loss and never run the old and the restored wallet together.
   Store the passphrase apart from the archive. A witness store is a safety record, not
   replaceable cache. **Never start a witness with its old key and a missing or
   stale store**: it could sign a conflicting vote. If the store is lost,
   quarantine that key and arrange a rotation while the remaining current
   members still have a quorum. If they do not, stop and investigate; the
   protocol does not promise recovery from a lost quorum.

## A reverse proxy in front

A daemon serves **one request per connection**, takes a `POST` only with a
`Content-Length`, refuses every `Transfer-Encoding` (also chunked) and every
method but `GET` and `POST` ([request framing](WIRE.md#request-framing)). A
proxy must therefore send it whole, length-declared requests. This nginx
configuration does, and `tests/integration/test_reverse_proxy.py` runs it, as
written here, with a wallet payment against Python and Rust witnesses (nginx
1.24). Start the witness on loopback:

```sh
sigil-witness run ... --host 127.0.0.1 --port 7000 \
  --trusted-proxy 127.0.0.1/32 --rate-limit 20 --admin-port 7001 --admin-token /etc/sigil/admin.token
```

and put one `server` block in front of each witness (inside `http { }`):

```nginx
server {
    listen 443 ssl;
    server_name w1.example.org;
    ssl_certificate     /etc/sigil/w1.chain.pem;
    ssl_certificate_key /etc/sigil/w1.key.pem;
    ssl_protocols       TLSv1.2 TLSv1.3;

    client_max_body_size    1m;     # the daemon's limit for a public call
    client_body_timeout     30s;
    proxy_request_buffering on;     # read the whole body, then send it with a Content-Length
    proxy_set_header        Host $host;
    proxy_set_header        X-Forwarded-For $remote_addr;

    location / {
        proxy_pass http://127.0.0.1:7000;
    }
}
```

The operator calls (`--admin-port`) stay off the public address. If they must
pass through nginx, give them their own `server` block on a private address,
with `proxy_pass http://127.0.0.1:7001;`, `client_max_body_size 256m;` (an
ADOPT carries every predecessor's evidence; nginx buffers it on disk) and
`proxy_read_timeout 300s;`.

Pitfalls:

* **Do not switch request buffering off.** With `proxy_request_buffering off;`
  and `proxy_http_version 1.1;` nginx passes a chunked request whose body is
  still arriving on as chunked, and the daemon answers `400`
  "Transfer-Encoding is not supported". Sigil
  clients always send a `Content-Length`, so this shows only with other
  clients. Other proxies must likewise be told to buffer, or to keep the
  length.
* **Set `--rate-limit` yourself.** A daemon on a loopback address has no rate
  limit unless asked for one, and behind a proxy every daemon is on loopback.
* **Set `--trusted-proxy`** to the proxy's address. Without it every client is
  the proxy: they share one rate budget and, with a rate limit, 16 open
  connections. The proxy must set `X-Forwarded-For` to the real peer, as above,
  and be the only route to the daemon.
* **Health checks use `GET /v0/info`.** `HEAD` and `OPTIONS` are answered `405`.
* **nginx's default body limit (1 MiB) refuses a large ADOPT** with `413`
  before the daemon sees it: hence the `256m` in the operator block.
* **Connection reuse to the daemon gains nothing:** it closes after each reply
  (`Connection: close`). An `upstream` block needs no `keepalive`.
* **Across hosts**, the link from proxy to daemon needs its own protection: a
  daemon refuses plain HTTP on a non-loopback address unless `--insecure-http`
  is given, so give it a certificate and use `proxy_pass https://` with
  `proxy_ssl_verify on;`, or run both on one host. (Not tested here.)

## Bootstrap one witness

The steps below use the Python reference daemon. Operators run these on their
own machines; the coordinator collects only public keys. This is a command
outline, not a service manager or TLS configuration.

```sh
python -m sigil.witnessd keygen --out /private/w1.json
# Share /private/w1.pub with the other operators; never share w1.json.
```

`keygen` refuses to replace an existing private key or its `.pub` file in both
the Python and Rust CLIs. If key generation stops after writing the private key,
recover the missing public file offline on the witness host. With the Python
reference installed, this works for keys generated by either CLI.

```sh
python - /private/w1.json <<'PY'
import sys
from sigil.witnessd import load_key, pub_path

key = sys.argv[1]
public_key = load_key(key).pk
with open(pub_path(key), "x", encoding="ascii") as output:
    output.write(public_key + "\n")
PY
```

This derives the public key from the seed and checks it against the public key
recorded in the private file, if present. An existing `.pub` file makes the
command stop without replacing it. For an existing witness, compare the
recovered public key with its entry in the agreed charter. Replacing a witness
key can make its durable store unusable and remove that member from the
constellation.

After all public keys are agreed, create and compare the same genesis registry
and constellation ID. The coordinator can run:

```sh
python -m sigil.witnessd genesis --name orion \
  --keys w1.pub w2.pub w3.pub w4.pub --out registry.json
```

Each operator verifies that registry, sets `CID` to its verified constellation
ID, and runs only their own key and store. First create the store, **once**:

```sh
python -m sigil.witnessd init-store --key /private/w1.json \
  --registry registry.json --constellation "$CID" --store /persistent/w1.db
```

`init-store` writes the witness key, joins charter version 0 and, last, a marker
that binds the store to that key and constellation; it serves nothing and exits.
It is safe to run again after an interruption (it completes what is missing and
does nothing to a store it already initialised), and it refuses a store that
belongs to another key, constellation or role. Then start the witness, now and on
every restart:

```sh
python -m sigil.witnessd run --key /private/w1.json \
  --registry registry.json --constellation "$CID" \
  --store /persistent/w1.db --host 0.0.0.0 --port 7000 \
  --tls-cert /private/w1.crt --tls-key /private/w1.tls.key \
  --admin-host 127.0.0.1 --admin-port 7900 \
  --admin-token /private/w1-admin-token
```

(`sigil-witness init-store` and `sigil-witness run` take the same flags.) Loopback-only deployments behind
your own TLS front end use `--host 127.0.0.1` instead of the TLS flags.
[`deploy/`](../deploy/README.md) has hardened systemd units and a compose file
for exactly this layout, with the token and TLS key as credential files. Its steps (secrets, `init-store`, start,
restart, kill, lost store, preflight) are run end to end by the `containers` CI job, with throwaway
credentials; follow the same order on your host.

**`run` never creates a store.** It starts only from a store that `init-store`
initialised and, before opening a listener, refuses a missing, empty or foreign
one (a different key, constellation or role), in both daemons. This is the default;
the former `--require-existing-store` flag is still accepted and does nothing, so
existing unit files keep working. `init-store` belongs to the one-time bootstrap,
run by hand or by provisioning: never put it in a supervisor's start command
(`ExecStartPre=`, a container `command:`, a restart hook), where it would
re-create a lost store and defeat the check. A store from before the marker
existed is initialised if it holds a joined identity. The check cannot identify a
stale but nonempty backup (an old copy of the store is a valid store that has
forgotten later votes); operators must still protect, back up and quarantine
state as described above.

A witness that joins a constellation that has already rotated (a new member of
version 1 or later, or a re-used key with a new store) is initialised with
`init-store --adopt`: it joins nothing, votes on nothing, and waits, across
restarts, for the `/v0/adopt` call that carries the predecessors' evidence
(`RemoteNetwork.rotate` makes it). Plain `init-store` on a constellation that
has rotated past version 0 is refused for the same reason.

For a successor committee member, run `init-store --standby` once with the same
key, registry, constellation and store flags. A version 0 standby joins
immediately; `init-store --standby --wait` creates a standby that remains
unjoined until `/v0/standby` completes, and keeps waiting across restarts. Then
start it with `standby`, now and on every restart. Both daemons refuse a missing,
empty or foreign standby store before opening a listener, and the same store
protection and backup rules apply.

The token file must hold one line of visible ASCII (no blanks; docs/WIRE.md "Files"). The daemon checks it for
operator calls; it does not provision the file or protect the network. If
rotation will not be exercised, omitting `--admin-token` disables those calls.
Serve the local daemon through the separately configured protected transport.
Create a directory mapping `<cid>` to each operator's reachable `https://`
URL, following [the wire format](WIRE.md#files). A successor committee needs
its own independent keys, stores, endpoints and `committees` entry; see
[succession](WIRE.md#succession). The local Compose fixture has no committee.

Before publishing that directory, run the read-only endpoint check from a
separate host using the agreed registry and the exact directory clients will
receive:

```sh
python -m testnet.preflight --registry registry.json --directory directory.json
```

For a dated evidence file, add `--report-json preflight-report.json`. The
report records the result, redacted error codes, and SHA-256 hashes of the
exact registry and directory bytes it read. A hash is `null` if that file
could not be read. Keep the input files alongside the report for later review;
the report intentionally omits endpoint URLs and public keys. The option does
not change the command's normal terminal diagnostics or exit status.

It validates the registry chain, requires HTTPS URLs, and checks that every
registry and directory JSON object has unique keys, so the recorded inputs are
unambiguous. It checks that every
current witness (and, when configured, standby member) has a unique endpoint
and public key, announces the expected constellation and charter version, and
serves the exact agreed chain. If any charter in the chain uses a checkpoint,
it also requires every current witness and standby member to advertise the
`checkpoint` feature. It exits nonzero and reports each mismatch.
For a local testnet or protected private HTTP transport, pass `--allow-http`.
Without `--require-tls` the check only reads `/v0/info` and
`/v0/charters/<cid>`; it does not test admin access controls, TLS termination
policy, payment liveness, or independent operator control. Run the acceptance
drills below as well.

### Preflight with `--require-tls` (gate A2)

```sh
python -m testnet.preflight --registry registry.json --directory directory.json \
  --require-tls --report-json preflight-report.json
```

In addition to the checks above, every public endpoint must be `https://`
(`--allow-http` contradicts the flag), its certificate chain and host name must
verify (system trust, or the directory's `"ca"`), and an **unauthenticated
operator call on the public endpoint must be refused** (HTTP 401 or 403). The
last check is the one POST preflight sends: `POST /v0/settled` with `{}` and no
`Authorization` header. `settled` is an operator call on both daemons that only
reads, so even a misconfigured server that accepted it would change nothing. A
correct deployment answers 403, with an admin listener ("served on the admin
listener only") or without one ("bad admin token" / no token configured). Run it from a host outside the
operator's network, against the exact directory clients will use. The report
codes are `tls_required`, `certificate_not_verified`, `tls_handshake_failed`
and `public_operator_call_not_refused`. It cannot see that the admin listener
itself is unreachable from outside; test that port with a plain connection
attempt.

Equivalent root URLs (a trailing slash, host case, or an explicit default
port) count as one endpoint; give each member a distinct daemon address.

### Rust standby heartbeat endpoints

The Rust `sigil-witness standby` heartbeat client probes `http://` and
`https://` members (`--members URL ...` with `--probe-every S`, and the URLs
of its admin `/v0/probe` call). For `https://` the certificate chain and host
name are always verified, against the system trust roots, or against the CA
bundle passed with `--ca-file FILE` (which replaces them, as in the Python
standby). A member whose certificate does not verify counts as not answering,
exactly like an unreachable one, which can contribute to a dead-man
observation: give the standby the same CA the wallets use, and check that
`/v0/probe` without `urls` reports `answered` equal to the member count.
Plain `http://` is for private networks or loopback only.
Each URL must be a root origin with an explicit port.

`RemoteNetwork.probe` sends the directory's member URLs to `/v0/probe`. If the
standby's private `--members` addresses differ from the directory's, call that
standby's admin `/v0/probe` without `urls` instead; it uses the `--members`
list and returns `answered`.

## Supported platforms and storage

**Production witnesses: Linux only**, on a local filesystem (ext4 or xfs) with real `fsync`. A witness
answers a vote only after it is durable (SPEC section 5); that holds only if the operating system and
drive honour the flush.

* **macOS is for development only.** On Darwin `fsync` does not flush the drive's cache. The code uses
  `fcntl(F_FULLFSYNC)` for every durability point (witness store, wallet files and their directories,
  key and sidecar files, `init-store`, `restore`), sets `PRAGMA fullfsync` and `checkpoint_fullfsync` on
  the SQLite stores, and the Rust store relies on std's `File::sync_data`, which is `F_FULLFSYNC` on Apple
  targets (redb's Immediate durability). **This has been tested only with a mocked platform, never on a
  Mac**, and `F_FULLFSYNC` is still slow and not honoured by every external drive.
* **Python SQLite stores** (`witnessd`, standby, `deskd`, auditor) request `journal_mode=WAL` with
  `synchronous=FULL` and read both back. If the filesystem refuses WAL (some network and FUSE
  filesystems), they log a warning and use `journal_mode=DELETE` with `synchronous=EXTRA`, which also
  flushes the directory after the journal is removed; it is slower and crash-swept the same way. Any other
  result (`OFF`, `MEMORY`, a weaker `synchronous`, or on Darwin a missing `fullfsync`) makes the daemon
  refuse to start with a one-line message. Do not put a store on NFS or a filesystem mounted with
  `nobarrier`, `sync` disabled or a write cache the drive does not flush.
* The Rust witness has no such setting: redb commits with `fdatasync` on every commit and aborts the
  process if a commit fails.

## Disk exhaustion

A witness never answers a vote it has not stored, so a full disk costs availability, not safety.

- **Python daemon.** A write that fails (`database or disk is full`, an I/O error) is rolled back and
  the request is answered `internal` (HTTP 500); nothing was stored or sent. The next request is
  served as soon as the write succeeds, with no restart. The write-ahead log is checkpointed every
  128 pages (about 512 KiB), so it needs a few hundred KiB beyond the data (about 4 KiB per payment
  seen); with SQLite's default of 1000 pages the log alone could fill a small volume, and a
  checkpoint then could not grow the database file, so the witness never voted again.
- **Rust daemon.** A failed commit aborts the process (exit by SIGABRT, a message on stderr).
  Run it under a supervisor that restarts it (`Restart=always` or similar); it starts on the same
  store once space is back, and a restart on a still-full disk exits again, so alert on a witness
  that is restarting repeatedly.
- **Either daemon.** Alert on free space of the store's volume well before it is full; a witness
  whose store has outgrown its volume cannot be revived by a restart, only by more space. The
  members of a constellation that remain answer meanwhile: with `n` witnesses a payment needs a
  quorum, so a full disk on one member is invisible to wallets and several full disks are an outage.

## A coin the wallet refuses to spend: "already bound to another transition"

The wallet asks the home's witnesses before it signs (SPEC §4 rule 6) and refuses when a member reports a binding or vote for a
transition it holds no pledge for. One faulty member can *invent* such a report. Since the STATUS evidence change (SPEC §4
rule 3b, WIRE.md "STATUS evidence") a witness returns the owner-signed authorisation behind what it reports, and the wallet
drops a report whose evidence does not verify (it is listed in `Wallet.false_reports` and logged as a warning:
`witness … reported … with an authorisation that does not verify`; that member is faulty, treat it as a fault). A report with
**no** evidence still blocks by default, because a witness from before the change has none. **Operator step, once, per
constellation:** upgrade *every* witness (Python and Rust) to a build that returns evidence, check with a plain `STATUS` that
carries `gen` (the reply has an `auths` key), then on each wallet run
`sigil --wallet DIR evidence --require CID`. A wallet in that state sets an evidence-less report aside when at most f members
reported or are silent. Do **not** do this while any member of the constellation is still on an older build: that member's
live binding has no evidence and could be set aside, so the wallet might sign a second transition over a first that can still
seal (no second seal forms, but neither may finish until a death proof). `evidence --allow-missing CID` undoes it. There is no
store migration: older stores keep serving, and records that carry no stored authorisation report none.

## A payment the payee keeps refusing

Two refusals used to be permanent; the reference wallet now clears both by itself, and this is
what it does and what an operator can do when it cannot.

- **"seal lacks a quorum of valid votes"** for a payment whose seal looked fine to the payer. The
  seal counted the vote of a witness that the payee knows to be an equivocator (an equivocation
  proof, `gossip`), and the seal had no spare vote. `receive` asks the home's *current* members to
  vote again for the binding they hold, **with the short seal as evidence** (SPEC §5.1 step 4a), and
  uses the fresh seal. A member that never bound the transition binds it on that evidence even
  though the authorisation expired, so no rotation and no cooperation of the payer are needed; it
  needs the home's members reachable and at least a quorum of members the payee does not discount
  able to vote (every honest member that never voted another transition at that generation can).
  Members running a build from before this rule ignore the evidence, so against a home of such
  members only the old remedy works: a rotation (`rotate`, members adopt the binding), then the
  payee retries `receive`. A payee that still gets the refusal with every member reachable should
  report it: it means a member holds another transition (or a later generation) for the coin, which
  only a payer that signed two transitions can cause. A payer or payee that does not know the proof
  is not affected. The payer lowers the odds: it keeps a seal that lacks a member's vote and asks
  that member again at its next payment and in `release_expired_pledges` while the authorisation
  lives (`Wallet.top_up_seals`).
- **An expired pledge is not released** although every member is reachable. A release leaves a certificate at every
  witness and standby member (SPEC §5.8), so the wallet keeps the pledge while one of them does not sign or does not
  sign that it stored it: a member on an older build (1 to *f* of them; upgrade every witness and standby member, then the wallets),
  a frozen or unreachable one, or one that says it holds the binding. Every standby member counts, as for the witnesses.
- **"deep confirmation failed"** after a dead-man takeover of the payer's home. If a coin's release
  never reached the standby committee, the successor holds the record contested. Only the payer
  has the death proof; its wallet keeps it after spending and shows it again before handing a
  payment over (`pay`), and `Wallet.represent_releases(tids, dossier)` does it on demand. A payee
  whose deep confirmation fails asks the payer to show it again; the payment's seal then settles
  the record. A payer that lost its wallet (and the proof) cannot help; anyone else needs the dead
  transition's header and the votes that kill it (`find_death_proof`) to rebuild one.

## Testnet acceptance drills

Record the results and the charter/daemon version used:

- From a separate host, fetch each member's `/v0/info` and
  `/v0/charters`. Confirm the advertised public key, constellation ID and
  charter version match the agreed registry. Confirm the published transport
  validates its certificate and a request to an admin path without its token
  is refused (`python -m testnet.preflight --require-tls` does both; see above).
- Make payments between independent wallet processes and between at least
  two constellations. On a separately operated client, verify each referenced
  parcel from the public payment file and the independently agreed registry.
  Install the pilot build’s wheel on that client and run
  `python3 -m sigil.verify_payment --registry registry.json payment.json`.
  Compare the reported output references, assets, amounts and homes with the
  expected payment. This offline receipt covers the supplied histories. Use the
  recipient wallet's `receive --deep` flow to confirm live state and take custody.
  Include a failed or timed-out request and its recovery path.
- Kill one witness during payment, restart it on **the same store**, and
  check that earlier votes and payments still verify. Exercise a partition
  and follow the [payment recovery drill](#recover-a-payment-after-quorum-returns).
- Rehearse rotation with real operators and unique tokens, including registry
  distribution after the new charter is signed. A rotation is not complete
  merely because the old members froze: new members must adopt the evidence.
  Practice the partial-rotation recovery below.
  If using succession, test standby mirrors, probes and handover separately.
- Confirm operator processes can be monitored for health and disk exhaustion.
  The reference daemon has no packaged metrics or alerting; the testnet
  deployment must supply and verify these. [`deploy/`](../deploy/README.md)
  has supervision and TLS templates, which are not a substitute for drilling
  your own.
- Run the local drill script (below) on the pilot commit and keep its JSON.

### Local drill script (gates A1 and A4, repo-verifiable parts)

```sh
python -m testnet.drills --out drills.json          # one constellation of 4 witnesses (about 15 s)
python -m testnet.drills --out drills.json --two    # two constellations; the first payment crosses them
```

It starts a local multi-process testnet (loopback HTTP, separate
`sigil.witnessd` and `sigil.cli` processes, wallets with encrypted keys) and
records as JSON, per drill, a pass/fail, the observations and any findings:
payment and repeated receipt; SIGKILL and same-store restart (the restarted
witness remembers its vote, payments continue meanwhile); lost quorum (two of
four witnesses down: the payment stops, writes no file, stays pending, and is
recovered once quorum returns on the same stores, credited once); wallet
backup, restore into a new directory, a payment from the restored wallet,
refused plaintext backups and the wallet lock; and the lost-store check
(below). It exits 0 only if every drill passed and never overwrites an existing
record. It runs on loopback without TLS, with no independent operators, host
or disk failures, rotation or succession, so it evidences the build, not an
operator's deployment.

### Lost store

A witness key started against a missing or empty store is a safety failure: it
has forgotten its votes and could sign a conflicting one, and f such witnesses
double-spend. **Both daemons refuse it by default.** `sigil.witnessd run`,
`sigil-witness run` and their `standby` commands start only from a store that
`init-store` initialised (it carries a marker binding it to the key,
constellation and role), so a missing, emptied or replaced store stops the
daemon before any listener opens, with an error that says why. The drill
(`python -m testnet.drills`, `lost_store_quarantine`) shows it on the local
testnet: the launcher's restart is refused, so is a restart by hand, with or
without the deprecated `--require-existing-store` flag, and no store is created.

What the daemons cannot stop is an operator who runs `init-store` on the lost
path: that makes a new store for the old key, and the witness forgets every
vote it gave. The drill records that as a finding. So the procedure is:

1. A refusal to start with a store error is an **incident**, not a nuisance. Do
   not run `init-store` to "fix" it, do not copy an old backup over the store
   (a stale backup is a valid store that lacks later votes), and do not
   remove the check.
2. **Quarantine the key.** A key whose store is lost must never be started again,
   by any daemon, on any host.
3. Recover by rotation while a quorum of the current members remains: the
   constellation adopts a new member (a new key, or the old key with a new store)
   that is initialised with `init-store --adopt` and receives its evidence by
   ADOPT. If more than n - q members lose state there is no recovery.

The local launcher (`testnet.up`) runs `init-store` only the first time it starts
a witness and records that, so later restarts rely on the daemon's refusal.

### Recover a payment after quorum returns

Use two test wallets in different constellations. Before the drill, record each
wallet's saved holdings with `python3 -m sigil.cli --wallet alice balance "$asset"`
and the same command for Bob. The `balance` and `assets` commands read the saved
wallet offline. A balance can include funds pledged to a pending payment.
Record the sender's offline `pending` and `pending --handoffs` lists too.
Wallet commands that change state (`pay`, `receive`, `address`, `recover-payment`
and the like) hold an exclusive lock on the wallet directory: a second one
started meanwhile fails with `WalletBusy` (or waits, with `--lock-timeout S`),
so separate processes can no longer corrupt a wallet, and each wallet can be
driven from its own process in parallel. With the sender's
constellation below quorum,
attempt one ordinary CLI `pay` to the recipient's address using a fresh output
path. Record the error and confirm the payment file is absent.

On the sender's host, run `python3 -m sigil.cli --wallet alice pending`
again. Set `tid` to the full ID added by this attempt. If the payment already
sealed but its file write failed, set `tid` to the new ID in
`pending --handoffs`. Proceed only if you can identify the original payment. Named
recovery supports payments created by CLI versions with `recover-payment`;
older payments use the [existing settlement and handoff path](../README.md#cli-quickstart).

For a pending payment, restore quorum using the original witness keys and
stores. On the sender's host, choose an unused output path and run

```sh
python3 -m sigil.cli --wallet alice --directory directory.json recover-payment "$tid" --out recovered.json
```

For a completed ID from `pending --handoffs`, omit `--directory directory.json`
to export the sealed payment offline. Check that the returned `tid` matches
the recorded ID. Transfer the file to
the original recipient. On the recipient's host, run the following command
twice against the same wallet and file, recording each receipt.

```sh
python3 -m sigil.cli --wallet bob --directory directory.json receive recovered.json --deep
```

The first receipt must show the expected asset and amount. The second must
show `"already": true` and `"received": []`. Compare the final balances with
the recorded balances to confirm one debit and one credit for that amount.

### A payment released but not final

`cli releases` (with `--directory`) lists the releases that are not finished.
`releasing` or `pledged` needs nothing: the next payment command retries the
release, or signs the same transaction again and completes it. A coin shown
`stuck` was released without a final certificate (older daemons), and a replay
has since left it bound: every member refuses to vote the old authorisation
and no other spend is accepted. `cli complete-released TID --out FILE` signs
the same transaction again and completes it. **That pays the payee**: agree
with them first, and give them the file. The wallet keeps what this needs only
for releases made by this version onwards.

### A home with many sigils

`cli check-home CID --admin-token FILE` estimates the next hand-over and warns
from half of the limit. The limit is 256 MiB (about 110,000 unsettled sigils at
four members) in one request, and 1 GiB (about 470,000) in pages, which
`rotate` and `succeed` use when the hand-over is over 8 MiB and **every** new
member and standby member runs a build that announces `paged-handover`
(`check-home` lists who lacks it; upgrade the new processes first). A rotation
or takeover over the limit is refused before anything is frozen
(docs/design/HANDOVER_SIZE.md).

Give an adopter memory for the whole home: about 11 kB per unsettled sigil for
the Rust witness and 9 kB for the Python one (measured at 300,000 sigils, pages:
3.4 GB and 2.6 GB peak). A staged hand-over lives in memory only: if a member
restarts before the commit, run the hand-over again, it starts over. A
rotation also needs the charters that release evidence cites, including other
constellations'; the driver takes them from the old members and gives them to
the new ones, and stops before anything is frozen if it cannot ("no member
serves the charter of", "cannot be given the charters"): restore that member or
add the chain to the new members' registry files, then run it again.

### Recover a partial rotation

If `RemoteNetwork.rotate` reports that too few current witnesses or standby
members signed, some old members may already be frozen, even if their FREEZE
replies were lost. Restore their reachability on the same stores, then retry on
the **same `RemoteNetwork`
object**, for the same parent charter, successor keys and endpoints, committee
keys and endpoints, `dead_man` period and `compact` setting. That object keeps
the original successor body and checkpoint for the retry. Creating a new object
can produce a different charter hash if `/v0/settled` answers have changed;
members already frozen for the first hash will refuse it.

Completing a takeover that `succeed` left half signed is a `rotate` to the same
new members, committee, `dead_man` and `evidence`. `succeed` never compacts, so
that body has no new checkpoint: `rotate` asks the fenced standby members first,
and if too few could sign the compacted body it completes the uncompacted one.
If they signed something else, it says so and freezes nobody.

If `rotate` raises `RotationIncomplete`, the signed version is already in force;
finish its pending adoption instead of proposing another rotation. Keep the
signed chain from the operator's registry, the handover snapshots from
`RemoteNetwork.last_handover`, and the exception's `checkpoint`. Bring pending
new witnesses or standby members back on their original keys and stores,
gossip the signed chain to them, and complete `/v0/adopt` or `/v0/standby` with
those snapshots and that same checkpoint. Complete it soon: until every new
witness has adopted and every standby member stands by for the new version,
wallets release no expired pledge of this home. If the snapshots are lost,
FREEZE again for the same signed successor and hand over what a quorum
answers; never hand over snapshots of an older version. A re-used key whose old process did
not sign must first provide its own evidence by FREEZE for the **same signed
successor**; include that evidence in its handover. The
[local chaos runner](../tests/integration/chaos/run.py) demonstrates recovery
for pending witnesses. Distribute the new registry and directory after the
adoption is complete.

Keep this testnet at no real value while the independent operation, incident
response, economics and external audit items in the [roadmap](ROADMAP.md#phase-5-public-testnet-and-audit-12)
remain open.

## Witness bonds: post, publish, roll over, claim drill

The design is [design/BONDS.md](design/BONDS.md). A bond backs **one witness key**, lives in a
**different constellation** with no operator in common, and covers equivocation only.

1. **Post.** The operator's wallet (at the bond home) makes an address locked as
   `locks.bond(operator_pk, T, witness_pk, auditors, k)` with `bond-address --witness PK --auditor PK ... -k 2
   --unbond-days D` (at least 3 independent auditors, `k >= 2`, `T` at least 90 days ahead: the holders'
   and the auditors' `min_unbond`), then pays the bond asset to it with `pay` (the payee is the operator's own
   wallet, so the parcel is in custody at once). The witness should not leave its constellation before `T`.
2. **Publish.** `python -m sigil.witnessd bonds-sign --key witness.json --constellation CID --bond TID:I --dossier d.json --out bonds.json`
   (`d.json` is the operator wallet's `export-dossier`; each run raises `seq`), then start the daemon with
   `--bonds bonds.json` (Python or Rust, the file may be created after the daemon starts). The
   file is re-read on every request: replace it to add or roll over a bond, no restart.
3. **Verify as a holder.** `cli --wallet W --directory D bonds CID` per witness: `ok`, `value`,
   `unspent` (a live STATUS quorum), the unbond time and the constellation's cover. A bond homed
   at the witness's own constellation, an untrusted home, a short horizon, fewer than 3 auditors
   or an unreachable home counts as 0. The holder's wallet must trust both constellations (`trust CID`).
4. **Roll over** before `T - min_unbond`: post the new bond, republish with both entries, then take the old
   bond back after `T` with `unbond --bond TID:I` (the bond home's witnesses refuse it before `T`; a refused
   attempt leaves its pledge standing for the authorisation's lifetime plus the skew margin, and a retry
   repeats the same transition), and pay it into the new bond.
5. **Claim drill (gate B2).** `python -m testnet.drills --out bond-drill.json --only bond` runs it against a
   local testnet of its own: constellation S with four witnesses, the last of which is the chaos suite's
   equivocating witness process (`tests/integration/chaos/byzantine.py`, which holds a real member key and
   serves `--bonds`), constellation Y homing the bonds, and three auditors
   (`python -m sigil.auditor run --key K --directory D --policy P --db auditor.db`; the policy names the
   beneficiary address, `claimer_bps` and `"require_real_conflict": true`). The record has the bond ids, the
   accused witness, the SHA-256 of the proof, the claim transaction, the auditors' signatures and the cover
   before and after. The same flow runs with Rust and Python daemons in
   `tests/integration/test_bond_claim_daemons.py`.

   An auditor is **secure by default**: it signs only for a bond with at least 90 days before its
   unbond time (`--min-unbond-days`), at least 3 auditors with `k >= 2` (`--min-auditors`, `--min-k`),
   and a deep-confirmed ancestry, the same defaults a holder applies in `cli bonds`; it refuses to
   start with anything weaker unless the matching opt-out is named: `--allow-short-horizon`,
   `--allow-few-auditors`, `--no-deep-confirm` (tests and local testnets only; each prints a
   warning). The drill uses none of them. The horizon is judged at the time of the equivocation when
   at least `f + 1` other members of the accused witness's constellation attest, with their own signed vote
   times, that it happened earlier than the claim: an honest claim that is signed late (the bond now has
   fewer than 90 days left) still goes through if the equivocation happened while it had more
   (BONDS.md section 11); an equivocation made inside the last 90 days is not signed for.

   The commands the drill runs, in order. `$S` and `$Y` are the two constellation ids, `$DIR` the directory
   file, `$PASSFILE` a file holding the wallet passphrase, `$WORK` a scratch directory, `$ASSET` the bond
   asset; `bond-address`, `pay` and `bonds-sign` are run once for each of the four witnesses of S
   (`$WITNESS_PK`, `$WITNESS_KEY`, `$BOND`), `unbond` and the claims are against the bond of the witness that
   equivocates (`$BOND_FILE` is that bond as exported by `bonds --export-dir`), `$AUDITORn_PK` and
   `$AUDITORn_URL` are the three auditors. Between the `unbond` and the `receive` line the drill makes that
   witness vote twice for one sigil, once in a payment to Bob and once in a payment to Carol (library code:
   no CLI wallet will sign two spends of one coin):

<!-- bond-drill:begin -->
```sh
python -m sigil.cli --wallet $WALLETS/b-op --passphrase-file $PASSFILE --directory $DIR init --home $Y
python -m sigil.cli --wallet $WALLETS/b-op --passphrase-file $PASSFILE --directory $DIR trust $S
python -m sigil.cli --wallet $WALLETS/b-bob --passphrase-file $PASSFILE --directory $DIR init --home $S
python -m sigil.cli --wallet $WALLETS/b-bob --passphrase-file $PASSFILE --directory $DIR trust $Y
python -m sigil.cli --wallet $WALLETS/b-carol --passphrase-file $PASSFILE --directory $DIR init --home $S
python -m sigil.cli --wallet $WALLETS/b-carol --passphrase-file $PASSFILE --directory $DIR trust $Y
python -m sigil.cli --wallet $WALLETS/b-dave --passphrase-file $PASSFILE --directory $DIR init --home $Y
python -m sigil.cli --wallet $WALLETS/b-dave --passphrase-file $PASSFILE --directory $DIR trust $S
python -m sigil.cli --wallet $WALLETS/b-op --passphrase-file $PASSFILE --directory $DIR issue STAKE 4000 --home $Y
python -m sigil.cli --wallet $WALLETS/b-op --passphrase-file $PASSFILE --directory $DIR bond-address --witness $WITNESS_PK -k 2 --unbond-days 100 --auditor $AUDITOR0_PK --auditor $AUDITOR1_PK --auditor $AUDITOR2_PK
python -m sigil.cli --wallet $WALLETS/b-op --passphrase-file $PASSFILE --directory $DIR pay $WORK/bond-address.json $ASSET 1000 --out $WORK/bond-payment.json
python -m sigil.cli --wallet $WALLETS/b-op --directory $DIR export-dossier > $WORK/operator-dossier.json
python -m sigil.witnessd bonds-sign --key $WITNESS_KEY --constellation $S --bond $BOND --dossier $WORK/operator-dossier.json --out $WORK/bonds.json
python -m sigil.cli --wallet $WALLETS/b-dave --passphrase-file $PASSFILE --directory $DIR bonds $S --export-dir $WORK/bonds
python -m sigil.cli --wallet $WALLETS/b-op --passphrase-file $PASSFILE --directory $DIR unbond --bond $BOND
python -m sigil.cli --wallet $WALLETS/b-bob --passphrase-file $PASSFILE --directory $DIR receive $WORK/payment-to-bob.json
python -m sigil.cli --wallet $WALLETS/b-bob --passphrase-file $PASSFILE --directory $DIR gossip --scan 10
python -m sigil.cli --wallet $WALLETS/b-carol --passphrase-file $PASSFILE --directory $DIR gossip
python -m sigil.cli --wallet $WALLETS/b-bob --passphrase-file $PASSFILE --directory $DIR gossip --out $WORK/proofs.json
python -m sigil.cli --wallet $WALLETS/b-dave --passphrase-file $PASSFILE --directory $DIR claim-bond --bond $BOND_FILE --gossip --out $WORK/receipt.json --auditor $AUDITOR0_URL
python -m sigil.cli --wallet $WALLETS/b-dave --passphrase-file $PASSFILE --directory $DIR claim-bond --bond $BOND_FILE --proof $WORK/invented-proof.json --out $WORK/receipt.json --auditor $AUDITOR0_URL --auditor $AUDITOR1_URL --auditor $AUDITOR2_URL
python -m sigil.cli --wallet $WALLETS/b-dave --passphrase-file $PASSFILE --directory $DIR claim-bond --bond $BOND_FILE --gossip --out $WORK/receipt.json --auditor $AUDITOR0_URL --auditor $AUDITOR1_URL --auditor $AUDITOR2_URL
python -m sigil.cli --wallet $WALLETS/b-bob --passphrase-file $PASSFILE --directory $DIR bonds $S --min-unbond-days 90
python -m sigil.cli --wallet $WALLETS/b-carol --passphrase-file $PASSFILE --directory $DIR bonds $S --min-unbond-days 90
python -m sigil.cli --wallet $WALLETS/b-dave --passphrase-file $PASSFILE --directory $DIR bonds $S --min-unbond-days 90
python -m sigil.cli --wallet $WALLETS/b-op --passphrase-file $PASSFILE --directory $DIR bonds $S --min-unbond-days 90
python -m sigil.cli --wallet $WALLETS/b-carol --passphrase-file $PASSFILE --directory $DIR claim-bond --bond $BOND_FILE --gossip --out $WORK/receipt.json.again --auditor $AUDITOR0_URL --auditor $AUDITOR1_URL --auditor $AUDITOR2_URL
```
<!-- bond-drill:end -->

   Record that a single auditor cannot sign (the first `claim-bond` above, with one `--auditor`: nothing is
   spent) and that a proof on an invented constellation is refused by every auditor (the second one), that
   `cli bonds` then reports the bond spent with value 0 for every holder and that the second claim fails
   with `bond already spent`.

## Paid stamps: starter, one payment for all desks, a desk that dies mid-purchase

The design is [design/PAID_STAMPS.md](design/PAID_STAMPS.md) and the wire is [WIRE.md](WIRE.md) "Stamp desk". A witness
started with `--stamps` refuses `sell_stamp` to the public; each stamped witness has its own desk
(`python -m sigil.deskd`, one process per witness) that sells stamps for a Sigil payment, and a buyer pays **all** desks of a
constellation with **one** payment transition with one output per desk (`buy-stamps`). The local launcher starts
this whole arrangement: `python -m testnet.up --stamps` with two or more constellations makes the first one the payment
home `$H` (no stamps; the desks are paid there) and every other one stamp-requiring, each witness with a desk process
(a state directory `desks/` with the passphrase, the desks' wallets, keys and `desk.db`, and a funded **treasury** wallet that
holds the price asset `STAMPCOIN`, issued at `$H` on the first start). Restarting `up` keeps every desk's state. The
operator steps it automates, for a real deployment, are: `deskd init` per witness (wallet, key, `desk.db`), the witness's
`--stamp-token` and `--desk-config` (the advert `init` prints), `deskd run --witness URL --witness-token FILE
--trust CID` per witness, `--trusted-proxy CIDR` on the desk and the witness when a proxy fronts them (so that the starter
allowance is per client and not one bucket), and a back-up of each desk's wallet directory, key and `desk.db`.

`python -m testnet.drills --out stamps.json --only paid_stamps` runs the drill below on a testnet of its own (`$H` and `$S` with
four witnesses each, a desk per witness of `$S`) and records the evidence: the price asset, the one payment's transaction and
its four outputs, the desks' balances (each desk holds exactly its price) and the stamps held after each step.
`python -m testnet.preflight` also checks each advertised desk: reachable, its description agrees with its witness's `/v0/info`
(desk key, witness key, price, stamp key), and one quote for one stamp comes back signed by the advertised key at the advertised
price (`--no-desk-quote` skips the quote, which leaves an unpaid row that expires by itself).

The commands the drill runs, in order. `$NET` is the testnet directory, `$H` and `$S` the two constellation ids, `$DIR` its
directory file, `$PASSFILE` the passphrase of the buyers' wallets, `$TREASURY` and `$DESKPASS` the launcher's treasury wallet and
its passphrase file, `$WORK` a scratch directory, `$ASSET` the price asset. Between the last two `buy-stamps` calls the drill
kills one desk and restarts it with `SIGIL_DESK_CRASH_AT=after_receive_save` (the desk's test hook: it kills itself after
saving a payment and before signing), so the next `buy-stamps` pays all four desks with one payment, three deliver and the
fourth dies; the desk is then restarted normally and `--resume` finishes its order without paying again:

<!-- stamps-drill:begin -->
```sh
python -m testnet.up --dir $NET --constellations 2 --witnesses 4 --stamps
python -m testnet.preflight --registry $NET/registry.json --directory $DIR --allow-http
python -m sigil.cli --wallet $WALLETS/ps-alice --passphrase-file $PASSFILE --directory $DIR init --home $S
python -m sigil.cli --wallet $WALLETS/ps-alice --passphrase-file $PASSFILE --directory $DIR trust $H
python -m sigil.cli --wallet $WALLETS/ps-bob --passphrase-file $PASSFILE --directory $DIR init --home $S
python -m sigil.cli --wallet $WALLETS/ps-bob --passphrase-file $PASSFILE --directory $DIR trust $H
python -m sigil.cli --wallet $WALLETS/ps-alice --passphrase-file $PASSFILE --directory $DIR address
python -m sigil.cli --wallet $TREASURY --passphrase-file $DESKPASS --directory $DIR pay $WORK/ps-alice-address.json $ASSET 1000 --out $WORK/ps-funding.json
python -m sigil.cli --wallet $WALLETS/ps-alice --passphrase-file $PASSFILE --directory $DIR receive $WORK/ps-funding.json --deep
python -m sigil.cli --wallet $WALLETS/ps-alice --passphrase-file $PASSFILE --directory $DIR buy-stamps $S 3 --starter
python -m sigil.cli --wallet $WALLETS/ps-alice --passphrase-file $PASSFILE --directory $DIR buy-stamps $S 1 --starter
python -m sigil.cli --wallet $WALLETS/ps-alice --passphrase-file $PASSFILE --directory $DIR buy-stamps $S 2
python -m sigil.cli --wallet $WALLETS/ps-bob --passphrase-file $PASSFILE --directory $DIR address
python -m sigil.cli --wallet $WALLETS/ps-alice --passphrase-file $PASSFILE --directory $DIR pay $WORK/ps-bob-address.json $ASSET 10 --out $WORK/ps-payment.json
python -m sigil.cli --wallet $WALLETS/ps-bob --passphrase-file $PASSFILE --directory $DIR receive $WORK/ps-payment.json --deep
python -m sigil.cli --wallet $WALLETS/ps-alice --passphrase-file $PASSFILE --directory $DIR buy-stamps $S 1 --resume
python -m sigil.cli --wallet $WALLETS/ps-alice --passphrase-file $PASSFILE --directory $DIR buy-stamps $S 2 --resume
python -m testnet.down --dir $NET
```
<!-- stamps-drill:end -->

   Record that the first `buy-stamps --starter` gives each of the four desks' allowance (3 stamps each, nothing paid) and the
second is refused by every desk (`403`, with `retry_after`: the allowance is per client address and window); that the
first paid `buy-stamps` returns **one** entry in `payments` with four outputs and `spent` of `4 x 2 x price`; that
the payment to Bob spends one stamp at each witness of `$S`; and that after the desk died the wallet held `[2, 4, 4, 4]`
stamps (one payment, three deliveries, an unfinished order that names its desk and says `paid: true`), then `[4, 4, 4, 4]` after
`--resume` with the desks' balances at exactly `4 x price` each (no second charge). A payment shown to a desk after its quote
expired is still honoured for `pay_grace` (default 12 hours, `/v0/desk/info`); after that the desk refuses with `quote expired`,
the buyer keeps the order flagged `stuck`, and `sigil.cli refund-stamps CID` has the desk take that late payment and give it back while it still holds the quote (24 hours); a paid order a desk cannot deliver (its witness is gone) is refunded the same way. `refund-stamps --change-home CID2` names the constellation of the refund address (default: the wallet's home if the desk trusts it, else one the desk trusts; nothing is sent if none is acceptable). A wallet whose stamp pool runs low or empty while it seals or recovers pending payments prints `warning:` lines and adds `stamp_warnings` to its JSON output: buy more with `buy-stamps` (PAID_STAMPS 16). A desk that is gone for good, or dishonest, keeps the money (PAID_STAMPS 15.4). Witnesses now sign their desk advertisement (`desk_auth`, WIRE.md): upgrade the witnesses before the buyers, or buyers on plain http from a non-loopback address refuse the unsigned one (`buy-stamps --allow-unsigned-desk` overrides).
