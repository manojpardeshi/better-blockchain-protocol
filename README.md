# Sigil: a chainless value protocol

> **Witnesses enforce *who* and *once*. Holders enforce *what*. Nothing is ordered.**

Sigil moves value among people who don't trust each other **without any of the machinery that blockchains are built from**. It isn't a faster chain, a DAG, or a new consensus algorithm. It starts from the observation that **a double-spend is a conflict over one coin, so it never needed a global order of all transactions**. Uniqueness per coin needs only quorum intersection, not consensus.

| Blockchains have | Sigil has instead |
|---|---|
| Blocks, a chain, a global ledger | **Nothing global.** Each coin (*parcel*) carries its own proof (*dossier*) |
| Miners or validators executing every transaction | **Blind witnesses** that only attest "this coin was consumed once, with its owner's signature" |
| Consensus, leaders, total order | **Quorum intersection** per coin, with no leader and no ordering |
| Global state replicated everywhere | **Holder-side validation**: the recipient verifies the history it is paid with |
| Probabilistic or delayed finality | **Deterministic finality in one round trip** |
| Mempool, fee auctions, MEV | **No blockspace, so no auction and no reordering.** Fees are blind, unlinkable **stamps** |
| One network-wide security assumption | **Per-holder trust policies** over competing **constellations** |
| Bridges between chains | **Per-parcel homes**: moving between constellations is an ordinary payment |
| Slashing via on-chain governance | **Slashing as a lock**: a bond is a parcel anyone can claim with an equivocation proof |
| Validators that could censor or steal | Witnesses that **can't see value** and **can't steal**, even all of them together |

Read the **[whitepaper](docs/WHITEPAPER.md)** for the reasoning and the **[specification](docs/SPEC.md)** for the exact rules.

## How it works in 30 seconds

```
parcel  = {home, asset, amount, lock, salt}       a unit of value
sigil   = H(home, lock, salt)                       its single-use id (no asset, no amount)
header  = {inputs: [(sigil, gen)…], body: H(body)}  all a witness ever sees
seal    = a quorum of witness votes "sigil → transition"
dossier = transitions + seals back to the asset's genesis, carried by the holder
```

1. Bob gives Alice a one-time address and picks which constellation the parcel lives in.
2. Alice signs a transition and sends **only its header** to each input's witnesses.
3. Each witness checks the lock and that it hasn't voted for a different spend of that sigil, then signs. One round trip; witnesses never talk to each other.
4. A quorum of votes is a **seal**, and the payment is final. Alice hands Bob the dossier, and Bob verifies conservation, signatures and seals locally.

If a counter-party in a multi-party transaction cheats, the honest side uses a **death proof** to *release* its inputs. If a witness cheats, its two signatures form an **equivocation proof** that anyone can use to claim its bond.

## Try it

Requires Python ≥ 3.10 and the `cryptography` package.

```bash
pip install cryptography
python3 examples/demo.py             # guided tour: payments, blindness, double-spend, swaps, timelocks, rotation
python3 -m unittest discover -v      # Python suite: fuzzing, model checking and a multi-process testnet
SIGIL_MODEL_SEEDS=3000 SIGIL_MODEL_STEPS=200 python3 -m unittest tests.test_model_check   # deeper search
```

```python
from sigil import Network, Wallet

net   = Network()
orion = net.create_constellation("orion", n=4)
lyra  = net.create_constellation("lyra",  n=7)

alice, bob = Wallet("alice", net, orion), Wallet("bob", net, lyra)
usd = alice.issue("USD", 1_000_000)     # an asset id is the hash of its genesis
alice.pay(bob, usd, 250)                # sealed in one round trip, verified by bob
assert bob.balance(usd) == 250
```

## CLI quickstart

A file-based wallet for a real network (`sigil/cli.py`). `directory.json` lists witness URLs per constellation (see [docs/WIRE.md](docs/WIRE.md)). Every command prints JSON.

```sh
S="python -m sigil.cli --directory directory.json"
$S --wallet alice init --home <cid>
$S --wallet bob   init --home <cid>
$S --wallet alice issue USD 1000                  # -> {"asset": "<id>", ...}
$S --wallet alice issue GOLD 100 --mint-cap 50    # 100 coins now, plus a right to mint up to 50 later
$S --wallet alice mint <gold-id> 20               # spends 20 of that right; 30 remain
$S --wallet bob   address > bob-addr.json         # bob gives this to alice
$S --wallet alice pay bob-addr.json <id> 300 --out payment.json
$S --wallet bob   receive payment.json [--deep]   # verifies, then takes custody
$S --wallet bob   balance; $S --wallet bob assets; $S --wallet bob export-dossier
$S --wallet bob   trust <other-cid>               # accept parcels homed there too (by default a wallet
                                                   # trusts only its home and the directory's constellations)
$S --wallet alice buy-stamps <cid> 10             # pay every stamp desk of a constellation whose witnesses require stamps, with one payment
$S --wallet alice buy-stamps <cid> 3 --starter    # the desk's free starter allowance (bootstraps a new wallet)
$S --wallet alice export-desk-evidence --out e.json  # proof a desk was paid for stamps it has not delivered
$S --wallet op    bond-address --witness PK --auditor PK --auditor PK --auditor PK -k 2 --unbond-days 100   # an address locked as a bond; `pay` it
$S --wallet op    unbond --bond TID:I              # the operator takes a bond back (only after its unbond time)
$S --wallet bob   bonds <cid>                     # verify the bonds a constellation's witnesses publish; bond cover
$S --wallet bob   gossip [--scan 20]              # exchange charters and equivocation proofs; --scan looks for conflicting votes
$S --wallet dave  claim-bond --bond bond.json --gossip --auditor URL --auditor URL --out receipt.json
$S --wallet bob   exposure [--values prices.json] # exposure per home against verified bond cover (an estimate)
```

Witness bonds ([docs/design/BONDS.md](docs/design/BONDS.md)): a witness publishes a signed list of its bonds at `GET /v0/bonds` (`witnessd bonds-sign`, `--bonds FILE`), a holder verifies them with `bonds`, wallets collect equivocation proofs from the votes they see, and `claim-bond` spends a bond with a proof and the signatures of `k` independent auditors (`python -m sigil.auditor`). A bond covers equivocation only, not halts or censorship.

After a quorum outage, `python3 -m sigil.cli --wallet alice pending` lists the full transaction IDs still pending in the saved wallet. This read-only command works offline and reports the wallet’s local view.

To retry one pending outgoing CLI payment after witnesses return, use its original ID and a fresh file path.

```sh
python3 -m sigil.cli --wallet alice --directory directory.json recover-payment "$tid" --out recovered.json
```

If the payment already sealed but its file write failed, list it with `python3 -m sigil.cli --wallet alice pending --handoffs`. Export the completed handoff offline:

```sh
python3 -m sigil.cli --wallet alice recover-payment "$tid" --out recovered.json
```

A wallet without a saved trust policy still needs its original directory to reconstruct its trusted homes. Deliver the file to the original payee for `receive`. Recovery submits the saved signatures only while the wallet still holds every input at its pledged generation. If they have expired, witnesses that already bound the inputs may still complete the payment. The command leaves an unsuccessful payment in place. It can identify payments created by `pay` since this recovery command was introduced. Older wallets still load, and their existing settlement and handoff paths remain available.

If a `pay` completes an earlier payment that had been left pending (for example after a witness outage), it writes that payment's file next to `--out` and lists it under `completed` in its output: hand it to the payee.

Payments are handed from holder to holder as files; no server stores them. Receiving the same payment twice is a no-op; a tampered or already-spent payment is rejected. **Back up the wallet directory**: it holds your key seeds and your dossier, and in Sigil the dossier is the money. There is no ledger to recover it from.

### Running a witness (operators)

A witness never creates its own store. Create it once, then start it; `run` refuses a missing, empty or foreign store. Never run `init-store` on a lost store: quarantine the key instead ([runbook](docs/OPERATOR_TESTNET.md#lost-store)).

```sh
python -m sigil.witnessd keygen --out w1.json
python -m sigil.witnessd init-store --key w1.json --registry registry.json --constellation "$CID" --store w1.db   # once
python -m sigil.witnessd run --key w1.json --registry registry.json --constellation "$CID" --store w1.db \
    --host 0.0.0.0 --port 7000 --tls-cert w1.crt --tls-key w1.tls.key --admin-host 127.0.0.1 --admin-port 7900 --admin-token token
```

Stamps are sold only through the stamp desk (`python -m sigil.deskd`, see [WIRE.md](docs/WIRE.md#stamps-are-sold-through-a-desk)); a witness does not sell them to the public. [`deploy/`](deploy/README.md) has supervised templates.

### Wallet safety: encryption, locking, backup

- **Encrypted keys.** `init` encrypts `keys.json` (scrypt, n=2^17, r=8, p=1, then ChaCha20-Poly1305; the parameters and salt live in the versioned envelope and are authenticated) whenever a passphrase is available, in this order: `--passphrase-file FILE`, `$SIGIL_WALLET_PASSPHRASE`, or a `getpass` prompt on a terminal (asked twice on creation). The passphrase is never accepted as an argument value. `init --no-encrypt` keeps plaintext; with no terminal and no passphrase source, `init` falls back to plaintext and says so in a `warning` field (set `SIGIL_REQUIRE_ENCRYPTION=1` to make that an error). Decrypted seeds are held in memory only. Plaintext wallets still load; `encrypt-keys` migrates one (verified by decrypting before the atomic replace) and `change-passphrase [--new-passphrase-file F | $SIGIL_WALLET_NEW_PASSPHRASE]` re-encrypts. A wrong passphrase gives a JSON `PassphraseError` and leaves the wallet untouched. **A forgotten passphrase cannot be recovered.**
- **Offline reads need no passphrase**: `balance`, `assets`, `pending` and `export-dossier` never decrypt the keys.
- **One writer at a time.** Every state-changing command holds an exclusive `flock` on `<wallet>/.lock` for its whole run; a concurrent one fails with `WalletBusy`, or waits with `--lock-timeout SECONDS`. The kernel drops the lock if the holder dies, so a crashed command never bricks the wallet (the leftover `.lock` file is harmless). Read-only commands take no lock.
- **Backup and restore.** `$S --wallet alice backup --out alice.tar` archives the wallet directory under the lock (keys as stored, so still encrypted; dossier; pledges, pending state and trust policy in `state.json`) with a SHA-256 and BLAKE2b digest per file. It refuses a plaintext-key wallet unless `--allow-plaintext-keys`, and never overwrites `--out`. `python -m sigil.cli --wallet NEW restore alice.tar` verifies the manifest, rejects unsafe entries (paths, links, extras) and refuses to touch an existing wallet. The digests detect corruption, not a malicious archive author; the encrypted keys are what protect the money. **Restoring an old backup is dangerous**: pledges made later (saved in `state.json` before witnesses see them) are forgotten, so the wallet may sign a transition that conflicts with a spend already bound at the witnesses; parcels received later are missing; and keys created later (addresses already handed out) are gone, so money sent to them is unspendable. `restore` prints this as a `warning`. Back up again after every payment you cannot afford to lose, restore only after real loss, and never run a restored copy alongside the original.

`--mint-cap` declares an additional supply right in the asset's genesis. The right is a transferable `mint:<asset-id>` parcel; whoever holds it can mint up to its amount. `mint` consumes rights through the witness network and combines multiple right parcels when needed. Back up the holder's wallet and keys. A failed mint can be retried with the same asset and amount; the wallet reuses its pending transition rather than signing a conflicting one. These commands do **not** implement issuer redemption or a trustless, supply-neutral history refresh. An issuer could receive old coins, mint replacement coins, and still retain or spend the old ones, increasing circulating units within the declared cap. Exchanging old coins for replacements therefore requires custody and issuer controls; the two transfers are not atomic.

## Repository layout

| Path | What |
|---|---|
| `sigil/model.py` | Wire objects: parcels, sigils, transitions, votes, seals |
| `sigil/locks.py` | The lock predicate language (sig, multisig, time, hash, equivocation, and/or) |
| `sigil/witness.py` | The witness: spend, release, status, freeze/adopt |
| `sigil/store.py` | Crash-safe SQLite log of witness state (one row per key) |
| `sigil/proofs.py` | Seal, equivocation and death-proof verification |
| `sigil/validate.py` | Dossiers, trust policies and holder-side validation |
| `sigil/wallet.py` | Building, authorising and sealing transitions; receiving; recovery |
| `sigil/swap.py` | Atomic multi-party transitions across constellations |
| `sigil/charter.py` | Constellation charters, membership rotation and successor committees |
| `sigil/succession.py` | Successor committees (SPEC §5.5): standby members, mirror acks, heartbeats, dead-man takeover |
| `sigil/stamps.py` | Blind RSA stamps for paying witnesses |
| `sigil/desk.py`, `sigil/deskd.py`, `sigil/stampdesk_client.py` | The stamp desk: sells stamps for a Sigil payment (purchase state machine in `desk.db`), its daemon (`python -m sigil.deskd`), and the buyer behind `cli buy-stamps` ([design/PAID_STAMPS.md](docs/design/PAID_STAMPS.md)) |
| `sigil/network.py` | In-process simulated network with fault injection |
| `sigil/server.py`, `sigil/witnessd.py` | Wire protocol v0 (JSON over HTTP or HTTPS, with operator calls optionally on a separate listener) and the witness and standby daemons, including the one-time `init-store` |
| `sigil/bonds.py`, `sigil/auditor.py`, `sigil/exposure.py` | Witness bonds: signed bonds document, bond verification and cover; the auditor service (`python -m sigil.auditor`) that countersigns a claim; the local exposure estimate and wallet cap ([design/BONDS.md](docs/design/BONDS.md)) |
| `sigil/agent_policy.py` | Spending-policy locks for AI agents that hold wallets ([AI_THREAT_MODEL §5](docs/AI_THREAT_MODEL.md#5-protecting-ai-agents-that-hold-wallets-t2)) |
| `sigil/verify_payment.py` | Offline receipt verifier for a payment file against an agreed registry (`python -m sigil.verify_payment`) |
| `sigil/ratelimit.py` | Admission control: per-client rate limit (on by default off loopback), connection caps |
| `rust/sigil-witness` | The Rust witness: wire-compatible drop-in for the Python daemon (spend, release, status, rotation, succession with standby members, stamps, gossip storage, bonds document, TLS and the operator listener). Witness side only: no Rust wallet, desk or auditor |
| `deploy/` | Templates for one operator's one witness: hardened systemd units and a TLS compose file ([deploy/README.md](deploy/README.md)); executed only by the `containers` CI job |
| `testnet/` | Local multi-process testnet, `testnet.preflight` (endpoint checks, `--require-tls`) and `testnet.drills` (`testnet/drills.py`: repo-verifiable operator drills) |
| `tests/` | Payments, security, recovery, rotation, succession, durability and crash consistency, deep confirmation, fuzzing, adversarial model checking, red-team regressions; `tests/integration/` runs real daemon processes and the chaos harness |
| `formal/` | TLA+ models, the TLAPS proofs and TLC configurations (`formal/check.sh`) |

## Status

Scope for a real-value v1 (a draft, not a readiness claim): [docs/V1_SCOPE.md](docs/V1_SCOPE.md). The designs for [paid stamps](docs/design/PAID_STAMPS.md) and [witness bonds](docs/design/BONDS.md) are implemented as v1 candidates. The [release-gate register](docs/RELEASE_GATES.md) lists the evidence still required, and [docs/AUDIT_PACKAGE.md](docs/AUDIT_PACKAGE.md) is the hand-off index for an outside auditor (scope, evidence and what it does not show, findings, how to reproduce, what was never run).

This is a **research prototype**: a complete reference implementation of the v0 draft, with an in-process network simulation.
A witness daemon listening on a non-loopback address limits each client to 20 requests per second (bursts of 100; `--rate-limit 0` disables it) and bounds what one request can make it store ([WIRE.md "Admission control"](docs/WIRE.md#admission-control), [AI_THREAT_MODEL §2.6](docs/AI_THREAT_MODEL.md#26-resource-exhaustion-t5)). It hasn't been audited. Both daemons terminate TLS themselves, refuse to listen on a non-loopback address without it, can serve operator calls on a separate listener, and start only from a store that `init-store` created ([WIRE.md](docs/WIRE.md#transport-security)); but no public, independently operated testnet has been run yet, the Docker images and systemd templates in `deploy/` are executed only by the `containers` CI job, never on an operator's own host, and stamp cost and bond sizing have been measured only in a loaded sandbox ([docs/BENCHMARKS.md](docs/BENCHMARKS.md)), not on target hardware. The [operator testnet runbook](docs/OPERATOR_TESTNET.md) records the deployment and recovery checks needed before outside operators join. The whitepaper's [limits and open problems](docs/WHITEPAPER.md#10-limits-and-open-problems) section lists what is still unsolved: dossier growth for payees that hold none of a coin's history (recursive proofs; payers already leave out what the payee holds, and witness records shrink to bare checkpoint entries at each rotation: [COMPACTION.md](docs/COMPACTION.md)), shared-state applications, the limits of constellation succession, and verification of the code itself (the protocol's safety theorem is machine-checked for unbounded sizes, also under rotation and succession: [VERIFICATION.md](docs/VERIFICATION.md)).

Sigil v0 assumes Ed25519 signatures remain unforgeable. A sufficiently capable quantum computer could forge owner unlocks and witness votes. The [post-quantum migration plan](docs/AI_THREAT_MODEL.md#6-crypto-agility-and-the-post-quantum-plan-t8) describes proposed changes and the open question of how to authenticate existing payment histories.

MIT licensed.
