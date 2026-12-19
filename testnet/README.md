# Local testnet

A real Sigil network on one machine: every witness is its own
`python -m sigil.witnessd` process with its own durable store, reached only
over HTTP ([wire protocol v0](../docs/WIRE.md)).

## Processes

From the repository root (requires `pip install cryptography`):

```bash
python -m testnet.up   --dir ./tn --constellations 2 --witnesses 4   # create + start
python -m testnet.down --dir ./tn                                     # stop (SIGTERM)
python -m testnet.up   --dir ./tn     # restart the same witnesses on their stores and ports
rm -rf ./tn                           # start over
```

`up` creates the directory on first use and prints each constellation id with its witness URLs. Witnesses are detached and keep running until `down`. Add `--stamps` to make witnesses require a [stamp](../sigil/stamps.py) with every spend. With two or more constellations the first is the **payment home** (no stamps) and every other constellation requires stamps, each of its witnesses with its own **stamp desk** (`python -m sigil.deskd`, one process per witness, started after the witness and stopped before it): stamps are sold only through the desks, for a payment in `STAMPCOIN`, the price asset the launcher issues at the payment home to a funded **treasury** wallet (`desks/treasury`, passphrase in `desks/passphrase`) on the first start. `up` prints the desks' URLs and the asset; restarting keeps each desk's wallet, key and `desk.db`. `--stamp-price N` sets the price of one stamp (default 5); `--no-desks` keeps the older flavour (every constellation stamp-requiring, no desk, only the holder of `stamp.token` can buy stamps: `Testnet.stamp_token()` with `tests/stamp_tools.operator_buy_stamps`), which is also what `--stamps` means with one constellation. The flow an operator follows (starter allowance, one payment for all desks, a desk killed mid-purchase) is `python -m testnet.drills --out stamps.json --only paid_stamps` and docs/OPERATOR_TESTNET.md, "Paid stamps".
Use at least one constellation and 1–128 witnesses per constellation; invalid sizes are rejected before any keys or stores are created.

```
tn/
  keys/<name>-<i>.json   witness private keys (mode 0600); .pub alongside
  data/<name>-<i>.db     witness stores (SQLite WAL); *.stamps.json with --stamps
  stamp.token            the scoped token that lets a stamp desk (or an operator) buy stamps (--stamps)
  desks/                 with stamp desks: passphrase, treasury wallet, and per desk its wallet, key, desk.db and advert
  logs/<name>-<i>.log    witness output (logs/desk-<name>-<i>.log for its desk)
  registry.json          charter registry
  directory.json         network directory: {"constellations": {cid: [url, ...]}}
  testnet.json           launcher state (ports, pids)
```

Using it from Python:

```python
import json
from sigil import Wallet
from sigil.server import RemoteNetwork
from sigil.swap import atomic_swap

directory = json.load(open("tn/directory.json"))["constellations"]
net = RemoteNetwork(directory)              # charters are fetched and verified
orion, lyra = list(directory)
alice, bob = Wallet("alice", net, orion), Wallet("bob", net, lyra)
usd, gold = alice.issue("USD", 1000), bob.issue("GOLD", 10)
alice.pay(bob, usd, 250)
atomic_swap(alice, usd, 100, bob, gold, 2)
```

Crash a witness and bring it back (it must remember every vote it gave):

```bash
kill -9 <pid from tn/testnet.json>
python -m testnet.up --dir ./tn          # restarts all witnesses, on the same stores and ports
```

`tests/test_testnet.py` does all of this automatically, including a SIGKILL during payments.

For a no-value operator drill using separate CLI processes and file-based
wallets across two constellations, run:

```bash
python3 -m unittest -v tests.integration.test_operator_cli_smoke
```

The drill pays and verifies a dossier before, during and after one witness is
killed and restarted on its original store. It then stops two of four sender
witnesses, retrieves the pending transaction ID offline, restores quorum on the
same stores and recovers that payment with the CLI. The recipient verifies the
dossier and credits it once when the file is delivered twice. It uses loopback HTTP and
temporary files; independent hosts, TLS and operator access controls still
require the [external-operator checks](../docs/OPERATOR_TESTNET.md).

To record the repo-verifiable parts of release gates A1 and A4 as JSON (payment,
SIGKILL and same-store restart, lost quorum and recovery, wallet backup, restore
and pay, and the lost-store check), run:

```bash
python -m testnet.drills --out drills.json          # add --two for two constellations
```

It uses loopback HTTP and temporary directories and never overwrites an existing
record; see the [runbook](../docs/OPERATOR_TESTNET.md#local-drill-script-gates-a1-and-a4-repo-verifiable-parts).
`testnet.up` runs `init-store` only the first time it starts a witness; after that
the daemon itself refuses a deleted or emptied store (it never creates one), so a
lost store is refused rather than silently replaced by an empty one.

For a real deployment, `python -m testnet.preflight --require-tls` also checks
HTTPS, certificate verification and refusal of unauthenticated operator calls.

## The witness daemon

`testnet` is a thin wrapper around `sigil.witnessd`, which you can also run by hand:

```bash
python -m sigil.witnessd keygen  --out w1.json            # also writes w1.pub
python -m sigil.witnessd genesis --name orion --keys w1.pub w2.pub w3.pub w4.pub --out registry.json
python -m sigil.witnessd init-store --key w1.json --registry registry.json \
    --constellation <cid printed by genesis> --store w1.db       # once: creates the store
python -m sigil.witnessd run --key w1.json --registry registry.json \
    --constellation <cid printed by genesis> --store w1.db --port 7001
```

`init-store` creates the store, joins charter version 0 and binds the store to the key and constellation; it takes
`--adopt` for a witness that joins a rotated constellation by ADOPT, `--stamps` to create the stamp key, and
`--standby [--wait]` for a successor-committee member. `run` verifies every charter chain in the registry, then restores
the witness from its store and serves until SIGTERM/SIGINT; it refuses a missing, empty or foreign store (never run
`init-store` again on a lost store: see the runbook's "Lost store"; `--require-existing-store` is a no-op). Each vote is committed to the store before it is sent, so the daemon can be killed at any point.

## Docker

`docker-compose.yml` at the repository root runs one 4-witness constellation, one container per witness:

```bash
docker compose up -d --build
docker compose run --rm -T --entrypoint cat init /net/directory.json > directory.json   # host URLs 127.0.0.1:7001-7004
docker compose kill -s SIGKILL witness2 && docker compose start witness2           # crash + restart
docker compose down            # keeps keys and stores; `down -v` wipes them
```

To exercise the full Compose lifecycle in an isolated, temporary project, run:

```bash
SIGIL_COMPOSE_SMOKE=1 python3 -m unittest -v tests.integration.test_daemon_ops.DockerComposeTests
```

The smoke test builds four witnesses, issues and pays over their host HTTP ports,
kills and restarts one witness, then brings the project down and back up with its
original keys and stores. It uses ports 7001–7004 and skips the lifecycle test
if any of them are already occupied. The test builds under a tag unique to its
Compose project and removes that tag, its containers and its volumes after the run.

A one-shot `init` service (`testnet/docker-init.sh`) writes the keys, the genesis charter and the directory files into a shared `net` volume. If setup stops before writing `cid`, a rerun reuses existing keys and restores any missing public file, but stops on a mismatched key pair. Each witness keeps its store in its own volume (`data1` to `data4`); `init` creates those stores (`init-store`, mounted under `/stores/w<i>`) only on the pass that writes `cid`, so a later `docker compose up` never re-creates a lost volume's store and the witness refuses to start on it, as the daemon does everywhere. A witness container never creates its store. `directory.internal.json` lists the URLs for clients inside the compose network.

This Compose setup is for local experiments only: all private keys sit in one shared volume, every container can read them, and the witness rate limit is disabled. Do not publish its ports beyond loopback. For independently operated nodes, use the [operator testnet runbook](../docs/OPERATOR_TESTNET.md).
