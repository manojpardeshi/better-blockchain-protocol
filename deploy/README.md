# Deploying one witness

Templates for **one operator running one witness** of a constellation whose other
members belong to other operators. They are starting points for a no-value
testnet (see the [runbook](../docs/OPERATOR_TESTNET.md) and the
[release gates](../docs/RELEASE_GATES.md)), not a promise that the protocol is ready
for value. Do not run several members of one constellation from one deployment.

| File | What it is |
|---|---|
| `systemd/sigil-witness-rust.service` | hardened unit for the Rust daemon (`sigil-witness run`) |
| `systemd/sigil-witness-python.service` | the same for the Python reference daemon (`python -m sigil.witnessd run`) |
| `systemd/witness.env.example`, `systemd/sigil-witness.sysusers` | non-secret settings; the dedicated `sigil-witness` account |
| `compose/docker-compose.witness.yml`, `compose/.env.example` | one TLS-enabled witness in a container (built from [`Dockerfile.rust`](../Dockerfile.rust)) |

All of them give the witness the same shape:

* **TLS on the public port** (`--tls-cert/--tls-key`, 7443). Publish `https://` URLs only.
* **Operator calls on a separate admin listener** (`--admin-host/--admin-port`, 7900, loopback or
  the host's loopback publish). The public port answers `freeze`, `adopt`, `settled` with 403 even with the
  token. Reach the admin listener through an SSH tunnel or a private network.
* **Secrets are files, not environment or command line**: the witness key, admin token and TLS key come from
  systemd credentials (`LoadCredential=`, readable only by the service) or compose file secrets.
* **`--require-existing-store` on every supervised start.** The store is a safety record. A restart that cannot find
  it must fail rather than create an empty one (see [Lost store](../docs/OPERATOR_TESTNET.md#lost-store)).
  The units also assert the store exists; if the unit refuses to start, do not "fix" it by deleting the flag.
* **A restart policy** that stops retrying a crash loop (systemd `StartLimitBurst`; compose `unless-stopped`
  is gentler, so watch the health state).

## First start (once, by hand)

Everything below is for a new witness; the units and compose file are for restarts. Agree the constellation with
the other operators first: generate the key, send only the `.pub`, compare the genesis registry and constellation ID
([bootstrap](../docs/OPERATOR_TESTNET.md#bootstrap-one-witness)).

1. Create the secrets and configuration (systemd paths shown; for compose use `deploy/compose/secrets/` and
   `config/`, see the header of the compose file):

   ```sh
   sudo systemd-sysusers sigil-witness.sysusers          # or: install it as /etc/sysusers.d/sigil-witness.conf
   sudo install -d -m 0750 /etc/sigil-witness /etc/sigil-witness/credentials
   sudo install -m 0644 registry.json /etc/sigil-witness/registry.json
   sudo install -m 0600 w1.json   /etc/sigil-witness/credentials/witness-key.json   # root-owned: systemd hands it over
   sudo install -m 0600 tls.key   /etc/sigil-witness/credentials/tls.key
   sudo install -m 0644 tls.crt   /etc/sigil-witness/credentials/tls.crt
   head -c 32 /dev/urandom | base64 | sudo install -m 0600 /dev/stdin /etc/sigil-witness/credentials/admin-token
   sudo install -m 0644 witness.env.example /etc/sigil-witness/witness.env && sudoedit /etc/sigil-witness/witness.env
   ```

2. Create the store **once**, without `--require-existing-store`, as the service user, outside the supervisor.
   Stop it as soon as `GET /v0/info` shows the agreed key and constellation:

   ```sh
   sudo -u sigil-witness install -d -m 0700 /var/lib/sigil-witness
   sudo -u sigil-witness /usr/local/bin/sigil-witness run \
     --key /etc/sigil-witness/credentials/witness-key.json --registry /etc/sigil-witness/registry.json \
     --constellation "$CID" --store /var/lib/sigil-witness/witness.redb --port 7000      # loopback, plain HTTP
   curl -s http://127.0.0.1:7000/v0/info      # then Ctrl-C
   ```

   (The service user cannot read root-owned credentials; for this one-time step copy the key to a temporary
   path it can read and remove it afterwards, or run the step as root and `chown -R sigil-witness` the
   directory.) For the Python daemon use `python -m sigil.witnessd run ... --store .../witness.db`.
   In a container, run the same command once with the volume mounted and without `--require-existing-store`.

3. Install and start the supervised service:

   ```sh
   sudo install -m 0644 systemd/sigil-witness-rust.service /etc/systemd/system/
   sudo systemctl daemon-reload && sudo systemctl enable --now sigil-witness-rust
   journalctl -u sigil-witness-rust -f
   ```

4. From a **separate host**, with the directory clients will receive:

   ```sh
   python -m testnet.preflight --registry registry.json --directory directory.json --require-tls
   ```

   This checks HTTPS, certificate verification (system trust, or the directory's `"ca"`) and that an unauthenticated
   operator call on the public port is refused. Also confirm the admin port (7900) is not reachable from outside.

## Container image

```sh
docker build -f Dockerfile.rust -t sigil-witness-rust .
```

A two-stage build (`cargo build --release --locked`), then `debian:bookworm-slim` with only the binary, CA
certificates and `curl` for the healthcheck, running as uid 10001 with state in `/data`. The image's default
healthcheck probes the plain port; the compose file replaces it with one that verifies the certificate clients see
(`--resolve` maps the public name to loopback). The compose file runs the container read-only with all capabilities
dropped, and publishes the admin listener on the host's loopback only.

## What was and was not tested

The templates were checked statically: `systemd-analyze verify` and `systemd-analyze security --offline` on the units
(only the "binary not installed" message remains), and `docker compose config` on the compose file. The image has
**not** been built and no unit has been started in this repository's CI or by its authors on a live host: run
`systemd-analyze security` and a full restart/kill drill (`kill -9`, then `systemctl restart`, then the preflight)
on your own host before relying on them. Sandboxing options such as `SystemCallFilter` can break a daemon on a kernel
or library combination we did not see; loosen them one at a time, in the unit, rather than disabling the sandbox.

## Not covered

Certificate issuance and renewal (the daemon reads its certificate once at start, so a renewed certificate needs a
restart), log shipping, metrics and alerting, disk-space monitoring, backups of the key and store, and the reverse
proxy for deployments that terminate TLS in front of the daemon (use `--insecure-http` only for that, on a private
path). The Rust standby's heartbeat prober (`sigil-witness standby --members https://...`) verifies member
certificates against the system roots, or `--ca-file` once that flag is wired into the CLI.
