#!/bin/sh
# Exercise deploy/systemd on a host that runs systemd as PID 1 with passwordless sudo (a GitHub-hosted runner).
#
#   deploy/tests/systemd_smoke.sh verify
#       systemd-analyze verify on both units (stub binaries where the real ones are not installed) and an
#       advisory `systemd-analyze security --offline=true` report. Changes /etc/sysusers.d and installs stub
#       binaries only if they are absent.
#   deploy/tests/systemd_smoke.sh service /path/to/sigil-witness
#       Follows deploy/README.md "First start" literally for the Rust unit with throwaway credentials: installs
#       the binary, account, credentials and environment file, runs the one-time init-store, enables and starts the
#       unit, checks HTTPS /v0/info and the admin listener, restarts it, SIGKILLs it (systemd must restart it), runs
#       the README's preflight, then deletes the store and checks that the service refuses to serve.
#
# Needs: sudo, systemd, python3 with `cryptography` (deploy/tests/fixture.py), a free 7443 and 7900. It writes
# under /etc/sigil-witness, /var/lib/sigil-witness, /etc/systemd/system and /usr/local/bin: run it on a
# disposable machine. It removes what it installed when it ends.
set -eu

HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$HERE/../.." && pwd)
UNITS=$ROOT/deploy/systemd
UNIT=sigil-witness-rust
MODE=${1:-}

# ---------------------------------------------------------------- verify
verify() {
    # The account the units run as, installed from the shipped sysusers file (README step 1).
    sudo systemd-sysusers "$UNITS/sigil-witness.sysusers"
    getent passwd sigil-witness
    made_stub_rust=0
    made_stub_python=0
    if [ ! -e /usr/local/bin/sigil-witness ]; then
        sudo install -D -m 0755 /bin/true /usr/local/bin/sigil-witness
        made_stub_rust=1
    fi
    if [ ! -e /opt/sigil/venv/bin/python ]; then
        sudo install -D -m 0755 /bin/true /opt/sigil/venv/bin/python
        made_stub_python=1
    fi
    status=0
    for unit in sigil-witness-rust sigil-witness-python; do
        echo "== systemd-analyze verify $unit.service"
        out=$(systemd-analyze verify "$UNITS/$unit.service" 2>&1) && rc=0 || rc=$?
        [ -z "$out" ] || echo "$out"
        if [ "$rc" -ne 0 ]; then
            echo "FAIL: systemd-analyze verify exited $rc for $unit.service"
            status=1
        fi
        if echo "$out" | grep -Eiq 'unknown (key|section|lvalue|assignment)|invalid|failed to parse|not executable'; then
            echo "FAIL: systemd does not accept $unit.service as written"
            status=1
        fi
    done
    # Advisory: how exposed systemd rates each unit (lower is better); never fails the job.
    for unit in sigil-witness-rust sigil-witness-python; do
        echo "== systemd-analyze security --offline=true $unit.service (advisory)"
        systemd-analyze security --offline=true --no-pager "$UNITS/$unit.service" 2>&1 | tail -n 60 || true
    done
    [ "$made_stub_rust" -eq 0 ] || sudo rm -f /usr/local/bin/sigil-witness
    [ "$made_stub_python" -eq 0 ] || sudo rm -rf /opt/sigil
    return "$status"
}

# ---------------------------------------------------------------- service
FX=""
dump() {
    echo "---- systemctl status"
    sudo systemctl status "$UNIT" --no-pager -l 2>&1 | tail -n 40 || true
    echo "---- journal"
    sudo journalctl -u "$UNIT" --no-pager -n 80 2>&1 || true
    echo "---- /var/lib/sigil-witness"
    sudo ls -la /var/lib/sigil-witness 2>&1 || true
}
cleanup() {
    rc=$?
    set +e
    [ "$rc" -eq 0 ] || dump
    sudo systemctl stop "$UNIT" 2>/dev/null
    sudo systemctl disable "$UNIT" 2>/dev/null
    sudo systemctl reset-failed "$UNIT" 2>/dev/null
    sudo rm -f "/etc/systemd/system/$UNIT.service" /usr/local/bin/sigil-witness /etc/sysusers.d/sigil-witness.conf
    sudo rm -rf /etc/sigil-witness /var/lib/sigil-witness
    sudo systemctl daemon-reload
    [ -z "$FX" ] || rm -rf "$FX"
    exit "$rc"
}

fail() {
    echo "FAIL: $*" >&2
    exit 1
}

check() {
    python3 "$HERE/https_smoke.py" --url https://localhost:7443 --ca "$FX/config/ca.pem" \
        --admin-url https://localhost:7900 --token-file "$FX/token" --constellation "$CID" "$@"
}

wait_serving() {
    i=0
    while [ "$i" -lt 45 ]; do
        if check >/dev/null 2>&1; then
            return 0
        fi
        i=$((i + 1))
        sleep 1
    done
    check || true
    fail "$UNIT is not serving HTTPS after 45s"
}

service() {
    BIN=${1:?usage: systemd_smoke.sh service /path/to/sigil-witness}
    [ -x "$BIN" ] || fail "$BIN is not an executable"
    trap cleanup EXIT
    FX=$(mktemp -d)
    python3 "$HERE/fixture.py" "$FX" >/dev/null
    CID=$(cat "$FX/cid")

    echo "== README step 1: account, credentials, configuration"
    sudo install -m 0755 "$BIN" /usr/local/bin/sigil-witness
    sudo systemd-sysusers "$UNITS/sigil-witness.sysusers"
    sudo install -d -m 0755 /etc/sigil-witness
    sudo install -d -m 0700 /etc/sigil-witness/credentials
    sudo install -m 0644 "$FX/config/registry.json" /etc/sigil-witness/registry.json
    sudo install -m 0600 "$FX/secrets/witness-key.json" /etc/sigil-witness/credentials/witness-key.json
    sudo install -m 0600 "$FX/secrets/tls.key" /etc/sigil-witness/credentials/tls.key
    sudo install -m 0644 "$FX/secrets/tls.crt" /etc/sigil-witness/credentials/tls.crt
    sudo install -m 0600 /dev/null /etc/sigil-witness/credentials/admin-token
    head -c 32 /dev/urandom | base64 | sudo tee /etc/sigil-witness/credentials/admin-token >/dev/null
    sudo cat /etc/sigil-witness/credentials/admin-token >"$FX/token"
    sudo install -m 0644 "$UNITS/witness.env.example" /etc/sigil-witness/witness.env
    sudo sed -i "s|^SIGIL_CONSTELLATION=.*|SIGIL_CONSTELLATION=$CID|" /etc/sigil-witness/witness.env
    grep -q "^SIGIL_CONSTELLATION=$CID\$" /etc/sigil-witness/witness.env || sudo grep -n SIGIL_ /etc/sigil-witness/witness.env

    echo "== README step 2: init-store, once"
    sudo install -d -m 0700 -o sigil-witness -g sigil-witness /var/lib/sigil-witness
    sudo /usr/local/bin/sigil-witness init-store \
        --key /etc/sigil-witness/credentials/witness-key.json --registry /etc/sigil-witness/registry.json \
        --constellation "$CID" --store /var/lib/sigil-witness/witness.redb
    sudo chown -R sigil-witness:sigil-witness /var/lib/sigil-witness
    sudo chmod -R go-rwx /var/lib/sigil-witness

    echo "== README step 3: install and start the unit"
    sudo install -m 0644 "$UNITS/$UNIT.service" /etc/systemd/system/
    sudo systemctl daemon-reload
    sudo systemctl enable --now "$UNIT"
    wait_serving
    systemctl is-active "$UNIT"
    PK=$(check)
    echo "witness key $PK"

    echo "== the service runs as the unprivileged account, secrets are not on its command line"
    pid=$(systemctl show -p MainPID --value "$UNIT")
    user=$(stat -c %U "/proc/$pid")
    [ "$user" = "sigil-witness" ] || fail "main process runs as '$user'"
    if sudo tr '\0' ' ' <"/proc/$pid/cmdline" | grep -qF "$(cat "$FX/token")"; then
        fail "the admin token is on the command line"
    fi

    echo "== systemctl restart keeps the identity"
    sudo systemctl restart "$UNIT"
    wait_serving
    [ "$(check "--pk=$PK")" = "$PK" ] || fail "identity changed across restart"

    echo "== SIGKILL: systemd restarts it (Restart=on-failure)"
    sudo systemctl kill -s KILL "$UNIT"
    sleep 1
    wait_serving
    [ "$(systemctl show -p NRestarts --value "$UNIT")" -ge 1 ] || fail "systemd did not restart the killed unit"
    [ "$(check "--pk=$PK")" = "$PK" ] || fail "identity changed across SIGKILL"

    echo "== README step 4: preflight from a client's point of view"
    python3 - "$FX" "$CID" <<'PY'
import json, sys
fx, cid = sys.argv[1:]
json.dump({"constellations": {cid: ["https://localhost:7443"]}, "ca": f"{fx}/config/ca.pem"},
          open(f"{fx}/directory.json", "w"))
PY
    (cd "$ROOT" && python3 -m testnet.preflight --registry "$FX/config/registry.json" \
        --directory "$FX/directory.json" --require-tls)

    echo "== a lost store: the service must refuse to serve, and must not re-create it"
    sudo systemctl stop "$UNIT"
    sudo rm -f /var/lib/sigil-witness/witness.redb
    # Type=exec: `start` returns once the binary is running; the refusal follows, and Restart=on-failure retries.
    sudo systemctl start "$UNIT" || true
    i=0
    while [ "$i" -lt 12 ]; do
        if check >/dev/null 2>&1; then
            fail "the witness serves after its store was deleted"
        fi
        i=$((i + 1))
        sleep 1
    done
    sudo journalctl -u "$UNIT" --no-pager -n 40 | grep -q "no witness store exists here" ||
        fail "the journal does not show the lost-store refusal"
    if sudo test -e /var/lib/sigil-witness/witness.redb; then
        fail "the service re-created the deleted store"
    fi
    sudo systemctl stop "$UNIT"
    echo "OK: service"
}

case "$MODE" in
    verify) verify ;;
    service) shift; service "$@" ;;
    *) echo "usage: $0 verify | service /path/to/sigil-witness" >&2; exit 2 ;;
esac
