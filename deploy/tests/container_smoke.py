"""Run the Rust witness image, and the one-witness compose template, the way an operator would.

    python deploy/tests/container_smoke.py image   [--image sigil-witness-rust]
    python deploy/tests/container_smoke.py compose [--image sigil-witness-rust]

``image``: `docker run` of Dockerfile.rust's image (built here if absent) on a throwaway TLS witness:
  * a start on an empty volume is refused (no store is ever created by `run`);
  * `init-store` creates the store, and running it again changes nothing;
  * `run` with TLS and an admin listener, read-only root, no capabilities: the image's HEALTHCHECK
    (pointed at the TLS listener by SIGIL_HEALTH_URL) goes healthy, a client verifies /v0/info over
    HTTPS with the CA, and an operator call on the public port is refused;
  * `docker restart` and SIGKILL + start keep the witness identity;
  * the image's default HEALTHCHECK is healthy on a plain-HTTP start;
  * after the volume is deleted, a start is refused again.
``compose``: the same through deploy/compose/docker-compose.witness.yml with its .env.example filled in:
  config checks, the documented init-store command, up, health, restart and SIGKILL, down + up keeps
  the identity, and a deleted volume leaves the service refusing to serve (and empty: nothing re-creates it).

Needs Docker, the `cryptography` package and a free 7443 / 7900 on the host. Prints every command and,
on failure, `docker ps -a` and the container logs. Exit status 0 only if every check passed.
"""

import argparse
import json
import os
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
import time
import uuid
import urllib.error

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, HERE)

import fixture  # noqa: E402
import https_smoke  # noqa: E402

PUBLIC, ADMIN = "https://localhost:7443", "https://localhost:7900"
STORE = "/data/witness.redb"
REFUSAL = "no witness store exists here"


class Smoke(Exception):
    pass


def sh(*cmd, check=True, timeout=900, quiet=False):
    cmd = [str(c) for c in cmd]
    if not quiet:
        print("+ " + " ".join(shlex.quote(c) for c in cmd), flush=True)
    p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
    if not quiet:
        for text in (p.stdout, p.stderr):
            if text.strip():
                print(text.rstrip(), flush=True)
    if check and p.returncode != 0:
        raise Smoke(f"`{' '.join(cmd[:4])} ...` exited {p.returncode}")
    return p


def expect(cond, message):
    if not cond:
        raise Smoke(message)


def inspect_state(container):
    """``(status, started-at, health)`` of a container (health is "" when it has no healthcheck)."""
    fmt = "{{.State.Status}}|{{.State.StartedAt}}|{{if .State.Health}}{{.State.Health.Status}}{{end}}"
    out = sh("docker", "inspect", "-f", fmt, container, check=False, quiet=True).stdout.strip()
    parts = out.split("|")
    return tuple(parts) if len(parts) == 3 else ("missing", "", "")


def wait_healthy(container, since=None, timeout=120):
    """Wait until ``container`` is healthy. With ``since`` (a previous StartedAt) ignore the old process."""
    deadline = time.monotonic() + timeout
    state = ("missing", "", "")
    while time.monotonic() < deadline:
        state = inspect_state(container)
        status, started, health = state
        if since is not None and started == since:
            time.sleep(0.5)
            continue
        if health == "healthy":
            print(f"{container}: healthy", flush=True)
            return
        if health == "unhealthy" or status in ("exited", "dead", "missing"):
            raise Smoke(f"{container} is {status}/{health or 'no healthcheck'}, expected healthy")
        time.sleep(1)
    raise Smoke(f"{container} not healthy after {timeout}s (last state {state})")


def serving(url=PUBLIC, ca=None):
    try:
        https_smoke.info(url, ca)
        return True
    except Exception:  # noqa: BLE001 - any failure to answer is "not serving"
        return False


def retry(fn, what, timeout=30):
    """Run ``fn`` until it stops raising: a published port can take a moment to answer after `healthy`."""
    deadline = time.monotonic() + timeout
    while True:
        try:
            return fn()
        except (AssertionError, OSError, urllib.error.URLError, ValueError) as e:
            if time.monotonic() > deadline:
                raise Smoke(f"{what}: {e}")
            time.sleep(1)


class Env:
    """A fixture tree, the constellation ID, and the paths the checks use."""

    def __init__(self, workdir):
        self.dir = workdir
        self.cid = fixture.make(workdir)
        self.secrets = os.path.join(workdir, "secrets")
        self.config = os.path.join(workdir, "config")
        self.ca = os.path.join(self.config, "ca.pem")
        self.token = os.path.join(self.secrets, "admin-token")

    def check(self, pk=None):
        """The client and operator checks against the published ports; returns the witness key."""
        return retry(lambda: https_smoke.check(PUBLIC, self.ca, ADMIN, self.token, self.cid, pk), "https checks")


# ---------------------------------------------------------------- the image

def run_args(env):
    return ["run", "--key", "/run/secrets/witness-key.json", "--registry", "/config/registry.json",
            "--constellation", env.cid, "--store", STORE]


def image_mode(image, env, containers):
    suffix = uuid.uuid4().hex[:8]
    vol, name = f"sigil-smoke-data-{suffix}", f"sigil-smoke-{suffix}"
    created_volumes = [vol]
    mounts = ["-v", f"{env.secrets}:/run/secrets:ro", "-v", f"{env.config}:/config:ro"]
    hardening = ["--read-only", "--tmpfs", "/tmp", "--cap-drop", "ALL", "--security-opt", "no-new-privileges:true"]
    tls = ["--host", "0.0.0.0", "--port", "7443", "--tls-cert", "/run/secrets/tls.crt", "--tls-key", "/run/secrets/tls.key",
           "--admin-host", "0.0.0.0", "--admin-port", "7900", "--admin-token", "/run/secrets/admin-token"]
    health = ["--health-interval", "2s", "--health-timeout", "5s", "--health-retries", "5", "--health-start-period", "1s"]
    publish = ["-p", "127.0.0.1:7443:7443", "-p", "127.0.0.1:7900:7900"]

    def docker_run(*args, volume=vol, check=True):
        return sh("docker", "run", "--rm", *mounts, *hardening, "-v", f"{volume}:/data", image, *args, check=check)

    def start(cname, extra, *args):
        containers.append(cname)
        sh("docker", "run", "-d", "--name", cname, *mounts, *hardening, "-v", f"{vol}:/data", *health, *extra, image, *args)

    try:
        print("== the image: user, tools, entrypoint", flush=True)
        uid = sh("docker", "run", "--rm", "--entrypoint", "id", image, "-u").stdout.strip()
        expect(uid == "10001", f"image runs as uid {uid}, expected 10001")
        sh("docker", "run", "--rm", "--entrypoint", "curl", image, "--version")
        sh("docker", "run", "--rm", image, "--help")

        print("== run on an empty volume is refused and creates nothing", flush=True)
        empty = f"sigil-smoke-empty-{suffix}"
        created_volumes.append(empty)
        p = docker_run(*run_args(env), *tls, volume=empty, check=False)
        expect(p.returncode != 0, "run started on an empty volume")
        expect(REFUSAL in p.stdout + p.stderr, f"refusal does not say '{REFUSAL}'")
        listing = sh("docker", "run", "--rm", "--entrypoint", "ls", "-v", f"{empty}:/data", image, "-A", "/data").stdout
        expect(listing.strip() == "", f"the refused run left files in the volume: {listing!r}")

        print("== init-store, twice", flush=True)
        docker_run("init-store", *run_args(env)[1:])
        again = docker_run("init-store", *run_args(env)[1:])
        expect('"created":false' in again.stdout.replace(" ", ""), "a second init-store did not report created:false")

        print("== run with TLS and an admin listener", flush=True)
        start(name, [*publish, "-e", "SIGIL_HEALTH_URL=https://localhost:7443/v0/info",
                     "-e", "CURL_CA_BUNDLE=/config/ca.pem"], *run_args(env), *tls)
        wait_healthy(name)
        pk = env.check()
        print(f"witness key {pk}", flush=True)

        print("== docker restart (SIGTERM) keeps the identity", flush=True)
        since = inspect_state(name)[1]
        sh("docker", "restart", name)
        wait_healthy(name, since)
        expect(env.check(pk) == pk, "identity changed across restart")

        print("== SIGKILL + start keeps the identity", flush=True)
        since = inspect_state(name)[1]
        sh("docker", "kill", "-s", "KILL", name)
        sh("docker", "start", name)
        wait_healthy(name, since)
        expect(env.check(pk) == pk, "identity changed across SIGKILL")
        sh("docker", "stop", name)
        sh("docker", "rm", name)
        containers.remove(name)

        print("== the image's default HEALTHCHECK, plain HTTP on the same store", flush=True)
        plain = f"{name}-plain"
        start(plain, ["-p", "127.0.0.1:7000:7000"], *run_args(env), "--host", "0.0.0.0", "--port", "7000", "--insecure-http")
        wait_healthy(plain)
        sh("docker", "rm", "-f", plain)
        containers.remove(plain)

        print("== a deleted volume is refused", flush=True)
        sh("docker", "volume", "rm", vol)
        p = docker_run(*run_args(env), *tls, check=False)  # the volume is created again, empty
        expect(p.returncode != 0, "run started after its volume was deleted")
        expect(REFUSAL in p.stdout + p.stderr, f"refusal does not say '{REFUSAL}'")
    finally:
        if sys.exc_info()[0] is not None:
            sh("docker", "ps", "-a", check=False)
            for c in containers:
                sh("docker", "logs", "--tail", "80", c, check=False)
        for c in list(containers):
            sh("docker", "rm", "-f", c, check=False, quiet=True)
        for v in created_volumes:
            sh("docker", "volume", "rm", "-f", v, check=False, quiet=True)


# ---------------------------------------------------------------- the compose template

def env_file(env, path):
    """deploy/compose/.env.example with the test's values filled in (commented defaults are enabled)."""
    values = {"SIGIL_CONSTELLATION": env.cid, "SIGIL_PUBLIC_HOST": "localhost", "SIGIL_BIND": "127.0.0.1",
              "SIGIL_CA_FILE": "/config/ca.pem", "SIGIL_SECRETS_DIR": env.secrets, "SIGIL_CONFIG_DIR": env.config}
    with open(os.path.join(ROOT, "deploy", "compose", ".env.example")) as f:
        lines = f.read().splitlines()
    out, seen = [], set()
    for line in lines:
        m = re.match(r"#?\s*(SIGIL_[A-Z_]+)=", line)
        if m and m.group(1) in values and m.group(1) not in seen:
            out.append(f"{m.group(1)}={values[m.group(1)]}")
            seen.add(m.group(1))
        else:
            out.append(line)
    missing = set(values) - seen
    expect(not missing, f".env.example has no line for {sorted(missing)}: update this script or the example")
    with open(path, "w") as f:
        f.write("\n".join(out) + "\n")


def compose_mode(image, env):
    project = f"sigil-witness-smoke-{uuid.uuid4().hex[:6]}"
    envf = os.path.join(env.dir, "compose.env")
    env_file(env, envf)
    base = ["docker", "compose", "--env-file", envf, "-p", project,
            "-f", os.path.join(ROOT, "deploy", "compose", "docker-compose.witness.yml"),
            "-f", os.path.join(HERE, "compose-fast-health.yml")]

    def compose(*args, check=True, quiet=False):
        return sh(*base, *args, check=check, quiet=quiet)

    def container():
        cid = compose("ps", "-a", "-q", "witness", quiet=True).stdout.strip()
        expect(cid, "compose has no witness container")
        return cid.splitlines()[0]

    def data_volume():
        out = sh("docker", "volume", "ls", "-q", "--filter", f"label=com.docker.compose.project={project}",
                 "--filter", "label=com.docker.compose.volume=witness-data", quiet=True).stdout.split()
        expect(len(out) == 1, f"expected one witness-data volume, found {out}")
        return out[0]

    try:
        print("== the template, interpolated", flush=True)
        cfg = json.loads(compose("config", "--format", "json", quiet=True).stdout)["services"]["witness"]
        expect(cfg.get("read_only") is True and cfg.get("cap_drop") == ["ALL"], "witness is not read-only / cap_drop ALL")
        expect(cfg["command"][0] == "run" and "init-store" not in " ".join(cfg["command"]), "command must be a plain `run`")
        expect(any(p.get("host_ip") == "127.0.0.1" and p["target"] == 7900 for p in cfg["ports"]),
               "admin port is not published on loopback only")

        if sh("docker", "image", "inspect", image, check=False, quiet=True).returncode != 0:
            compose("build")

        print("== init-store, once, as documented in the compose file header", flush=True)
        init = ["run", "--rm", "-T", "--no-deps", "witness", "init-store", "--key=/run/secrets/witness_key",
                "--registry=/config/registry.json", f"--constellation={env.cid}", f"--store={STORE}"]
        compose(*init)
        expect('"created":false' in compose(*init).stdout.replace(" ", ""), "a second init-store did not report created:false")

        print("== up", flush=True)
        compose("up", "-d")
        wait_healthy(container())
        pk = env.check()
        print(f"witness key {pk}", flush=True)

        print("== SIGKILL (restart policy brings it back)", flush=True)
        since = inspect_state(container())[1]
        compose("kill", "-s", "SIGKILL", "witness")
        compose("up", "-d")
        wait_healthy(container(), since)
        expect(env.check(pk) == pk, "identity changed across SIGKILL")

        print("== down, up: the volume keeps the store", flush=True)
        compose("down")
        compose("up", "-d")
        wait_healthy(container())
        expect(env.check(pk) == pk, "identity changed across down/up")

        print("== lose the volume", flush=True)
        vol = data_volume()
        compose("down")
        sh("docker", "volume", "rm", vol)
        compose("up", "-d")
        cid = container()
        deadline = time.monotonic() + 25
        while time.monotonic() < deadline:
            expect(not serving(PUBLIC, env.ca), "the witness is serving from a deleted volume")
            expect(inspect_state(cid)[2] != "healthy", "the witness reports healthy from a deleted volume")
            time.sleep(1)
        logs = compose("logs", "--no-color", "witness", quiet=True).stdout
        expect(REFUSAL in logs, f"the container log does not say '{REFUSAL}'")
        print("refused as expected:", [ln for ln in logs.splitlines() if REFUSAL in ln][0][:200], flush=True)
        listing = compose("run", "--rm", "-T", "--no-deps", "--entrypoint", "ls", "witness", "-A", "/data").stdout
        expect(listing.strip() == "", f"something re-created files in the lost volume: {listing!r}")
    finally:
        if sys.exc_info()[0] is not None:
            compose("ps", "-a", check=False)
            compose("logs", "--no-color", "--tail=80", check=False)
        compose("down", "-v", "--remove-orphans", check=False, quiet=True)


def main(argv=None):
    p = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    p.add_argument("mode", choices=["image", "compose"])
    p.add_argument("--image", default="sigil-witness-rust")
    a = p.parse_args(argv)
    if shutil.which("docker") is None:
        print("docker is not installed", file=sys.stderr)
        return 2
    containers = []
    workdir = tempfile.mkdtemp(prefix="sigil-container-smoke-")
    try:
        env = Env(workdir)
        if a.mode == "image":
            if sh("docker", "image", "inspect", a.image, check=False, quiet=True).returncode != 0:
                sh("docker", "build", "-f", os.path.join(ROOT, "Dockerfile.rust"), "-t", a.image, ROOT)
            image_mode(a.image, env, containers)
        else:
            compose_mode(a.image, env)
    except Smoke as e:
        print(f"\nFAIL: {e}", file=sys.stderr)
        return 1
    finally:
        shutil.rmtree(workdir, ignore_errors=True)
    print(f"\nOK: {a.mode}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
