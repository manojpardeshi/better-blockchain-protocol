"""Write the files one throwaway witness needs: key, one-witness registry, TLS CA and certificate, admin token.

    python deploy/tests/fixture.py DIR

Layout (what deploy/compose/docker-compose.witness.yml expects, so the same tree serves the plain
container smoke test and the compose template):

    DIR/secrets/witness-key.json  tls.crt  tls.key  admin-token
    DIR/config/registry.json  ca.pem
    DIR/cid                       the constellation ID

The certificate covers ``localhost`` and 127.0.0.1. Everything is made world-readable (0644/0755):
the container runs as uid 10001, which on a CI runner is not the user that owns the files. A real
deployment uses ``chown 10001`` and 0400 instead (deploy/README.md). Throwaway material only.
"""

import os
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, ROOT)

from tests.tls_pki import Pki  # noqa: E402


def witnessd(*args: str) -> str:
    env = dict(os.environ, PYTHONPATH=ROOT)
    out = subprocess.run([sys.executable, "-m", "sigil.witnessd", *args], cwd=ROOT, env=env,
                         capture_output=True, text=True, check=False)
    if out.returncode != 0:
        raise SystemExit(f"sigil.witnessd {' '.join(args)} failed: {out.stderr or out.stdout}")
    return out.stdout


def make(directory: str) -> str:
    """Create the tree under ``directory`` and return the constellation ID."""
    directory = os.path.abspath(directory)
    secrets, config = os.path.join(directory, "secrets"), os.path.join(directory, "config")
    for d in (directory, secrets, config):
        os.makedirs(d, exist_ok=True)
        os.chmod(d, 0o755)
    key = os.path.join(secrets, "witness-key.json")
    witnessd("keygen", "--out", key)
    cid = witnessd("genesis", "--name", "container-smoke", "--keys", key, "--out",
                   os.path.join(config, "registry.json")).strip().splitlines()[-1].strip()
    pki = Pki(directory, "smoke")
    cert, tls_key = pki.issue("server", dns=("localhost",), ips=("127.0.0.1",))
    os.replace(cert, os.path.join(secrets, "tls.crt"))
    os.replace(tls_key, os.path.join(secrets, "tls.key"))
    os.replace(pki.ca_file, os.path.join(config, "ca.pem"))
    with open(os.path.join(secrets, "admin-token"), "w") as f:
        f.write(os.urandom(24).hex() + "\n")
    with open(os.path.join(directory, "cid"), "w") as f:
        f.write(cid + "\n")
    for d in (secrets, config):
        for name in os.listdir(d):
            os.chmod(os.path.join(d, name), 0o644)
    return cid


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    print(make(sys.argv[1]))
