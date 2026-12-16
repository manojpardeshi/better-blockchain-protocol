# Contributing

## Running the checks

Python suite (needs Python 3.10 or newer and `cryptography`; takes about ten minutes):

    pip install cryptography
    python3 -m unittest discover

Lint (same rule set as CI, configured in `pyproject.toml`):

    pip install ruff
    ruff check .

Rust witness:

    cargo build --release --locked --manifest-path rust/Cargo.toml
    cargo test --release --locked --manifest-path rust/Cargo.toml
    cargo test --release --locked --manifest-path rust/sigil-witness/proofs/Cargo.toml --test bugs
    python3 bench/interop.py

Formal models (needs Java 21; downloads TLC and TLAPS on first run):

    formal/check.sh

See `docs/VERIFICATION.md` and `docs/VERIFY_RUST.md` for the proofs, fuzz targets and
nightly runs, and `tests/integration` for the multi-process integration and chaos tests.

Container images, compose files and systemd units (`Dockerfile*`, `docker-compose.yml`, `deploy/`) run only in the
`containers` CI job; with Docker, `python deploy/tests/container_smoke.py image|compose` and
`SIGIL_COMPOSE_SMOKE=1 python -m unittest -v tests.integration.test_daemon_ops.DockerComposeTests` run the same
checks locally (`deploy/tests/systemd_smoke.sh` needs a disposable systemd host and sudo).

## Formatting

* **Python**: `ruff check .` is the only gate (rule set in `pyproject.toml`); there is no autoformatter.
* **Rust**: the code is formatted with `rustfmt` at its default settings (no `rustfmt.toml`), and CI fails on
  unformatted code. Before pushing run

      cargo fmt --all --manifest-path rust/Cargo.toml
      cargo fmt --manifest-path rust/sigil-witness/proofs/Cargo.toml
      cargo fmt --manifest-path rust/sigil-witness/fuzz/Cargo.toml

  (the proofs and fuzz crates are separate workspaces, so `--all` on `rust/` does not reach them). CI runs the
  same commands with `-- --check` (`cargo fmt --all --check` on the workspace). A change that only reformats goes in
  its own commit, apart from any change of behaviour, so that review and `git blame` stay readable. The
  CI check arrives with the one-time reformat of the existing tree; until that lands, format only the lines you touch.

## Wire changes

The wire format is defined in `docs/WIRE.md`. A change to it goes in this order:

1. Update `docs/WIRE.md` first.
2. Implement it in **both** the Python reference (`sigil/`) and the Rust witness (`rust/`).
3. Regenerate the golden vectors and commit them with the change:

       PYTHONPATH=. python3 rust/sigil-witness/tests/gen_vectors.py > rust/sigil-witness/tests/vectors.json

   CI compares the generator's output with the committed file and runs the interop test.

## Tests

Never weaken a test to make a change pass: do not skip, delete, loosen or add
`expectedFailure` to an existing test. If a test is wrong, explain why in the pull request.
A bug fix comes with a regression test that fails without the fix.

## Security issues

Report them privately; see `SECURITY.md`.
