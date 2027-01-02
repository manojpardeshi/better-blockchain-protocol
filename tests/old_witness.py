"""Build the older Rust witnesses pinned in ``tests/ci_parts.OLD_WITNESS`` and run the tests that need them.

    python tests/old_witness.py key              # cache key: changes exactly when a pin does
    python tests/old_witness.py build DIR        # DIR/<commit>/sigil-witness, built if absent
    python tests/old_witness.py test DIR         # build, then each pin's tests with SIGIL_OLD_WITNESS_BIN

``test`` fails if a test fails, is skipped, or none runs. A commit missing from a shallow checkout is fetched
from ``origin`` by its hash.
"""

import hashlib
import os
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)

from tests.ci_parts import OLD_WITNESS  # noqa: E402

BINARY = "sigil-witness"


def key() -> str:
    return hashlib.sha256(" ".join(sorted(OLD_WITNESS)).encode()).hexdigest()[:16]


def git(*args: str) -> int:
    return subprocess.run(["git", "-C", ROOT, *args]).returncode


def build(out: str) -> dict:
    """``{commit: path of its binary}``. The builds share one target directory, outside ``out``."""
    out = os.path.abspath(out)
    binaries = {c: os.path.join(out, c, BINARY) for c in OLD_WITNESS}
    missing = [c for c, path in binaries.items() if not os.path.isfile(path)]
    if not missing:
        return binaries
    with tempfile.TemporaryDirectory() as work:
        target = os.path.join(work, "target")
        for commit in missing:
            if git("cat-file", "-e", commit + "^{commit}") != 0 and git("fetch", "--no-tags", "--depth=1",
                                                                          "origin", commit) != 0:
                sys.exit(f"old witness: cannot fetch commit {commit} (see tests/ci_parts.OLD_WITNESS)")
            src, tar = os.path.join(work, commit), os.path.join(work, commit + ".tar")
            if git("archive", "--format=tar", "-o", tar, commit, "rust") != 0:
                sys.exit(f"old witness: cannot export {commit}")
            shutil.unpack_archive(tar, src, "tar")
            # The builds share a target directory and ``git archive`` dates the files at the commit: cargo would
            # take a tree older than the last build for already built and hand back the previous pin's binary.
            for base, _dirs, files in os.walk(src):
                for name in files:
                    os.utime(os.path.join(base, name))
            subprocess.run(["cargo", "build", "--release", "--locked", "-p", BINARY, "--manifest-path",
                            os.path.join(src, "rust", "Cargo.toml")],
                           env=dict(os.environ, CARGO_TARGET_DIR=target), check=True)
            os.makedirs(os.path.dirname(binaries[commit]), exist_ok=True)
            # copy then rename, so an interrupted run does not leave half a binary that a later one trusts
            shutil.copy2(os.path.join(target, "release", BINARY), binaries[commit] + ".part")
            os.replace(binaries[commit] + ".part", binaries[commit])
    return binaries


def run_tests(names: list) -> int:
    """In a child process whose environment already names the old binary (the skip decorators read it on
    import): a skip is a failure here."""
    result = unittest.TextTestRunner(verbosity=2).run(unittest.defaultTestLoader.loadTestsFromNames(names))
    if result.skipped or not result.testsRun:
        print(f"old witness: {len(result.skipped)} skipped, {result.testsRun} run", file=sys.stderr)
        return 1
    return 0 if result.wasSuccessful() else 1


def test(out: str) -> int:
    status = 0
    for commit, path in build(out).items():
        print(f"== old witness {commit[:12]}: {' '.join(OLD_WITNESS[commit])}", flush=True)
        env = dict(os.environ, SIGIL_OLD_WITNESS_BIN=path, SIGIL_REQUIRE_RUST="1")
        status |= subprocess.run([sys.executable, os.path.abspath(__file__), "_run", *OLD_WITNESS[commit]],
                                 env=env, cwd=ROOT).returncode
    return status


if __name__ == "__main__":
    command, rest = (sys.argv[1] if len(sys.argv) > 1 else ""), sys.argv[2:]
    if command == "key" and not rest:
        print(key())
    elif command == "build" and len(rest) == 1:
        build(rest[0])
    elif command == "test" and len(rest) == 1:
        sys.exit(test(rest[0]))
    elif command == "_run" and rest:
        sys.exit(run_tests(rest))
    else:
        sys.exit("usage: old_witness.py key | build DIR | test DIR")
