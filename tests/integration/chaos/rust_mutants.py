"""Deliberately broken builds of the Rust witness, to show the chaos checks catch Rust bugs too.

``build(name, workdir)`` copies ``rust/`` (sources only) into ``workdir``, applies one
source mutation and builds ``sigil-witness`` there; the product tree is never touched.
Each mutation must match exactly once, so a refactor cannot silently disarm it.

* ``nopersist``: ``Witness::persist`` queues an empty batch, so records (votes, bindings)
  never reach the store and a SIGKILL makes the witness forget what it voted.
* ``noawait``: SPEND replies without waiting for its batch to be durable, and commits take 15 ms
  (an fsync's latency), so a SIGKILL between reply and commit loses a vote a client holds.
* ``noexpiry``: SPEND newly binds on an expired authorisation (SPEC §5.1 step 4), and ignores the veto of
  release certificates, which would refuse the same request (§5.8).

Building takes a few minutes the first time (``workdir/target`` is reused afterwards), so
the tests that use these run only with ``SIGIL_CHAOS_RUST_MUTANTS=1``.
"""

import os
import shutil
import subprocess

from .cluster import ROOT

MUTATIONS = {
    "nopersist": ("src/witness.rs",
                  "        entries.extend(stamp.filter(|_| keep_stamp_burns()).map(stamp_entry));\n        self.store.submit(entries)",
                  "        let _ = (sigil, rec, stamp);\n        self.store.submit(vec![])"),
    # Two edits: reply without waiting, and a 15 ms commit (an fsync's latency), so that the window
    # between reply and commit is wide enough for a random SIGKILL to land in it.
    "noawait": [("src/server.rs", "app.w.store.wait_async(seq).await; // persist before answering (SPEC §5)",
                 "let _ = seq; // MUTANT: answer before the commit"),
                ("src/store.rs", "    txn.commit()?;\n    crate::failpoint!(\"commit:after_commit\");\n    Ok(())",
                 "    std::thread::sleep(std::time::Duration::from_millis(15));\n    txn.commit()?;\n    Ok(())")],
    "noexpiry": [("src/witness.rs", "let needs_seal = now > expires || stampless;", "let needs_seal = stampless;"),
                 ("src/witness.rs", "if refuse && !late_ok {", "if false && refuse && !late_ok {")],
}


def build(name: str, workdir: str) -> str:
    """Path of the mutated ``sigil-witness`` binary (built if needed)."""
    src = os.path.join(workdir, f"rust-{name}")
    if os.path.exists(src):
        shutil.rmtree(src)
    shutil.copytree(os.path.join(ROOT, "rust"), src, ignore=shutil.ignore_patterns("target", "fuzz", "proofs"))
    edits = MUTATIONS[name]
    for rel, old, new in (edits if isinstance(edits, list) else [edits]):
        path = os.path.join(src, "sigil-witness", rel)
        with open(path) as f:
            text = f.read()
        if text.count(old) != 1:
            raise RuntimeError(f"mutation {name}: {old!r} occurs {text.count(old)} times in {rel}")
        with open(path, "w") as f:
            f.write(text.replace(old, new))
    env = dict(os.environ, CARGO_TARGET_DIR=os.path.join(workdir, "target"))
    subprocess.run(["cargo", "build", "--release", "--locked", "-p", "sigil-witness",
                    "--manifest-path", os.path.join(src, "Cargo.toml")], env=env, check=True,
                   capture_output=True)
    out = os.path.join(workdir, f"sigil-witness-{name}")
    shutil.copy2(os.path.join(workdir, "target", "release", "sigil-witness"), out)
    return out
