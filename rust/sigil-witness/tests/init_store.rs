//! `init-store` and the refusal of an uninitialised store (the process-level behaviour of
//! `main.rs`; `tests/integration/test_store_init.py` runs the same matrix against both daemons).

use std::path::Path;
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_sigil-witness");

fn run(args: &[&str]) -> Output {
    Command::new(BIN).args(args).output().unwrap()
}

fn setup(tag: &str, keys: usize) -> (std::path::PathBuf, Vec<String>, String) {
    let dir = std::env::temp_dir().join(format!(
        "sigil-init-{tag}-{}-{}",
        std::process::id(),
        rand::random::<u64>()
    ));
    std::fs::create_dir_all(&dir).unwrap();
    let mut key_files = vec![];
    let mut pubs = vec![];
    for i in 0..keys {
        let k = dir.join(format!("k{i}.json"));
        assert!(run(&["keygen", "--out", k.to_str().unwrap()])
            .status
            .success());
        pubs.push(dir.join(format!("k{i}.pub")).to_str().unwrap().to_string());
        key_files.push(k.to_str().unwrap().to_string());
    }
    let mut args = vec!["genesis", "--name", "init", "--out"];
    let reg = dir.join("registry.json");
    args.push(reg.to_str().unwrap());
    args.push("--keys");
    args.extend(pubs.iter().map(String::as_str));
    let g = run(&args);
    assert!(g.status.success(), "{}", String::from_utf8_lossy(&g.stderr));
    (
        dir,
        key_files,
        String::from_utf8(g.stdout).unwrap().trim().to_string(),
    )
}

fn common<'a>(
    sub: &'a str,
    key: &'a str,
    reg: &'a str,
    cid: &'a str,
    store: &'a str,
) -> Vec<&'a str> {
    vec![
        sub,
        "--key",
        key,
        "--registry",
        reg,
        "--constellation",
        cid,
        "--store",
        store,
    ]
}

#[test]
fn run_refuses_a_missing_or_empty_store_and_creates_nothing() {
    let (dir, keys, cid) = setup("missing", 1);
    let reg = dir.join("registry.json");
    let store = dir.join("w.redb");
    let args = common(
        "run",
        &keys[0],
        reg.to_str().unwrap(),
        &cid,
        store.to_str().unwrap(),
    );
    for extra in [vec![], vec!["--require-existing-store"]] {
        let mut a = args.clone();
        a.extend(extra);
        let out = run(&a);
        assert!(!out.status.success());
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(
            err.contains("init-store") && err.contains("rotate"),
            "{err}"
        );
        assert!(
            !Path::new(&store).exists(),
            "a refused start created the store"
        );
    }
    std::fs::write(&store, b"").unwrap();
    let out = run(&args);
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("init-store"));
    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn init_store_is_idempotent_and_binds_the_store_to_its_key() {
    let (dir, keys, cid) = setup("bind", 2);
    let reg = dir.join("registry.json");
    let store = dir.join("w.redb");
    let init = common(
        "init-store",
        &keys[0],
        reg.to_str().unwrap(),
        &cid,
        store.to_str().unwrap(),
    );
    let first = run(&init);
    assert!(
        first.status.success(),
        "{}",
        String::from_utf8_lossy(&first.stderr)
    );
    assert!(String::from_utf8_lossy(&first.stdout).contains("\"created\":true"));
    assert!(
        !dir.join("w.redb.init-tmp").exists(),
        "the work file is renamed into place"
    );
    let again = run(&init);
    assert!(again.status.success());
    assert!(String::from_utf8_lossy(&again.stdout).contains("\"created\":false"));
    // another key on this store: refused by init-store
    let other = common(
        "init-store",
        &keys[1],
        reg.to_str().unwrap(),
        &cid,
        store.to_str().unwrap(),
    );
    let out = run(&other);
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("belongs to witness key"));
    // a join mode that differs from the recorded one is refused too
    let mut adopt = init.clone();
    adopt.push("--adopt");
    assert!(!run(&adopt).status.success());
    // a standby command on a witness store
    let standby = common(
        "standby",
        &keys[0],
        reg.to_str().unwrap(),
        &cid,
        store.to_str().unwrap(),
    );
    assert!(!run(&standby).status.success());
    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn a_leftover_work_file_is_discarded_and_init_store_completes() {
    let (dir, keys, cid) = setup("tmp", 1);
    let reg = dir.join("registry.json");
    let store = dir.join("w.redb");
    std::fs::write(dir.join("w.redb.init-tmp"), b"half a store").unwrap(); // an init killed mid-creation
    let init = common(
        "init-store",
        &keys[0],
        reg.to_str().unwrap(),
        &cid,
        store.to_str().unwrap(),
    );
    let out = run(&init);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(store.exists() && !dir.join("w.redb.init-tmp").exists());
    let _ = std::fs::remove_dir_all(dir);
}
