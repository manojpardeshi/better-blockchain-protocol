//! Crash injection in `init-store` and `keygen`, the one-time steps that create a witness's files
//! (docs/VERIFICATION.md §4d; the store-level sweep is `tests/crash_sweep.rs`).
//!
//! The real binary runs with the cargo feature `failpoints` (the test build) and aborts at the K-th
//! hit of every point it reaches: the store's batches and commits, `init:store_built` (the store is
//! complete under its temporary name), `init:renamed`, `init:dir_synced`, the stamp sidecar's
//! creation, and a key file's temporary write and link. After each crash:
//!
//! * the store path is absent or a complete, initialised store (never a half-created file that
//!   neither `run` nor a retried `init-store` could use);
//! * `init-store` run again succeeds and ends in the state an uninterrupted run reaches (for
//!   `--stamps`, with the pinned public key equal to the sidecar's, whichever run made it);
//! * a key file is absent or complete (`load_key` reads it), and `keygen` can be run again.
//!
//! `SIGIL_CRASH_JOBS` sets the parallelism (default 3).

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::Mutex;

use sigil_witness::json::{parse, Json};
use sigil_witness::store::{dump_state, Store};

const BIN: &str = env!("CARGO_BIN_EXE_sigil-witness");

fn jobs() -> usize {
    std::env::var("SIGIL_CRASH_JOBS")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(3)
}

fn run(args: &[&str], env: &[(&str, String)]) -> Output {
    let mut c = Command::new(BIN);
    c.args(args)
        .env_remove("SIGIL_FP_AT")
        .env_remove("SIGIL_FP_TRACE")
        .env_remove("SIGIL_FP_MUTANT");
    for (k, v) in env {
        c.env(k, v);
    }
    c.output().unwrap()
}

struct Fixture {
    root: PathBuf,
    keys: Vec<String>,
    registry: String,
    cid: String,
}

fn fixture(tag: &str) -> Fixture {
    let root = std::env::temp_dir().join(format!(
        "sigil-initsweep-{tag}-{}-{}",
        std::process::id(),
        rand::random::<u32>()
    ));
    std::fs::create_dir_all(&root).unwrap();
    let mut keys = vec![];
    for i in 0..4 {
        let k = root.join(format!("k{i}.json"));
        assert!(run(&["keygen", "--out", k.to_str().unwrap()], &[])
            .status
            .success());
        keys.push(k.to_str().unwrap().to_string());
    }
    let reg = root.join("registry.json");
    let pubs: Vec<String> = (0..4)
        .map(|i| root.join(format!("k{i}.pub")).to_str().unwrap().to_string())
        .collect();
    let mut args = vec![
        "genesis",
        "--name",
        "init",
        "--out",
        reg.to_str().unwrap(),
        "--dead-man",
        "100",
        "--keys",
    ];
    args.extend(pubs.iter().map(String::as_str));
    args.push("--committee");
    args.extend(pubs.iter().map(String::as_str));
    let g = run(&args, &[]);
    assert!(g.status.success());
    Fixture {
        root,
        keys,
        registry: reg.to_str().unwrap().to_string(),
        cid: String::from_utf8(g.stdout).unwrap().trim().to_string(),
    }
}

/// `init-store` arguments for variant `v` with the store at `store`.
fn init_args<'a>(f: &'a Fixture, v: &str, store: &'a str) -> Vec<&'a str> {
    let mut a = vec![
        "init-store",
        "--key",
        &f.keys[0],
        "--registry",
        &f.registry,
        "--constellation",
        &f.cid,
        "--store",
        store,
    ];
    match v {
        "stamps" => a.push("--stamps"),
        "adopt" => a.push("--adopt"),
        "standby" => a.push("--standby"),
        "standby-wait" => a.extend(["--standby", "--wait"]),
        _ => {}
    }
    a
}

fn points(trace: &Path) -> BTreeMap<String, u64> {
    let mut m = BTreeMap::new();
    for l in std::fs::read_to_string(trace).unwrap_or_default().lines() {
        *m.entry(l.to_string()).or_default() += 1;
    }
    m
}

/// The store without what differs between runs (the freshly generated stamp key).
fn comparable(path: &Path) -> BTreeMap<String, String> {
    dump_state(path)
        .unwrap_or_else(|e| panic!("{}: {e}", path.display()))
        .into_iter()
        .filter(|(k, _)| !k.starts_with("stamp_key\0"))
        .map(|(k, v)| {
            let text = String::from_utf8(v).unwrap();
            // A standby member records when it started standing by: the wall clock differs per run.
            if k.starts_with("standby\0") {
                if let Ok(Json::Obj(mut m)) = parse(text.as_bytes()) {
                    m.remove("since");
                    return (k, Json::Obj(m).canonical_string());
                }
            }
            (k, text)
        })
        .collect()
}

fn sidecar_matches_pin(store: &Path) -> Result<(), String> {
    let side = PathBuf::from(format!("{}.stamps.json", store.display()));
    let state = dump_state(store).map_err(|e| e.to_string())?;
    let pinned = state.get("stamp_key\0").ok_or("no pinned stamp key")?;
    let pinned = parse(pinned).map_err(|e| e.to_string())?;
    let file = parse(&std::fs::read(&side).map_err(|e| format!("{}: {e}", side.display()))?)
        .map_err(|e| e.to_string())?;
    for k in ["n", "e"] {
        if pinned.get(k) != file.get(k) {
            return Err(format!(
                "the pinned stamp key differs from {} in {k}",
                side.display()
            ));
        }
    }
    Ok(())
}

fn check_crash(
    f: &Fixture,
    v: &str,
    name: &str,
    k: u64,
    baseline: &BTreeMap<String, String>,
    mutant: Option<&str>,
) -> Vec<String> {
    let dir = f
        .root
        .join(format!("run-{v}-{}-{k}", name.replace(':', "_")));
    std::fs::create_dir_all(&dir).unwrap();
    let store = dir.join("w.redb");
    let s = store.to_str().unwrap();
    let args = init_args(f, v, s);
    let mut bad = vec![];
    let mut env = vec![("SIGIL_FP_AT", format!("{name}:{k}"))];
    env.extend(mutant.map(|m| ("SIGIL_FP_MUTANT", m.to_string())));
    let o = run(&args, &env);
    use std::os::unix::process::ExitStatusExt;
    if o.status.signal() != Some(6) && !o.status.success() {
        bad.push(format!(
            "neither crashed at the point nor finished: {:?} {}",
            o.status,
            String::from_utf8_lossy(&o.stderr)
        ));
    }
    // 1. the store path holds nothing or a complete store.
    if store.exists() {
        match Store::open(&store) {
            Ok((st, loaded)) => {
                if loaded.init.is_none() {
                    bad.push("a store path with no init marker was left behind".into());
                }
                st.close();
            }
            Err(e) => bad.push(format!(
                "a store that cannot be opened was left behind: {e}"
            )),
        }
    } else {
        let role = if v.starts_with("standby") {
            "standby"
        } else {
            "run"
        };
        let mut a = vec![
            role,
            "--key",
            &f.keys[0],
            "--registry",
            &f.registry,
            "--constellation",
            &f.cid,
            "--store",
            s,
        ];
        a.extend(["--insecure-http", "--port", "0"]);
        let r = run(&a, &[]);
        if r.status.success() || store.exists() {
            bad.push("`run` on a missing store did not refuse cleanly".into());
        }
    }
    // 2. init-store again finishes the job.
    let r = run(&args, &[]);
    if !r.status.success() {
        bad.push(format!(
            "init-store cannot be retried: {}",
            String::from_utf8_lossy(&r.stderr)
        ));
        return bad;
    }
    if &comparable(&store) != baseline {
        bad.push("after the retry the store differs from an uninterrupted init-store's".into());
    }
    if v == "stamps" {
        if let Err(e) = sidecar_matches_pin(&store) {
            bad.push(e);
        }
    }
    let again = run(&args, &[]);
    if !again.status.success()
        || !String::from_utf8_lossy(&again.stdout).contains("\"created\":false")
    {
        bad.push("init-store is not idempotent after the retry".into());
    }
    let _ = std::fs::remove_dir_all(&dir);
    bad
}

/// Violations of every crash point of `init-store` variant `v` (with the deliberate bug `mutant`, if any), and the point count.
fn sweep_init(v: &str, mutant: Option<&str>) -> (Vec<String>, usize) {
    let f = fixture(v);
    // Baseline: the points reached, and the final store.
    let dir = f.root.join("base");
    std::fs::create_dir_all(&dir).unwrap();
    let store = dir.join("w.redb");
    let trace = dir.join("trace.txt");
    let mut benv = vec![("SIGIL_FP_TRACE", trace.to_str().unwrap().to_string())];
    benv.extend(mutant.map(|m| ("SIGIL_FP_MUTANT", m.to_string())));
    let o = run(&init_args(&f, v, store.to_str().unwrap()), &benv);
    assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
    let baseline = comparable(&store);
    let pts: Vec<(String, u64)> = points(&trace)
        .into_iter()
        .flat_map(|(n, c)| (1..=c).map(move |k| (n.clone(), k)))
        .collect();
    assert!(
        (mutant.is_some() || pts.iter().any(|(n, _)| n == "init:renamed"))
            && pts.iter().any(|(n, _)| n.starts_with("commit:")),
        "{pts:?}"
    );
    let queue = Mutex::new(pts.clone());
    let failures = Mutex::new(vec![]);
    std::thread::scope(|sc| {
        for _ in 0..jobs() {
            sc.spawn(|| loop {
                let Some((n, k)) = queue.lock().unwrap().pop() else {
                    break;
                };
                let bad = check_crash(&f, v, &n, k, &baseline, mutant);
                if !bad.is_empty() {
                    failures
                        .lock()
                        .unwrap()
                        .push(format!("{v} at {n}:{k}: {}", bad.join(" | ")));
                }
            });
        }
    });
    let failures = failures.into_inner().unwrap();
    let _ = std::fs::remove_dir_all(&f.root);
    (failures, pts.len())
}

#[test]
fn init_store_survives_a_crash_at_every_point() {
    let mut total = 0;
    for v in ["witness", "stamps", "adopt", "standby", "standby-wait"] {
        let (failures, n) = sweep_init(v, None);
        for x in failures.iter().take(8) {
            eprintln!("VIOLATION {x}");
        }
        assert!(
            failures.is_empty(),
            "init-store {v}: {} of {n} crash points violate the contract",
            failures.len()
        );
        eprintln!("init-store [{v}]: {n} crash points, all legal");
        total += n;
    }
    eprintln!("init-store: {total} crash points in all");
    assert!(total > 50);
}

#[test]
fn building_the_store_in_place_is_caught() {
    // The mutant `init_in_place` builds the store where it stays (no temporary name, no rename): a
    // crash leaves a store path with no marker, which the sweep must report.
    let (failures, _) = sweep_init("witness", Some("init_in_place"));
    assert!(
        !failures.is_empty(),
        "the in-place init-store mutant was not caught"
    );
    eprintln!("mutant init_in_place: caught ({})", failures[0]);
}

/// Violations at every crash point of `keygen` (with the deliberate bug `mutant`, if any).
fn keygen_sweep(mutant: Option<&str>) -> Vec<String> {
    let f = fixture("keygen");
    let base = f.root.join("kbase");
    std::fs::create_dir_all(&base).unwrap();
    let trace = base.join("trace.txt");
    let kf = base.join("k.json");
    let mut benv = vec![("SIGIL_FP_TRACE", trace.to_str().unwrap().to_string())];
    benv.extend(mutant.map(|m| ("SIGIL_FP_MUTANT", m.to_string())));
    assert!(run(&["keygen", "--out", kf.to_str().unwrap()], &benv)
        .status
        .success());
    let pts: Vec<(String, u64)> = points(&trace)
        .into_iter()
        .flat_map(|(n, c)| (1..=c).map(move |k| (n.clone(), k)))
        .collect();
    assert!(pts.iter().any(|(n, _)| n.starts_with("file:")), "{pts:?}");
    let mut bad = vec![];
    for (n, k) in &pts {
        let dir = f.root.join(format!("kg-{}-{k}", n.replace(':', "_")));
        std::fs::create_dir_all(&dir).unwrap();
        let out = dir.join("k.json");
        let mut env = vec![("SIGIL_FP_AT", format!("{n}:{k}"))];
        env.extend(mutant.map(|m| ("SIGIL_FP_MUTANT", m.to_string())));
        let o = run(&["keygen", "--out", out.to_str().unwrap()], &env);
        if o.status.success() {
            bad.push(format!("the point {n}:{k} was not reached"));
            continue;
        }
        if out.exists() {
            match parse(&std::fs::read(&out).unwrap()) {
                Ok(v)
                    if v.get("seed").is_some()
                        && v.get("pk").and_then(Json::as_str).map(str::len) == Some(64) => {}
                _ => bad.push(format!("{n}:{k}: a key file was left half written")),
            }
        }
        // The key can be made again, unless a whole key is there (which keygen refuses to replace).
        if !out.exists()
            && !dir.join("k.pub").exists()
            && !run(&["keygen", "--out", out.to_str().unwrap()], &[])
                .status
                .success()
        {
            bad.push(format!("{n}:{k}: keygen cannot be retried"));
        }
    }
    let _ = std::fs::remove_dir_all(&f.root);
    bad
}

#[test]
fn keygen_leaves_no_half_written_key() {
    assert_eq!(keygen_sweep(None), Vec::<String>::new());
}

#[test]
fn writing_a_key_in_place_is_caught() {
    assert!(
        !keygen_sweep(Some("key_not_atomic")).is_empty(),
        "the non-atomic key file mutant was not caught"
    );
}
