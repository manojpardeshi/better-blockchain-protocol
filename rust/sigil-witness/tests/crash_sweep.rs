//! Crash injection at every store write point of the Rust witness (docs/VERIFICATION.md §4d).
//!
//! SPEC §5: a vote, release, freeze or handover must be durable *before* the witness answers. The
//! Python store is swept statement by statement (`tests/test_crash_sweep.py`); this is the same
//! check for the redb store, run through the real HTTP handlers (`server::router_with_tokens`,
//! `standby_router`), so the order "handler -> witness -> store -> durable -> reply" is part of what
//! is tested.
//!
//! **Worlds.** The golden scripts of `tests/vectors.json` (written by the Python reference) drive
//! every operation the store sees: SPEND, RELEASE (also of CONTESTED records), FREEZE, SETTLE, ADOPT,
//! gossip, rotation and succession steps (STANDBY, MIRROR, note_release, SUCCEED), stamp redemption,
//! each from the point of view of one member, the *witness under test* (`TARGETS`). Only its steps
//! are run, against a durable store; the scripts carry every argument, so no other member is needed.
//!
//! **Points.** The test build has the cargo feature `failpoints` (`src/failpoint.rs`; a release build
//! has none, see `release_build_has_no_failpoints`). A child process (this very test binary, re-run
//! on `child_entry`) executes the steps and aborts, with no destructor and no flush, at the K-th hit
//! of one named point: `submit:*` (a batch queued), `commit:*` (inside the writer's transaction, before
//! and after `commit()`, after the waiters were released), `server:after_wait` (durable, reply not yet
//! written), `witness:stamp_redeemed`, and, in the power-loss modes, `backend:before_sync` and
//! `backend:after_sync` inside redb's own `sync_data`. Every point a scenario reaches is swept.
//!
//! **Models.** *kill*: the process dies and the operating system keeps every write it was given (a
//! SIGKILL; redb's own write cache is lost). *lose*: redb runs on a backend that holds writes until
//! `sync_data` and drops all unsynced ones at the crash (a power cut that loses the page cache).
//! *random*: the same, but a random, partly torn subset of the unsynced writes survives (a power cut
//! mid-write-back). redb commits with `Durability::Immediate` (one `fdatasync` after the data and the
//! checksummed commit slot are written, 1-phase commit): a crash leaves the previous commit or the new
//! one, never a mixture, and reopening after one repairs the file. The sweep verifies that claim for
//! this store rather than assuming it.
//!
//! **What must hold after reopening** (`verify`):
//! 1. the store is exactly the state after the first K whole submitted batches, for some K (no partial
//!    multi-row update is visible: a batch lands entirely or not at all);
//! 2. K is at least the batch that produced the last reply the client received (an answered vote,
//!    release, freeze, ... is never lost; a reply is never sent before its commit is durable);
//! 3. the interrupted step and the rest of the script can be retried on the reopened store: the
//!    answers are those of the reference (the interrupted step may instead answer as a repeat of a
//!    step that had already become durable), and the final store equals the one of an uninterrupted run;
//! 4. with stamps: no stamp the script redeemed can be redeemed again after the crash, and a crash
//!    never burns a stamp without the vote it paid for being durable too (the retry with the same stamp
//!    then succeeds).
//!
//! **Mutants** (`MUTANTS`): the sweep is shown to have teeth by running it against builds broken on
//! purpose (`SIGIL_FP_MUTANT`, source in `failpoint.rs`/`store.rs`/`witness.rs`/`server.rs`, compiled
//! only with the feature): a reply sent before its commit, records never written, a commit with
//! `Durability::None`, a drive that ignores `fsync`, one batch split into several transactions, a
//! freeze never written, a stamp burned in its own batch before the vote, a stamp burn never written.
//! Each must produce at least one violation.
//!
//! `SIGIL_CRASH_JOBS` sets the number of parallel child processes (default 3);
//! `SIGIL_CRASH_FULL=1` sweeps the power-loss models on every target (default: one per script).

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicI64, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use axum::body::{to_bytes, Body};
use axum::http::Request;
use axum::Router;
use sigil_witness::charter::{charter_hash, Registry};
use sigil_witness::crypto::KeyPair;
use sigil_witness::json::{obj, parse, Json};
use sigil_witness::paging::{page_digest, Source};
use sigil_witness::stamps::StampKey;
use sigil_witness::store::{dump_state, Store};
use sigil_witness::succession::Standby;
use sigil_witness::testkit::spend_request;
use sigil_witness::witness::{Error, Witness};
use tower_service::Service;

/// `(script, witness under test)`: every member of the golden scripts that writes to its store.
const TARGETS: [(&str, &str); 19] = [
    // A hand-over in pages: FREEZE answered in pages, ADOPT and STANDBY from staged pages.
    ("paged", "p0"),
    ("paged", "n0"),
    ("paged", "k0"),
    ("rotation", "o0"),
    ("rotation", "n1"),
    ("rotation", "r3"),
    ("compaction", "a0"),
    ("compaction", "x0"),
    ("compaction", "k0"),
    ("succession", "c0"),
    ("succession", "k0"),
    ("succession", "k1"),
    ("succession", "n0"),
    ("succession", "w0"),
    ("gossip", "g0"),
    ("limits", "l0"),
    ("limits", "l3"),
    ("limits", "m0"),
    ("stamps", "s0"),
];

/// Per script, the target whose power-loss sweeps run by default (all of them with SIGIL_CRASH_FULL=1).
const POWER_TARGETS: [(&str, &str); 7] = [
    ("paged", "n0"),
    ("rotation", "o0"),
    ("compaction", "a0"),
    ("succession", "k0"),
    ("gossip", "g0"),
    ("limits", "l3"),
    ("stamps", "s0"),
];

/// `(mutant, script, witness, model, what it breaks)`.
const MUTANTS: [(&str, &str, &str, &str, &str); 9] = [
    (
        "two_txns",
        "paged",
        "n0",
        "kill",
        "a paged ADOPT written as several transactions",
    ),
    (
        "reply_before_commit",
        "stamps",
        "s0",
        "kill",
        "the handler answers without waiting for the commit",
    ),
    (
        "nopersist_records",
        "stamps",
        "s0",
        "kill",
        "records are never written",
    ),
    (
        "none_durability",
        "stamps",
        "s0",
        "kill",
        "commits with Durability::None",
    ),
    (
        "skip_fsync",
        "stamps",
        "s0",
        "lose",
        "a drive that acknowledges a flush it did not do",
    ),
    (
        "two_txns",
        "rotation",
        "o0",
        "kill",
        "one atomic batch written as several transactions",
    ),
    (
        "skip_freeze_write",
        "rotation",
        "o0",
        "kill",
        "a freeze that is never written",
    ),
    (
        "stamp_split",
        "stamps",
        "s0",
        "kill",
        "a stamp burned in a batch of its own, before the vote",
    ),
    (
        "stamp_not_persisted",
        "stamps",
        "s0",
        "kill",
        "a stamp burn that is never written",
    ),
];

fn jobs() -> usize {
    std::env::var("SIGIL_CRASH_JOBS")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(3)
}

fn full() -> bool {
    std::env::var("SIGIL_CRASH_FULL").is_ok_and(|v| v == "1")
}

// ------------------------------------------------------------------------------ scripts

fn vectors() -> Json {
    let text = std::fs::read(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/vectors.json"))
        .expect("vectors.json");
    parse(&text).expect("vectors parse")
}

/// The script `name` and, for the stamp script, its stamp key.
fn script_of(name: &str) -> (Json, Option<Json>) {
    let v = vectors();
    if name == "stamps" {
        let st = v.get("stamps").unwrap();
        (st.get("script").unwrap().clone(), st.get("key").cloned())
    } else {
        (
            v.get(name)
                .unwrap_or_else(|| panic!("no script {name}"))
                .clone(),
            None,
        )
    }
}

fn s<'a>(v: &'a Json, k: &str) -> &'a str {
    v.get(k)
        .and_then(Json::as_str)
        .unwrap_or_else(|| panic!("missing string {k}"))
}

/// The steps of `wut`, with their index in the script.
fn steps_of<'a>(script: &'a Json, wut: &str) -> Vec<&'a Json> {
    script
        .get("steps")
        .and_then(Json::as_arr)
        .unwrap()
        .iter()
        .filter(|st| s(st, "who") == wut)
        .collect()
}

// ------------------------------------------------------------------------------ the member under test

/// The pages of an `adopt_pages` or `enter_pages` step, as staged: canonical bytes.
fn page_bytes(pages: &Json) -> Vec<Arc<Vec<u8>>> {
    let pages = pages.as_arr().expect("pages");
    pages.iter().map(|p| Arc::new(p.canonical())).collect()
}

enum Member {
    W(Arc<Witness>),
    S(Arc<Standby>),
}

struct Who {
    m: Member,
    store: Arc<Store>,
    now: Arc<AtomicI64>,
    cid: String,
}

fn open_who(
    script: &Json,
    wut: &str,
    stamp_key: Option<&Json>,
    path: &Path,
) -> Result<Who, String> {
    let regs = script.get("registries").unwrap();
    let cid = s(script, "cid").to_string();
    let spec = script.get("witnesses").and_then(|w| w.get(wut)).unwrap();
    let kp = KeyPair::from_py_seed(&hex::decode(s(spec, "py_seed")).unwrap());
    let reg = Registry::from_json(regs.get(s(spec, "registry")).unwrap())?;
    let now = Arc::new(AtomicI64::new(0));
    let n2 = now.clone();
    let clock = Box::new(move || n2.load(Ordering::SeqCst) as i128);
    let (store, loaded) = Store::open(path)?;
    // A restarted member is told the constellation its store belongs to (a standby may have been
    // handed a later one than the script's first).
    let bound = loaded
        .standby
        .as_ref()
        .and_then(|x| x.get("constellation"))
        .and_then(Json::as_str)
        .map(str::to_string);
    let cid = bound
        .or_else(|| loaded.member.as_ref().map(|(c, _)| c.clone()))
        .unwrap_or(cid);
    let m = if spec.get("standby") == Some(&Json::Bool(true)) {
        now.store(
            spec.get("now").and_then(Json::as_int).unwrap() as i64,
            Ordering::SeqCst,
        );
        let wait = spec.get("wait") == Some(&Json::Bool(true));
        Member::S(Arc::new(Standby::open(
            kp,
            reg,
            &cid,
            store.clone(),
            loaded,
            clock,
            wait,
        )?))
    } else {
        let adopt = spec.get("adopt") == Some(&Json::Bool(true));
        let mut w = Witness::open_with(kp, reg, &cid, store.clone(), loaded, clock, adopt)?;
        if spec.get("stamps") == Some(&Json::Bool(true)) {
            w = w.with_stamps(StampKey::from_json(stamp_key.expect("stamp key")).unwrap());
        }
        Member::W(Arc::new(w))
    };
    Ok(Who { m, store, now, cid })
}

impl Who {
    fn router(&self) -> Router {
        match &self.m {
            Member::W(w) => {
                sigil_witness::server::router_with_tokens(w.clone(), Some("adm".into()), None, None)
            }
            Member::S(sb) => {
                sigil_witness::server::standby_router(sb.clone(), Some("adm".into()), None, vec![])
            }
        }
    }

    /// The charter this member's registry has for `(cid, version)`, as its hash.
    fn charter_of(&self, cid: &Json, version: &Json) -> String {
        let reg = match &self.m {
            Member::W(w) => w.registry(),
            Member::S(s) => s.registry(),
        };
        let v = version.as_int().unwrap();
        charter_hash(&reg.charter(cid.as_str().unwrap(), v).unwrap().body)
    }

    /// `handover_begin`, every `handover_page` and `handover_commit`: the reply that ends it.
    async fn paged_calls(&self, app: &Router, b: &Json) -> (u16, String) {
        let (cid, version) = (b.get("constellation").unwrap(), b.get("version").unwrap());
        let pages = b.get("pages").and_then(Json::as_arr).unwrap();
        let data: Vec<Vec<u8>> = pages.iter().map(Json::canonical).collect();
        let begin = obj([
            ("constellation", cid.clone()),
            ("version", version.clone()),
            ("charter", Json::str(self.charter_of(cid, version))),
            (
                "pages",
                Json::Arr(data.iter().map(|p| Json::str(page_digest(p))).collect()),
            ),
            (
                "bytes",
                Json::Int(data.iter().map(Vec::len).sum::<usize>() as i128),
            ),
        ]);
        let (code, reply) = http(app, "handover_begin", &begin).await;
        let ok = match decode(&reply) {
            Ok(v) => v,
            Err(_) => return (code, reply),
        };
        if ok.get("adopted") == Some(&Json::Bool(true)) {
            let done = obj([("constellation", cid.clone()), ("version", version.clone())]);
            return (code, obj([("ok", done)]).canonical_string());
        }
        let name = ok.get("handover").unwrap().clone();
        for (i, page) in pages.iter().enumerate() {
            let body = obj([
                ("handover", name.clone()),
                ("index", Json::Int(i as i128)),
                ("page", page.clone()),
            ]);
            let (code, reply) = http(app, "handover_page", &body).await;
            if code != 200 {
                return (code, reply);
            }
        }
        let mut commit = vec![("handover".to_string(), name)];
        if let Some(ck) = b.get("checkpoint") {
            commit.push(("checkpoint".to_string(), ck.clone()));
        }
        http(
            app,
            "handover_commit",
            &Json::Obj(commit.into_iter().collect()),
        )
        .await
    }

    /// The call `op` as a library call (waiting for its batch to be durable, as the handler does).
    fn call(&self, op: &str, a: &[Json]) -> Result<Json, Error> {
        let (r, seq) = match &self.m {
            Member::W(w) => match op {
                "spend" => w.spend(&a[0]),
                "release" => w.release(&a[0], &a[1]),
                "status" => w.status_at(&a[0], a.get(1)),
                "heartbeat" => w.heartbeat(&a[0]),
                "freeze" => w.freeze_with(&a[0], a.get(1)),
                "adopt" => w.adopt_with(&a[0], &a[1], a[2].as_arr().unwrap(), a.get(3)),
                "adopt_pages" => {
                    let pages = page_bytes(&a[2]);
                    w.adopt_from(&a[0], &a[1], Source::Pages(&pages), a.get(3))
                }
                "freeze_paged" => {
                    let page = a[1].as_int().unwrap() as usize;
                    w.freeze_paged(&a[0], None, Some(page))
                }
                "snapshot_page" => w.snapshot_page(&a[0]),
                "settle" => w.settle(&a[0]),
                "settled_records" => (Ok(w.settled_records()), 0),
                "record" => (
                    Ok(a[0]
                        .as_str()
                        .and_then(|x| w.record(x))
                        .map(|r| r.to_json())
                        .unwrap_or(Json::Null)),
                    0,
                ),
                "sell_stamp" => w.sell_stamp(&a[0]),
                "gossip" => w.gossip(&a[0]),
                "proofs" => (Ok(w.proofs()), 0),
                "charters" => (Ok(w.registry().to_json()), 0),
                op => panic!("unknown op {op}"),
            },
            Member::S(m) => match op {
                "enter" => m.enter(&a[0], &a[1], a[2].as_arr().unwrap(), a.get(3)),
                "enter_pages" => {
                    let pages = page_bytes(&a[2]);
                    m.enter_from(&a[0], &a[1], Source::Pages(&pages), a.get(3))
                }
                "succeed_paged" => {
                    let page = a[2].as_int().unwrap() as usize;
                    m.succeed_paged(&a[0], a.get(1), None, Some(page))
                }
                "snapshot_page" => m.snapshot_page(&a[0]),
                "mirror" => m.mirror_bind(&a[0]),
                "note_release" => m.note_release(&a[0], &a[1]),
                "observe" => (Ok(Json::Bool(m.observe(&a[0], a[1].as_str().unwrap()))), 0),
                "dead" => (Ok(Json::Bool(m.dead())), 0),
                "succeed" => m.succeed(&a[0], a.get(1), a.get(2)),
                "settled_records" => (Ok(m.settled_records()), 0),
                "snapshot" => (Ok(m.snapshot()), 0),
                "status" => m.status_at(&a[0], a.get(1)),
                "gossip" => m.gossip(&a[0]),
                "charters" => (Ok(m.registry().to_json()), 0),
                op => panic!("unknown standby op {op}"),
            },
        };
        self.store.wait(seq);
        r
    }

    /// The HTTP call (`method`, body) of a step, or `None` if the step is no wire call.
    fn wire(&self, op: &str, a: &[Json]) -> Option<(&'static str, Json)> {
        let o = |kv: Vec<(&str, Json)>| {
            Json::Obj(kv.into_iter().map(|(k, v)| (k.to_string(), v)).collect())
        };
        let opt = |mut kv: Vec<(&'static str, Json)>, name: &'static str, v: Option<&Json>| {
            if let Some(v) = v {
                kv.push((name, v.clone()));
            }
            kv
        };
        Some(match (&self.m, op) {
            (Member::W(_), "spend") => ("spend", o(vec![("request", a[0].clone())])),
            (Member::W(_), "release") => (
                "release",
                o(vec![("sigil", a[0].clone()), ("proof", a[1].clone())]),
            ),
            (Member::W(_), "status") => {
                let mut body = vec![("sigil", a[0].clone())];
                if let Some(g) = a.get(1) {
                    body.push(("gen", g.clone()));
                }
                ("status", o(body))
            }
            (Member::W(_), "heartbeat") => ("heartbeat", o(vec![("challenge", a[0].clone())])),
            (Member::W(_), "freeze") => (
                "freeze",
                o(opt(vec![("charter", a[0].clone())], "checkpoint", a.get(1))),
            ),
            (Member::W(_), "adopt") => {
                let kv = vec![
                    ("constellation", a[0].clone()),
                    ("version", a[1].clone()),
                    ("snapshots", a[2].clone()),
                ];
                ("adopt", o(opt(kv, "checkpoint", a.get(3))))
            }
            // Not one call: `paged_calls` sends the pages and commits them.
            (Member::W(_), "adopt_pages") | (Member::S(_), "enter_pages") => {
                let kv = vec![
                    ("constellation", a[0].clone()),
                    ("version", a[1].clone()),
                    ("pages", a[2].clone()),
                ];
                ("handover", o(opt(kv, "checkpoint", a.get(3))))
            }
            (Member::W(_), "freeze_paged") => (
                "freeze",
                o(vec![
                    ("charter", a[0].clone()),
                    ("page_bytes", a[1].clone()),
                ]),
            ),
            (Member::S(_), "succeed_paged") => {
                let mut body = vec![("charter", a[0].clone()), ("page_bytes", a[2].clone())];
                body.push(("sigs", a[1].clone()));
                ("succeed", o(body))
            }
            (_, "snapshot_page") => ("snapshot_page", a[0].clone()),
            (Member::W(_), "settle") => ("settle", o(vec![("settlement", a[0].clone())])),
            (Member::W(_), "settled_records") | (Member::S(_), "settled_records") => {
                ("settled", o(vec![]))
            }
            (Member::W(_), "sell_stamp") => ("sell_stamp", o(vec![("blinded", a[0].clone())])),
            (Member::W(_), "gossip") | (Member::S(_), "gossip") => ("gossip", a[0].clone()),
            (Member::S(_), "enter") => {
                let kv = vec![
                    ("constellation", a[0].clone()),
                    ("version", a[1].clone()),
                    ("snapshots", a[2].clone()),
                ];
                ("standby", o(opt(kv, "checkpoint", a.get(3))))
            }
            (Member::S(_), "mirror") => ("mirror", o(vec![("request", a[0].clone())])),
            (Member::S(_), "status") => {
                let mut body = vec![("sigil", a[0].clone())];
                if let Some(g) = a.get(1) {
                    body.push(("gen", g.clone()));
                }
                ("status", o(body))
            }
            (Member::S(_), "note_release") => (
                "note_release",
                o(vec![("sigil", a[0].clone()), ("entry", a[1].clone())]),
            ),
            (Member::S(_), "succeed") => {
                let mut kv = vec![("charter", a[0].clone())];
                if let Some(x) = a.get(1) {
                    kv.push(("sigs", x.clone()));
                }
                ("succeed", o(opt(kv, "checkpoint", a.get(2))))
            }
            _ => return None,
        })
    }
}

/// Steps that change nothing durable: after a restart they only have to be run again to rebuild
/// what a member keeps in memory (heartbeat observations, ...).
fn is_pure(op: &str) -> bool {
    matches!(
        op,
        "observe"
            | "dead"
            | "snapshot"
            | "record"
            | "charters"
            | "proofs"
            | "status"
            | "settled_records"
            | "heartbeat"
    )
}

/// One HTTP call through the real router: `(status code, body)`.
async fn http(app: &Router, method: &str, body: &Json) -> (u16, String) {
    let req = Request::builder()
        .method("POST")
        .uri(format!("/v0/{method}"))
        .header("authorization", "Bearer adm")
        .header("content-type", "application/json")
        .body(Body::from(body.canonical()))
        .unwrap();
    let resp = app.clone().call(req).await.unwrap();
    let code = resp.status().as_u16();
    let bytes = to_bytes(resp.into_body(), usize::MAX).await.unwrap();
    (code, String::from_utf8(bytes.to_vec()).unwrap())
}

/// What the wire reply says, as the call's own result.
fn decode(body: &str) -> Result<Json, Error> {
    let v = parse(body.as_bytes()).expect("reply is JSON");
    match v.get("error").and_then(Json::as_str) {
        None => Ok(v.get("ok").cloned().unwrap_or(Json::Null)),
        Some("conflict") => Err(Error::Conflict(
            v.get("vote").filter(|x| **x != Json::Null).cloned(),
        )),
        Some("rejected") => Err(Error::Rejected(s(&v, "message").to_string())),
        Some(_) => Err(Error::BadRequest(s(&v, "message").to_string())),
    }
}

/// Does `got` match the reference's recorded `expect`?
fn matches_expect(got: &Result<Json, Error>, step: &Json) -> bool {
    let want = step.get("expect").unwrap();
    match (got, want.get("error").and_then(Json::as_str)) {
        (Ok(x), None) => x.canonical_string() == want.get("ok").unwrap().canonical_string(),
        (Err(Error::Conflict(vote)), Some("conflict")) => {
            vote.clone().unwrap_or(Json::Null) == *want.get("vote").unwrap()
        }
        (Err(Error::Rejected(m)), Some("rejected")) => m == s(want, "message"),
        (Err(Error::BadRequest(_)), Some("bad_request")) => true,
        _ => false,
    }
}

// ------------------------------------------------------------------------------ child

fn env(k: &str) -> String {
    std::env::var(k).unwrap_or_else(|_| panic!("{k} not set"))
}

/// One whole line, or none: the abort of a failpoint (on another thread, the store's writer) waits
/// for it. Linux cuts a write short at a page boundary when the process is killed under it, and a
/// half-written answer is neither the reply the client got nor no reply.
fn append(path: &Path, line: &str) {
    use std::io::Write;
    #[cfg(feature = "failpoints")]
    let _whole = sigil_witness::failpoint::hold_abort();
    let mut f = std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(path)
        .unwrap();
    f.write_all(line.as_bytes()).unwrap();
}

/// Not a test: the entry point of the child processes this file starts (`run_child`). Without
/// `SIGIL_CRASH_SCRIPT` it does nothing.
#[test]
fn child_entry() {
    let Ok(name) = std::env::var("SIGIL_CRASH_SCRIPT") else {
        return;
    };
    let (script, stamp_key) = script_of(&name);
    let wut = env("SIGIL_CRASH_WUT");
    let dir = PathBuf::from(env("SIGIL_CRASH_DIR"));
    let who = open_who(&script, &wut, stamp_key.as_ref(), &dir.join("w.redb")).expect("open");
    let app = who.router();
    let rt = tokio::runtime::Builder::new_multi_thread()
        .worker_threads(2)
        .enable_all()
        .build()
        .unwrap();
    let answers = dir.join("answers.jsonl");
    append(
        &answers,
        &format!(
            "{}\n",
            obj([("open", Json::Int(who.store.last_submitted() as i128))]).canonical_string()
        ),
    );
    for (idx, step) in steps_of(&script, &wut).into_iter().enumerate() {
        who.now.store(
            step.get("now").and_then(Json::as_int).unwrap() as i64,
            Ordering::SeqCst,
        );
        let (op, a) = (
            s(step, "op"),
            step.get("args").and_then(Json::as_arr).unwrap(),
        );
        let (code, body) = match who.wire(op, a) {
            Some(("handover", b)) => rt.block_on(who.paged_calls(&app, &b)),
            Some((method, b)) => rt.block_on(http(&app, method, &b)),
            None => {
                let _ = who.call(op, a);
                (0, String::new())
            }
        };
        // The client has the reply: from here a crash must not lose what it says.
        let ok = code == 0 || matches_expect(&decode(&body), step);
        let line = obj([
            ("idx", Json::Int(idx as i128)),
            ("code", Json::Int(code as i128)),
            ("seq", Json::Int(who.store.last_submitted() as i128)),
            ("body", Json::str(&body)),
            ("op", Json::str(op)),
            ("match", Json::Bool(ok)),
        ]);
        append(&answers, &format!("{}\n", line.canonical_string()));
    }
    #[cfg(feature = "failpoints")]
    sigil_witness::failpoint::flush_all(); // an orderly end: the operating system writes everything back
}

#[derive(Clone, Default)]
struct Run {
    script: String,
    wut: String,
    /// `(point, ordinal)` to abort at.
    at: Option<(String, u64)>,
    /// `lose`, `random` or `kill`.
    model: String,
    seed: u64,
    delay_ms: u64,
    mutant: Option<String>,
    trace: bool,
    batches: bool,
}

struct Outcome {
    dir: PathBuf,
    crashed: bool,
    code: Option<i32>,
}

static TMP: Mutex<Option<PathBuf>> = Mutex::new(None);

fn scratch(tag: &str) -> PathBuf {
    let mut t = TMP.lock().unwrap();
    let root = t.get_or_insert_with(|| {
        let p = std::env::temp_dir().join(format!(
            "sigil-crash-sweep-{}-{}",
            std::process::id(),
            rand::random::<u32>()
        ));
        std::fs::create_dir_all(&p).unwrap();
        p
    });
    let d = root.join(format!("{tag}-{}", rand::random::<u32>()));
    std::fs::create_dir_all(&d).unwrap();
    d
}

fn run_child(r: &Run) -> Outcome {
    let dir = scratch(&format!("{}-{}", r.script, r.wut));
    let mut c = Command::new(std::env::current_exe().unwrap());
    c.args(["--exact", "child_entry", "--nocapture", "--test-threads=1"])
        .env("SIGIL_CRASH_SCRIPT", &r.script)
        .env("SIGIL_CRASH_WUT", &r.wut)
        .env("SIGIL_CRASH_DIR", &dir)
        .env_remove("SIGIL_FP_AT")
        .env_remove("SIGIL_FP_MUTANT")
        .env_remove("SIGIL_FP_POWERLOSS")
        .stdout(Stdio::null())
        .stderr(Stdio::null());
    if let Some((n, k)) = &r.at {
        c.env("SIGIL_FP_AT", format!("{n}:{k}"));
    }
    if r.trace {
        c.env("SIGIL_FP_TRACE", dir.join("trace.txt"));
    }
    if r.batches {
        c.env("SIGIL_FP_BATCHES", dir.join("batches.jsonl"));
    }
    if r.model != "kill" {
        c.env("SIGIL_FP_POWERLOSS", &r.model)
            .env("SIGIL_FP_SEED", r.seed.to_string());
    }
    if r.delay_ms > 0 {
        c.env("SIGIL_FP_DELAY_MS", r.delay_ms.to_string());
    }
    if let Some(m) = &r.mutant {
        c.env("SIGIL_FP_MUTANT", m);
    }
    let mut child = c.spawn().expect("spawn child");
    let start = Instant::now();
    let status = loop {
        if let Some(st) = child.try_wait().unwrap() {
            break st;
        }
        if start.elapsed() > Duration::from_secs(120) {
            let _ = child.kill();
            panic!("child {} {} hung at {:?}", r.script, r.wut, r.at);
        }
        std::thread::sleep(Duration::from_millis(2));
    };
    use std::os::unix::process::ExitStatusExt;
    Outcome {
        dir,
        crashed: status.signal() == Some(6),
        code: status.code(),
    }
}

// ------------------------------------------------------------------------------ baseline and model

type State = BTreeMap<String, Vec<u8>>;

struct Base {
    /// Every batch handed to `submit`, in order.
    batches: Vec<Vec<(String, Vec<u8>)>>,
    /// Hits of each named point in the uninterrupted run.
    points: BTreeMap<String, u64>,
    /// `seq` after the open and after each step of the member under test.
    open_seq: u64,
    step_seq: Vec<u64>,
    final_state: State,
}

struct Answer {
    idx: usize,
    code: u16,
    seq: u64,
    body: String,
    op: String,
    matched: bool,
}

fn read_answers(dir: &Path) -> (Option<u64>, Vec<Answer>) {
    let text = std::fs::read_to_string(dir.join("answers.jsonl")).unwrap_or_default();
    let mut open = None;
    let mut out = vec![];
    for line in text.lines() {
        let v = parse(line.as_bytes()).unwrap();
        if let Some(o) = v.get("open").and_then(Json::as_int) {
            open = Some(o as u64);
            continue;
        }
        out.push(Answer {
            idx: v.get("idx").and_then(Json::as_int).unwrap() as usize,
            code: v.get("code").and_then(Json::as_int).unwrap() as u16,
            seq: v.get("seq").and_then(Json::as_int).unwrap() as u64,
            body: s(&v, "body").to_string(),
            op: s(&v, "op").to_string(),
            matched: v.get("match") == Some(&Json::Bool(true)),
        });
    }
    (open, out)
}

fn baseline(script: &str, wut: &str, model: &str) -> Base {
    let o = run_child(&Run {
        script: script.into(),
        wut: wut.into(),
        model: model.into(),
        trace: true,
        batches: true,
        ..Default::default()
    });
    assert_eq!(
        o.code,
        Some(0),
        "baseline run of {script}/{wut} ({model}) failed"
    );
    let (open, answers) = read_answers(&o.dir);
    assert!(
        open.is_some(),
        "baseline {script}/{wut}: the child never opened"
    );
    for a in &answers {
        assert!(a.matched, "baseline {script}/{wut}: step {} ({}) over HTTP did not give the reference's answer: {}", a.idx, a.op, a.body);
    }
    let mut batches = vec![];
    for line in std::fs::read_to_string(o.dir.join("batches.jsonl"))
        .unwrap_or_default()
        .lines()
    {
        let v = parse(line.as_bytes()).unwrap();
        assert_eq!(
            v.get("seq").and_then(Json::as_int),
            Some(batches.len() as i128 + 1),
            "batches are logged in order"
        );
        let rows = v.get("entries").and_then(Json::as_arr).unwrap();
        batches.push(
            rows.iter()
                .map(|r| {
                    let r = r.as_arr().unwrap();
                    (
                        format!("{}\0{}", r[0].as_str().unwrap(), r[1].as_str().unwrap()),
                        r[2].as_str().unwrap().as_bytes().to_vec(),
                    )
                })
                .collect(),
        );
    }
    let mut points: BTreeMap<String, u64> = BTreeMap::new();
    for line in std::fs::read_to_string(o.dir.join("trace.txt"))
        .unwrap_or_default()
        .lines()
    {
        *points.entry(line.to_string()).or_default() += 1;
    }
    let final_state = dump_state(o.dir.join("w.redb")).expect("baseline store opens");
    assert_eq!(
        fold(&batches, batches.len()),
        final_state,
        "{script}/{wut}: the batch log does not explain the store ({model})"
    );
    let step_seq = answers.iter().map(|a| a.seq).collect();
    Base {
        batches,
        points,
        open_seq: open.unwrap(),
        step_seq,
        final_state,
    }
}

fn fold(batches: &[Vec<(String, Vec<u8>)>], k: usize) -> State {
    let mut st = State::new();
    for b in &batches[..k] {
        for (key, v) in b {
            st.insert(key.clone(), v.clone());
        }
    }
    st
}

// ------------------------------------------------------------------------------ verification

/// Everything wrong with the store `dir` that a run crashed (or finished) at `run` left.
fn verify(base: &Base, run: &Run, o: &Outcome) -> Vec<String> {
    let mut bad = vec![];
    let (script, stamp_key) = script_of(&run.script);
    let steps = steps_of(&script, &run.wut);
    let (_open, answers) = read_answers(&o.dir);
    let path = o.dir.join("w.redb");
    if !o.crashed && o.code != Some(0) {
        return vec![format!(
            "child neither crashed at the point nor finished (exit {:?})",
            o.code
        )];
    }
    // The store, as a restarted process finds it.
    let dump = match dump_state(&path) {
        Ok(d) => d,
        Err(e) => return vec![format!("the store cannot be reopened after the crash: {e}")],
    };
    let legal: Vec<usize> = (0..=base.batches.len())
        .filter(|k| fold(&base.batches, *k) == dump)
        .collect();
    let Some(&kmax) = legal.last() else {
        return vec!["the store is not the state after any whole number of batches: a partial update is visible".into()];
    };
    // 2. nothing a client was told is missing.
    let need = answers
        .iter()
        .filter(|a| a.code != 0)
        .map(|a| a.seq)
        .max()
        .unwrap_or(0);
    if (kmax as u64) < need {
        bad.push(format!("a reply was sent whose commit is not durable: the store holds {kmax} batches, the last reply needs {need}"));
    }
    for a in answers.iter().filter(|a| a.op == "spend" && a.code == 200) {
        let ok = decode(&a.body).unwrap_or(Json::Null);
        let vote = ok.canonical_string();
        let sigil = ok
            .get("sigil")
            .and_then(Json::as_str)
            .unwrap_or_default()
            .to_string();
        let rec = dump
            .get(&format!("record\0{sigil}"))
            .map(|b| String::from_utf8_lossy(b).to_string())
            .unwrap_or_default();
        if !rec.contains(&vote) {
            bad.push(format!(
                "an answered vote for {} is not in the reopened store",
                &sigil[..8.min(sigil.len())]
            ));
        }
    }
    // 3. retry on the reopened store.
    let j = answers.len();
    let Some(spec) = script
        .get("witnesses")
        .and_then(|w| w.get(run.wut.as_str()))
    else {
        return bad;
    };
    let _ = spec;
    let who = match open_who(&script, &run.wut, stamp_key.as_ref(), &path) {
        Ok(w) => w,
        Err(e) => {
            bad.push(format!("the reopened store is refused: {e}"));
            return bad;
        }
    };
    for (idx, step) in steps.iter().enumerate() {
        who.now.store(
            step.get("now").and_then(Json::as_int).unwrap() as i64,
            Ordering::SeqCst,
        );
        let (op, a) = (
            s(step, "op"),
            step.get("args").and_then(Json::as_arr).unwrap(),
        );
        if idx < j {
            // A paged FREEZE or SUCCEED is repeated too: the pages it cut are only in memory.
            if is_pure(op) || matches!(op, "freeze_paged" | "succeed_paged") {
                let _ = who.call(op, a); // rebuild what a member keeps in memory
            }
            continue;
        }
        let got = who.call(op, a);
        let ok = matches_expect(&got, step);
        if idx == j {
            let before = if idx == 0 {
                base.open_seq
            } else {
                base.step_seq[idx - 1]
            };
            let after = base.step_seq[idx];
            let durable = kmax as u64 >= after;
            // Whole step durable: a retry is a repeat and may answer so; else it must give the
            // reference's answer (also when only part of a multi-batch step is durable).
            if !ok && !(durable && after > before) && !(is_pure(op)) {
                bad.push(format!(
                    "step {idx} ({op}) cannot be retried to the same result: store holds {kmax} batches (step spans {before}..{after}), got {got:?}"
                ));
            }
        } else if !ok && !is_pure(op) {
            bad.push(format!(
                "step {idx} ({op}) after the crash gave {got:?}, not the reference's answer"
            ));
        }
    }
    let final_state = {
        who.store.close();
        drop(who);
        dump_state(&path)
    };
    match final_state {
        Ok(f) if f == base.final_state => {}
        Ok(_) => bad.push("after the retry the store differs from an uninterrupted run's".into()),
        Err(e) => bad.push(format!("the store cannot be read after the retry: {e}")),
    }
    // 4. stamps: nothing the script redeemed can be redeemed again.
    if run.script == "stamps" {
        bad.extend(stamp_probe(&script, stamp_key.as_ref(), &run.wut, &path));
    }
    bad
}

/// After the whole script: every stamp it presented is spent (or never valid), so a fresh, valid
/// SPEND carrying it is refused.
fn stamp_probe(script: &Json, stamp_key: Option<&Json>, wut: &str, path: &Path) -> Vec<String> {
    let who = open_who(script, wut, stamp_key, path).expect("reopen for the stamp probe");
    let Member::W(w) = &who.m else { return vec![] };
    let owner = KeyPair::from_py_seed(b"crash-sweep-probe-owner");
    let mut bad = vec![];
    let mut n = 0;
    for step in steps_of(script, wut) {
        if s(step, "op") != "spend" {
            continue;
        }
        let Some(stamp) = step
            .get("args")
            .and_then(Json::as_arr)
            .and_then(|a| a[0].get("stamp"))
            .cloned()
        else {
            continue;
        };
        n += 1;
        who.now.store(
            step.get("now").and_then(Json::as_int).unwrap() as i64,
            Ordering::SeqCst,
        );
        let (mut req, _, _) =
            spend_request(&owner, &who.cid, &format!("{n:04x}"), 0, 1 << 40, "probe");
        if let Json::Obj(m) = &mut req {
            m.insert("stamp".into(), stamp.clone());
        }
        let (r, seq) = w.spend(&req);
        who.store.wait(seq);
        if r != Err(Error::Rejected("missing or spent stamp".into())) {
            bad.push(format!(
                "stamp {} can be redeemed again after the crash: {r:?}",
                stamp
                    .get("serial")
                    .map(Json::canonical_string)
                    .unwrap_or_default()
            ));
        }
    }
    who.store.close();
    bad
}

// ------------------------------------------------------------------------------ sweeps

/// Every `(point, ordinal)` of the baseline, restricted by `keep`.
fn points_of(base: &Base, keep: impl Fn(&str) -> bool) -> Vec<(String, u64)> {
    base.points
        .iter()
        .filter(|(n, _)| keep(n))
        .flat_map(|(n, c)| (1..=*c).map(move |k| (n.clone(), k)))
        .collect()
}

/// Run `jobs` in parallel; returns `(run, violations)` for each.
fn sweep(base: &Base, template: &Run, points: Vec<(String, u64)>) -> Vec<(Run, Vec<String>)> {
    let queue = Mutex::new(points);
    let out = Mutex::new(vec![]);
    std::thread::scope(|sc| {
        for _ in 0..jobs() {
            sc.spawn(|| loop {
                let Some((name, k)) = queue.lock().unwrap().pop() else {
                    break;
                };
                let run = Run {
                    at: Some((name, k)),
                    ..template.clone()
                };
                let o = run_child(&run);
                let bad = verify(base, &run, &o);
                let _ = std::fs::remove_dir_all(&o.dir);
                out.lock().unwrap().push((run, bad));
            });
        }
    });
    out.into_inner().unwrap()
}

fn report(what: &str, results: &[(Run, Vec<String>)]) -> usize {
    let mut n = 0;
    for (run, bad) in results {
        if !bad.is_empty() {
            n += 1;
            if n <= 8 {
                eprintln!(
                    "VIOLATION {what} at {:?} ({}): {}",
                    run.at,
                    run.model,
                    bad.join(" | ")
                );
            }
        }
    }
    n
}

fn assert_clean(what: &str, results: Vec<(Run, Vec<String>)>) {
    let n = report(what, &results);
    assert_eq!(
        n,
        0,
        "{what}: {n} of {} crash points violate durability",
        results.len()
    );
}

fn sweep_target(script: &str, wut: &str, model: &str, seeds: &[u64]) -> usize {
    let base = baseline(script, wut, model);
    let pts = if model == "kill" {
        points_of(&base, |_| true)
    } else {
        // The power-loss models differ from a kill only where redb holds unsynced writes.
        points_of(&base, |n| {
            n.starts_with("commit:") || n.starts_with("backend:") || n == "submit:after_enqueue"
        })
    };
    let mut total = 0;
    for &seed in seeds {
        let template = Run {
            script: script.into(),
            wut: wut.into(),
            model: model.into(),
            seed,
            ..Default::default()
        };
        let results = sweep(&base, &template, pts.clone());
        total += results.len();
        assert_clean(&format!("{script}/{wut}"), results);
    }
    eprintln!(
        "crash sweep {script}/{wut} [{model}]: {total} crash points, {} batches, all legal",
        base.batches.len()
    );
    total
}

#[test]
fn kill_at_every_point_of_every_target() {
    let mut total = 0;
    for (script, wut) in TARGETS {
        total += sweep_target(script, wut, "kill", &[0]);
    }
    eprintln!("kill model: {total} crash points in all");
    assert!(
        total > 400,
        "the sweep is meant to cover hundreds of points, ran {total}"
    );
}

#[test]
fn power_loss_drops_unsynced_writes_at_every_commit_point() {
    let mut total = 0;
    for (script, wut) in TARGETS {
        if full() || POWER_TARGETS.contains(&(script, wut)) {
            total += sweep_target(script, wut, "lose", &[0]);
        }
    }
    assert!(total > 100, "ran {total}");
}

#[test]
fn power_loss_keeps_a_random_torn_subset_of_unsynced_writes() {
    let mut total = 0;
    for (script, wut) in TARGETS {
        if full() || POWER_TARGETS.contains(&(script, wut)) {
            total += sweep_target(script, wut, "random", &[1, 2]);
        }
    }
    assert!(total > 200, "ran {total}");
}

#[test]
fn every_mutant_is_caught() {
    for (name, script, wut, model, what) in MUTANTS {
        let base = baseline(script, wut, model);
        let delay = if name == "reply_before_commit" {
            150
        } else {
            0
        };
        let pts = points_of(&base, |n| {
            n.starts_with("commit:")
                || n.starts_with("backend:")
                || n.starts_with("submit:")
                || n.starts_with("witness:")
        });
        let mut caught = 0;
        for seed in [1, 2] {
            let template = Run {
                script: script.into(),
                wut: wut.into(),
                model: model.into(),
                seed,
                delay_ms: delay,
                mutant: Some(name.into()),
                ..Default::default()
            };
            let results = sweep(&base, &template, pts.clone());
            caught += report(&format!("MUTANT {name}"), &results);
            if caught > 0 {
                break;
            }
        }
        // A mutant that finishes uncrashed is judged too: run it to the end once.
        if caught == 0 {
            let o = run_child(&Run {
                script: script.into(),
                wut: wut.into(),
                model: model.into(),
                mutant: Some(name.into()),
                ..Default::default()
            });
            let end = Run {
                script: script.into(),
                wut: wut.into(),
                model: model.into(),
                mutant: Some(name.into()),
                ..Default::default()
            };
            caught += verify(&base, &end, &o).len().min(1);
        }
        assert!(
            caught > 0,
            "mutant {name} ({what}) was not caught by the sweep"
        );
        eprintln!("mutant {name} ({what}): caught");
    }
}

#[test]
fn the_honest_build_passes_the_same_probe_the_mutants_fail() {
    // A control: the stamp probe and the retry check are clean without a mutant, uninterrupted.
    let base = baseline("stamps", "s0", "kill");
    let o = run_child(&Run {
        script: "stamps".into(),
        wut: "s0".into(),
        model: "kill".into(),
        ..Default::default()
    });
    let run = Run {
        script: "stamps".into(),
        wut: "s0".into(),
        model: "kill".into(),
        ..Default::default()
    };
    assert_eq!(verify(&base, &run, &o), Vec::<String>::new());
}

/// Not a test: the child of the two below (`SIGIL_CRASH_PROBE` says which), aborting at the point
/// `test:probe`, hit by a second thread while this one is in the middle of something.
#[test]
fn probe_entry() {
    let Ok(what) = std::env::var("SIGIL_CRASH_PROBE") else {
        return;
    };
    let path = PathBuf::from(env("SIGIL_CRASH_DIR")).join("probe");
    #[cfg(feature = "failpoints")]
    {
        use redb::StorageBackend;
        use std::io::Write;
        let die = || std::thread::spawn(|| sigil_witness::failpoint::hit("test:probe"));
        let settle = || std::thread::sleep(Duration::from_millis(200));
        if what == "append" {
            let mut f = std::fs::File::create(&path).unwrap();
            let whole = sigil_witness::failpoint::hold_abort();
            f.write_all(b"first half, ").unwrap();
            die();
            settle();
            f.write_all(b"second half\n").unwrap();
            drop(whole);
        } else {
            let disk = sigil_witness::failpoint::Lossy::open(&path).unwrap();
            disk.write(0, b"unsynced").unwrap();
            die();
            settle(); // the power is off; the process is still dying
            disk.write(0, b"too late").unwrap();
            let _ = disk.sync_data(false);
        }
        std::thread::sleep(Duration::from_secs(5)); // the abort comes meanwhile
    }
    let _ = (what, path);
    std::process::exit(3); // the abort never came
}

/// Run `probe_entry` for `what`; the file it left.
fn probe(what: &str, envs: &[(&str, &str)]) -> Vec<u8> {
    use std::os::unix::process::ExitStatusExt;
    let dir = scratch(&format!("probe-{what}"));
    let status = Command::new(std::env::current_exe().unwrap())
        .args(["--exact", "probe_entry", "--test-threads=1"])
        .env("SIGIL_CRASH_PROBE", what)
        .env("SIGIL_CRASH_DIR", &dir)
        .env("SIGIL_FP_AT", "test:probe:1")
        .envs(envs.iter().copied())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .unwrap();
    assert_eq!(status.signal(), Some(6), "the probe {what} did not abort");
    let left = std::fs::read(dir.join("probe")).unwrap_or_default();
    let _ = std::fs::remove_dir_all(&dir);
    left
}

#[test]
fn an_abort_waits_for_the_answer_being_logged() {
    assert_eq!(probe("append", &[]), b"first half, second half\n");
}

#[test]
fn nothing_reaches_the_disk_after_the_power_is_cut() {
    let left = probe(
        "power",
        &[("SIGIL_FP_POWERLOSS", "lose"), ("SIGIL_FP_DELAY_MS", "800")],
    );
    assert_eq!(left, b"");
}

#[test]
fn release_build_has_no_failpoints() {
    // `cargo test` builds the library with the feature `failpoints` (the self dev-dependency); a
    // `cargo build --release` does not. The real guarantee is checked on the shipped binary: it
    // contains no failpoint name and no `SIGIL_FP_` variable (docs/VERIFICATION.md §4d).
    // Not `target/release/sigil-witness`: `cargo test --release` rebuilds that one with the feature.
    let target = std::env::var_os("CARGO_TARGET_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|| Path::new(env!("CARGO_MANIFEST_DIR")).join("../target"));
    let target = target.join("no-failpoints");
    let st = Command::new(env!("CARGO"))
        .args([
            "build",
            "--release",
            "--locked",
            "-p",
            "sigil-witness",
            "--bin",
            "sigil-witness",
        ])
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .env("CARGO_TARGET_DIR", &target)
        .status()
        .unwrap();
    assert!(st.success());
    let bin = target.join("release/sigil-witness");
    let data = std::fs::read(&bin).unwrap_or_default();
    for marker in [
        "SIGIL_FP_",
        "commit:before_commit",
        "submit:after_enqueue",
        "server:after_wait",
        "witness:stamp_redeemed",
    ] {
        let hit = data.windows(marker.len()).any(|w| w == marker.as_bytes());
        assert!(!hit, "the release binary contains {marker:?}");
    }
}
