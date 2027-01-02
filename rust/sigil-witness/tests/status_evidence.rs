//! STATUS evidence (SPEC §5.3, §4 rule 3b): a STATUS for a generation returns the owner
//! authorisation behind each binding or vote, from the stored `bind` entry; one without a
//! generation is the plain reply; a record with no stored authorisation reports none.

use sigil_witness::charter::Registry;
use sigil_witness::crypto::KeyPair;
use sigil_witness::json::{obj, Json};
use sigil_witness::model::transition_id;
use sigil_witness::store::Store;
use sigil_witness::testkit::{genesis, spend_request};
use sigil_witness::witness::{
    status_auths, system_clock, Error, Record, Witness, FEATURES, MAX_AUTH_BYTES, MAX_STATUS_AUTHS,
    MAX_STATUS_SCAN,
};

struct TempDir(std::path::PathBuf);

impl TempDir {
    fn new(tag: &str) -> TempDir {
        let p = std::env::temp_dir().join(format!(
            "sigil-status-{tag}-{}-{}",
            std::process::id(),
            rand::random::<u64>()
        ));
        std::fs::create_dir_all(&p).unwrap();
        TempDir(p)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn open(path: &std::path::Path, reg: &Registry, cid: &str) -> Witness {
    let (store, loaded) = Store::open(path).unwrap();
    Witness::open(
        KeyPair::from_py_seed(b"w0"),
        reg.clone(),
        cid,
        store,
        loaded,
        system_clock(),
    )
    .unwrap()
}

fn setup() -> (TempDir, Registry, String) {
    let dir = TempDir::new("ev");
    let keys: Vec<KeyPair> = (0..4)
        .map(|i| KeyPair::from_py_seed(format!("w{i}").as_bytes()))
        .collect();
    let (cid, regj) = genesis("orion", &keys.iter().collect::<Vec<_>>());
    (dir, Registry::from_json(&regj).unwrap(), cid)
}

fn auth_of(req: &Json) -> Json {
    let mut m = req.as_obj().unwrap().clone();
    m.remove("sigil");
    Json::Obj(m)
}

#[test]
fn a_status_for_a_generation_carries_the_stored_authorisation() {
    let (dir, reg, cid) = setup();
    let owner = KeyPair::from_py_seed(b"owner");
    let (r1, sigil, tid) = spend_request(&owner, &cid, "aa", 0, 1i128 << 40, "one");
    let path = dir.0.join("w0.redb");
    let w = open(&path, &reg, &cid);
    let (v, seq) = w.spend(&r1);
    w.store.wait(seq);
    v.unwrap();
    let s = Json::str(&sigil);

    let plain = w.status(&s).0.unwrap();
    assert!(plain.get("auths").is_none(), "no gen: the plain reply");
    assert_eq!(
        w.status_at(&s, Some(&Json::Null)).0.unwrap(),
        plain,
        "a null gen counts as none"
    );

    let st = w.status_at(&s, Some(&Json::Int(0))).0.unwrap();
    let auths = st.get("auths").and_then(Json::as_arr).unwrap();
    assert_eq!(auths.len(), 1);
    assert_eq!(auths[0].get("gen"), Some(&Json::Int(0)));
    assert_eq!(auths[0].get("tid"), Some(&Json::str(&tid)));
    assert_eq!(auths[0].get("auth"), Some(&auth_of(&r1)));
    for k in ["gen", "tid", "votes"] {
        assert_eq!(st.get(k), plain.get(k), "{k}");
    }
    let other = w.status_at(&s, Some(&Json::Int(1))).0.unwrap();
    assert_eq!(
        other.get("auths"),
        Some(&Json::Arr(vec![])),
        "nothing at gen 1"
    );
    let unknown = w
        .status_at(&Json::str("nope"), Some(&Json::Int(0)))
        .0
        .unwrap();
    assert_eq!(unknown.get("auths"), Some(&Json::Arr(vec![])));

    // The evidence is the log, so it survives a restart.
    w.store.close();
    drop(w);
    let w = open(&path, &reg, &cid);
    assert_eq!(w.status_at(&s, Some(&Json::Int(0))).0.unwrap(), st);
    w.store.close();
}

#[test]
fn a_bad_gen_is_a_bad_request() {
    let (dir, reg, cid) = setup();
    let w = open(&dir.0.join("w0.redb"), &reg, &cid);
    let s = Json::str("x");
    for bad in [
        Json::Int(-1),
        Json::Int(1i128 << 62),
        Json::str("0"),
        Json::Bool(true),
        Json::Arr(vec![]),
        obj([]),
    ] {
        assert!(
            matches!(w.status_at(&s, Some(&bad)).0, Err(Error::BadRequest(_))),
            "{bad:?}"
        );
    }
    w.store.close();
}

#[test]
fn a_record_without_a_stored_authorisation_reports_none() {
    // A record as a store from before bind entries were logged would hold it: bound, voted, no log.
    let (dir, reg, cid) = setup();
    let owner = KeyPair::from_py_seed(b"owner");
    let (r1, sigil, tid) = spend_request(&owner, &cid, "bb", 0, 1i128 << 40, "legacy");
    let fresh = dir.0.join("fresh.redb");
    let w = open(&fresh, &reg, &cid);
    let (v, seq) = w.spend(&r1);
    w.store.wait(seq);
    let vote = v.unwrap();
    w.store.close();
    drop(w);
    let (_s, loaded) = Store::open(&fresh).unwrap();
    let mut rec = loaded.records.get(&sigil).unwrap().clone();
    drop(_s);
    let Json::Obj(m) = &mut rec else { panic!() };
    m.insert("log".into(), Json::Arr(vec![]));
    let legacy = dir.0.join("legacy.redb");
    // Write the entries as the store lays them out (see legacy_store.rs).
    {
        use redb::{Database, TableDefinition};
        const STATE: TableDefinition<&str, &[u8]> = TableDefinition::new("state");
        let db = Database::create(&legacy).unwrap();
        let txn = db.begin_write().unwrap();
        {
            let mut t = txn.open_table(STATE).unwrap();
            let pk = KeyPair::from_py_seed(b"w0").pk;
            let member = Json::Arr(vec![Json::str(&cid), Json::Int(0)]);
            for (k, v) in [
                ("pk\0".to_string(), Json::str(&pk).canonical()),
                ("member\0".to_string(), member.canonical()),
                (format!("record\0{sigil}"), rec.canonical()),
            ] {
                t.insert(k.as_str(), v.as_slice()).unwrap();
            }
        }
        txn.commit().unwrap();
    }
    let w = open(&legacy, &reg, &cid);
    let st = w
        .status_at(&Json::str(&sigil), Some(&Json::Int(0)))
        .0
        .unwrap();
    assert_eq!(
        st.get("tid"),
        Some(&Json::str(&tid)),
        "still reports the binding"
    );
    assert_eq!(st.get("votes"), Some(&Json::Arr(vec![vote])));
    assert_eq!(
        st.get("auths"),
        Some(&Json::Arr(vec![])),
        "evidence unavailable, never invented"
    );
    w.store.close();
}

#[test]
fn a_reply_carries_at_most_the_cap_and_reads_a_bounded_log() {
    // A record with many bindings and votes at one generation (what ADOPT evidence from a
    // Byzantine predecessor can build): the reply holds MAX_STATUS_AUTHS entries, in report order,
    // found among the first MAX_STATUS_SCAN bind entries.
    let sigil = "ab".repeat(32);
    let mk = |k: usize| {
        obj([
            (
                "inputs",
                Json::Arr(vec![Json::Arr(vec![Json::str(&sigil), Json::Int(0)])]),
            ),
            ("body", Json::str(format!("{k:064x}"))),
        ])
    };
    let n = MAX_STATUS_SCAN + 10;
    let mut rec = Record::default();
    for k in 0..n {
        let h = mk(k);
        rec.log.push(obj([
            ("kind", "bind".into()),
            ("gen", Json::Int(7)), // the key is a hint ADOPT keeps as received: never trusted
            ("auth", obj([("header", h.clone())])),
        ]));
        rec.votes.push(obj([
            ("gen", Json::Int(0)),
            ("tid", Json::str(transition_id(&h))),
        ]));
    }
    let out = status_auths(&sigil, &rec, 0);
    assert_eq!(out.len(), MAX_STATUS_AUTHS);
    for (k, a) in out.iter().enumerate() {
        assert_eq!(a.get("tid"), Some(&Json::str(transition_id(&mk(k)))));
    }
    // A vote whose authorisation is beyond the scanned prefix has no entry: "unavailable".
    let late = Record {
        log: rec.log.clone(),
        votes: vec![obj([
            ("gen", Json::Int(0)),
            ("tid", Json::str(transition_id(&mk(n - 1)))),
        ])],
        ..Record::default()
    };
    assert!(status_auths(&sigil, &late, 0).is_empty());
}

fn header_at(sigil: &str, gen: i128, k: usize) -> Json {
    obj([
        (
            "inputs",
            Json::Arr(vec![Json::Arr(vec![Json::str(sigil), Json::Int(gen)])]),
        ),
        ("body", Json::str(format!("{k:064x}"))),
    ])
}

fn bind_of(header: &Json, pad: usize) -> Json {
    obj([
        ("kind", "bind".into()),
        ("auth", obj([("header", header.clone())])),
        ("pad", Json::Int(pad as i128)),
    ])
}

fn vote_for(gen: i128, header: &Json) -> Json {
    obj([
        ("gen", Json::Int(gen)),
        ("tid", Json::str(transition_id(header))),
    ])
}

fn tids_of(auths: &[Json]) -> Vec<String> {
    auths
        .iter()
        .map(|a| {
            a.get("tid")
                .and_then(Json::as_str)
                .expect("tid")
                .to_string()
        })
        .collect()
}

/// A handover log can repeat one old authorisation any number of times (ADOPT keeps every verified
/// `bind` entry): neither the copies nor history at other generations cost a place in the scan.
#[test]
fn a_padded_log_does_not_hide_the_evidence_of_a_binding() {
    let sigil = "ab".repeat(32);
    let (old, live) = (header_at(&sigil, 0, 1), header_at(&sigil, 1, 2));
    let mut rec = Record {
        gen: 1,
        tid: Some(transition_id(&live)),
        ..Record::default()
    };
    rec.log
        .extend((0..MAX_STATUS_SCAN + 1).map(|i| bind_of(&old, i)));
    rec.log
        .extend((0..MAX_STATUS_SCAN + 1).map(|k| bind_of(&header_at(&sigil, 0, 10 + k), 0)));
    rec.log.push(bind_of(&live, 0));
    assert_eq!(
        tids_of(&status_auths(&sigil, &rec, 1)),
        vec![transition_id(&live)]
    );
}

/// A contested record with more candidates than a reply carries: what the member voted for at the
/// asked generation is not the part left out.
#[test]
fn the_voted_transition_is_not_crowded_out_by_candidates() {
    let sigil = "ab".repeat(32);
    let candidates: Vec<Json> = (0..MAX_STATUS_AUTHS + 2)
        .map(|k| header_at(&sigil, 1, k))
        .collect();
    let voted = header_at(&sigil, 0, 99);
    let mut rec = Record {
        gen: 1,
        tid: Some(sigil_witness::witness::CONTESTED.to_string()),
        candidates: candidates
            .iter()
            .map(|h| (1, transition_id(h), h.clone()))
            .collect(),
        votes: vec![vote_for(0, &voted)],
        ..Record::default()
    };
    rec.log = candidates
        .iter()
        .chain([&voted])
        .map(|h| bind_of(h, 0))
        .collect();
    // Still the report order, with the last candidate that fitted making room.
    let want: Vec<String> = candidates[..MAX_STATUS_AUTHS - 1]
        .iter()
        .chain([&voted])
        .map(transition_id)
        .collect();
    assert_eq!(tids_of(&status_auths(&sigil, &rec, 0)), want);
}

/// SPEC §5.3 "Reply size": an authorisation whose signed parts are over the limit (a store an
/// earlier build wrote, or a handover) is left out of STATUS; `/v0/info` announces the feature list.
#[test]
fn an_authorisation_over_the_limit_is_not_sent_as_evidence() {
    let (dir, reg, cid) = setup();
    let owner = KeyPair::from_py_seed(b"owner");
    let (fits, sigil, tid) = spend_request(&owner, &cid, "aa", 0, 1i128 << 40, "one");
    let mut rec = Record {
        tid: Some(tid.clone()),
        ..Record::default()
    };
    rec.log.push(obj([
        ("kind", "bind".into()),
        ("gen", Json::Int(0)),
        ("auth", auth_of(&fits)),
    ]));
    assert_eq!(status_auths(&sigil, &rec, 0).len(), 1);

    let mut auth = auth_of(&fits);
    let note = Json::str("n".repeat(MAX_AUTH_BYTES));
    let Json::Obj(m) = &mut auth else { panic!() };
    let Some(Json::Obj(header)) = m.get_mut("header") else {
        panic!()
    };
    header.insert("note".into(), note);
    let big = transition_id(&m["header"]);
    rec.tid = Some(big);
    rec.log[0] = obj([
        ("kind", "bind".into()),
        ("gen", Json::Int(0)),
        ("auth", auth),
    ]);
    assert!(status_auths(&sigil, &rec, 0).is_empty());

    let w = open(&dir.0.join("w0.redb"), &reg, &cid);
    let info = w.info();
    let features: Vec<_> = info
        .get("features")
        .and_then(Json::as_arr)
        .unwrap()
        .iter()
        .filter_map(Json::as_str)
        .collect();
    assert_eq!(features, FEATURES);
}
