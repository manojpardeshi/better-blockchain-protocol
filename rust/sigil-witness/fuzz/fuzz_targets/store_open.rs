//! The store-open path on a store whose rows are arbitrary: `Store::open` (redb, `load`) and
//! `Witness::open` (record restore, registry merge of stored charter chains), then the read-only
//! calls over what was restored. The store file is the operator's own, but a damaged, rolled-back
//! or hand-edited one must make startup refuse with an error (fail closed), never panic or
//! come up with a half-read state. Rows are written with redb directly, with arbitrary bytes.
//!
//! Input: rows separated by 0x01; a row is a kind selector byte, key bytes up to a 0x02, then the
//! value bytes. The kind selector picks one of the kinds `store.rs` reads (or a raw row whose key
//! has no 0x00 separator, to reach "corrupt store key").
#![no_main]
use std::sync::OnceLock;

use libfuzzer_sys::fuzz_target;
use redb::{Database, TableDefinition};
use sigil_witness::charter::Registry;
use sigil_witness::crypto::KeyPair;
use sigil_witness::json::Json;
use sigil_witness::store::Store;
use sigil_witness::testkit::genesis;
use sigil_witness::witness::{system_clock, Witness};

const STATE: TableDefinition<&str, &[u8]> = TableDefinition::new("state");
const KINDS: [&str; 15] = [
    "pk",
    "member",
    "frozen",
    "record",
    "stamp",
    "stamp_key",
    "standby",
    "fenced",
    "mirror",
    "checkpoint",
    "format",
    "charter",
    "init",
    "future",
    "pk",
];

struct Fx {
    reg: Json,
    cid: String,
    dir: std::path::PathBuf,
}

static FX: OnceLock<Fx> = OnceLock::new();

fn fx() -> &'static Fx {
    FX.get_or_init(|| {
        let k = KeyPair::from_py_seed(b"so0");
        let (cid, reg) = genesis("so", &[&k]);
        let base = if std::path::Path::new("/dev/shm").is_dir() {
            "/dev/shm".into()
        } else {
            std::env::temp_dir()
        };
        let dir = base.join(format!("sigil-fuzz-store-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        Fx { reg, cid, dir }
    })
}

fuzz_target!(|data: &[u8]| {
    let fx = fx();
    let path = fx.dir.join("w.redb");
    let _ = std::fs::remove_file(&path);
    {
        let db = Database::create(&path).unwrap();
        let txn = db.begin_write().unwrap();
        {
            let mut t = txn.open_table(STATE).unwrap();
            for row in data.split(|b| *b == 1).take(24) {
                let Some((&sel, rest)) = row.split_first() else {
                    continue;
                };
                let (key, value) = match rest.iter().position(|b| *b == 2) {
                    Some(i) => (&rest[..i], &rest[i + 1..]),
                    None => (rest, &rest[rest.len()..]),
                };
                let Ok(key) = std::str::from_utf8(key) else {
                    continue;
                };
                let k = if sel as usize >= KINDS.len() * 2 {
                    key.to_string() // no kind separator at all
                } else {
                    format!("{}\0{key}", KINDS[sel as usize % KINDS.len()])
                };
                t.insert(k.as_str(), value).unwrap();
            }
        }
        txn.commit().unwrap();
    }
    let Ok((store, loaded)) = Store::open(&path) else {
        return;
    };
    let kp = KeyPair::from_py_seed(b"so0");
    let sigils: Vec<String> = loaded.records.keys().cloned().collect();
    let reg = Registry::from_json(&fx.reg).unwrap();
    if let Ok(w) = Witness::open(kp, reg, &fx.cid, store.clone(), loaded, system_clock()) {
        let _ = w.frozen();
        let _ = w.cid();
        let _ = w.version();
        let _ = w.settled_records();
        let _ = w.registry();
        for s in sigils {
            let _ = w.status(&Json::str(s));
        }
    }
    store.close();
});
