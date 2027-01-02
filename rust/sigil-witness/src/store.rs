//! Durable witness state with group commit.
//!
//! A witness that forgets a vote after a crash could vote again for another transition at the
//! same `(sigil, gen)`: equivocation. So every state change is made durable *before* any reply
//! that depends on it leaves the process (SPEC §5).
//!
//! State is a key/value table in [redb](https://docs.rs/redb): key `"<kind>\0<key>"`, value
//! the canonical JSON of the current value. Kinds are those of `sigil/store.py`: `pk`,
//! `member` (`[cid, version]`), `frozen` (the hash of the one successor charter the witness
//! froze for), `record` (key = sigil, value = the record as the reference's `asdict(Record)`),
//! `stamp` (key = a redeemed stamp serial), `stamp_key` (the public key that keeps sold
//! stamps valid across restarts) and `init` (the marker `init-store` writes last,
//! `{role, pk, constellation, join}`: a daemon starts only from a store that carries it, or
//! for stores older than the marker, a joined identity, so a lost store is refused). A standby member (`crate::succession`) uses the
//! kinds of the reference's `StandbyStore`: `pk`, `standby` (`{constellation, version, since}`),
//! `fenced` (`{constellation, version, charter}`) and `mirror` (key `"<version>|<sigil>"`, value
//! that sigil's mirror log). Both also keep `charter` (key = a constellation id, value = the
//! longest verified charter chain learned for it by gossip, ADOPT or STANDBY): a restart merges
//! these into the registry file's chains, so a member never starts with a registry older than
//! its own version (stores written before have none). Each commit uses `Durability::Immediate`, i.e. redb's
//! checksummed commit followed by one `fdatasync` (redb 2.6 uses its 1-phase commit: the previous commit
//! slot stays valid until the new one's checksum verifies), so a commit that returned survives a crash or
//! power loss and a batch lands entirely or not at all. On macOS redb calls `File::sync_data`, which std
//! implements as `fcntl(F_FULLFSYNC)`, the flush that reaches the drive; redb uses `F_BARRIERFSYNC` only
//! for `Durability::Eventual`, which this store never uses. `tests/crash_sweep.rs` crashes the process at
//! every commit point of every kind of operation (and, on a backend that loses unsynced writes, inside
//! redb's own commit) and checks all of this.
//!
//! **Group commit.** Callers `submit` a batch of entries while holding the witness state lock
//! and get a sequence number; they then release the lock and wait until the writer thread
//! reports that sequence durable. The writer drains everything queued into one transaction,
//! so N concurrent spends cost one fsync instead of N. A reply never leaves before everything
//! submitted up to the moment its state was read is durable, which is exactly "persist before
//! answering". If a commit fails the process aborts: in-memory state is then ahead of the disk,
//! and continuing could equivocate after a restart.

use std::collections::{HashMap, HashSet};
use std::path::Path;
use std::sync::mpsc;
use std::sync::{Arc, Condvar, Mutex};
use std::thread;

use redb::{Database, Durability, ReadableTable, TableDefinition};

use crate::charter::Registry;
use crate::json::{parse_with_depth, Json, MAX_DEPTH};

const STATE: TableDefinition<&str, &[u8]> = TableDefinition::new("state");

/// One durable fact: `(kind, key, value)`.
pub type Entry = (String, String, Json);

/// One submitted write: its sequence number and entries.
type Batch = (u64, Vec<Entry>);

/// What a store held at startup.
#[derive(Debug, Default)]
pub struct Loaded {
    /// Store format; 2 holds compacted records, 3 pins the stamp key.
    pub format: i128,
    pub pk: Option<String>,
    pub member: Option<(String, i128)>,
    pub frozen: bool,
    /// The successor charter hash the witness froze for (`None` if not frozen, or frozen by an
    /// older store that wrote `true`: then any further FREEZE is refused).
    pub frozen_for: Option<String>,
    pub records: HashMap<String, Json>,
    /// Redeemed stamp serials.
    pub stamps: HashSet<String>,
    /// Public stamp key pinned when stamps were first enabled.
    pub stamp_key: Option<Json>,
    /// A standby member's `{constellation, version, since}` (the latest STANDBY).
    pub standby: Option<Json>,
    /// A standby member's `{constellation, version, charter}`: the successor it signed.
    pub fenced: Option<Json>,
    /// A standby member's mirror logs, keyed `"<version>|<sigil>"`.
    pub mirror: HashMap<String, Json>,
    /// A standby member's checkpoint sets (SPEC §5.7), keyed by version.
    pub checkpoint: HashMap<String, Json>,
    /// Charter chains learned by gossip, ADOPT or STANDBY, keyed by constellation id.
    pub charters: HashMap<String, Json>,
    /// The marker `init-store` writes last: `{role, pk, constellation, join}` (see `main.rs`).
    pub init: Option<Json>,
}

/// Merge the charter chains a store kept into `registry` (`store.restore_charters`). Only chains
/// of constellations the registry file already names are restored (rows an older version wrote
/// for others are ignored, so gossip's constellation cap never becomes permanent). Each chain is
/// verified again; one that does not verify, or forks from the registry file's, is ignored: the
/// registry stays as the file has it, and a member that then lacks its own charter version
/// refuses to vote (fail closed).
pub fn restore_charters(registry: &mut Registry, charters: &HashMap<String, Json>) {
    for (cid, chain) in charters {
        if !registry.contains(cid) {
            continue;
        }
        if let Some(chain) = chain.as_arr() {
            let _ = registry.add_chain(cid, chain);
        }
    }
}

/// `charter` entries for every chain of a constellation in `keep` (those the registry file names)
/// that is longer in `new` than in `old` (what gossip learned). A chain only gossip introduced is
/// not persisted: wallets hand it over again with the evidence that needs it.
pub fn charter_entries(old: &Registry, new: &Registry, keep: &HashSet<String>) -> Vec<Entry> {
    let mut out: Vec<Entry> = new
        .ids()
        .filter(|cid| keep.contains(*cid) && new.raw_chain(cid).len() > old.raw_chain(cid).len())
        .map(|cid| charter_entry(new, cid))
        .collect();
    out.sort_by(|a, b| a.1.cmp(&b.1));
    out
}

/// The `charter` entry for `cid`'s chain in `registry`.
pub fn charter_entry(registry: &Registry, cid: &str) -> Entry {
    (
        "charter".into(),
        cid.to_string(),
        Json::Arr(registry.raw_chain(cid).to_vec()),
    )
}

struct Progress {
    durable: u64,
    closed: bool,
}

struct Shared {
    progress: Mutex<Progress>,
    cond: Condvar,
    watch: tokio::sync::watch::Sender<u64>,
}

pub struct Store {
    tx: Mutex<Option<mpsc::Sender<Batch>>>,
    submitted: Mutex<u64>,
    rev: std::sync::atomic::AtomicU64,
    shared: Arc<Shared>,
    writer: Mutex<Option<thread::JoinHandle<()>>>,
    memory: bool,
}

impl Store {
    /// Open (or create) a durable store at `path`, returning it and what it holds.
    pub fn open(path: impl AsRef<Path>) -> Result<(Arc<Store>, Loaded), String> {
        #[cfg(feature = "failpoints")]
        crate::failpoint::disarm();
        let db = open_database(path.as_ref())?;
        let loaded = load(&db)?;
        #[cfg(feature = "failpoints")]
        crate::failpoint::arm();
        let shared = Arc::new(Shared {
            progress: Mutex::new(Progress {
                durable: 0,
                closed: false,
            }),
            cond: Condvar::new(),
            watch: tokio::sync::watch::channel(0).0,
        });
        let (tx, rx) = mpsc::channel::<Batch>();
        let sh = shared.clone();
        let writer = thread::Builder::new()
            .name("sigil-store".into())
            .spawn(move || writer_loop(db, rx, sh))
            .map_err(|e| e.to_string())?;
        Ok((
            Arc::new(Store {
                tx: Mutex::new(Some(tx)),
                submitted: Mutex::new(0),
                rev: Default::default(),
                shared,
                writer: Mutex::new(Some(writer)),
                memory: false,
            }),
            loaded,
        ))
    }

    /// A store that keeps nothing (benchmarks and tests only: a restart forgets every vote).
    pub fn memory() -> Arc<Store> {
        Arc::new(Store {
            tx: Mutex::new(None),
            submitted: Mutex::new(0),
            rev: Default::default(),
            shared: Arc::new(Shared {
                progress: Mutex::new(Progress {
                    durable: 0,
                    closed: false,
                }),
                cond: Condvar::new(),
                watch: tokio::sync::watch::channel(0).0,
            }),
            writer: Mutex::new(None),
            memory: true,
        })
    }

    pub fn is_memory(&self) -> bool {
        self.memory
    }

    /// Queue `entries` as one atomic batch; returns its sequence number. Call this while
    /// holding the lock that orders the state changes, so batches are written in that order.
    pub fn submit(&self, entries: Vec<Entry>) -> u64 {
        let mut n = self.submitted.lock().expect("store lock");
        *n += 1;
        let seq = *n;
        if entries.iter().any(|(kind, _, _)| kind != "charter") {
            // What a snapshot held for paging is checked against (`crate::paging`).
            self.rev.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
        }
        if self.memory {
            self.mark_durable(seq);
            return seq;
        }
        #[cfg(feature = "failpoints")]
        crate::failpoint::log_batch(seq, &entries);
        crate::failpoint!("submit:before_enqueue");
        let tx = self.tx.lock().expect("store lock");
        match tx.as_ref() {
            Some(tx) if tx.send((seq, entries)).is_ok() => {}
            _ => {
                eprintln!("sigil-witness: store is closed; refusing to continue");
                std::process::abort();
            }
        }
        crate::failpoint!("submit:after_enqueue");
        seq
    }

    /// How many submitted batches changed more than charter chains.
    pub fn rev(&self) -> u64 {
        self.rev.load(std::sync::atomic::Ordering::SeqCst)
    }

    /// The newest sequence number handed out so far.
    pub fn last_submitted(&self) -> u64 {
        *self.submitted.lock().expect("store lock")
    }

    fn mark_durable(&self, seq: u64) {
        let mut p = self.shared.progress.lock().expect("store lock");
        if seq > p.durable {
            p.durable = seq;
        }
        drop(p);
        self.shared.watch.send_replace(seq);
        self.shared.cond.notify_all();
    }

    /// Block until batch `seq` (and every earlier one) is durable.
    pub fn wait(&self, seq: u64) {
        let mut p = self.shared.progress.lock().expect("store lock");
        while p.durable < seq {
            if p.closed {
                eprintln!("sigil-witness: store closed before a write became durable");
                std::process::abort();
            }
            p = self.shared.cond.wait(p).expect("store lock");
        }
    }

    /// Wait asynchronously until batch `seq` is durable.
    pub async fn wait_async(&self, seq: u64) {
        let mut rx = self.shared.watch.subscribe();
        if *rx.borrow() >= seq {
            return;
        }
        if rx.wait_for(|d| *d >= seq).await.is_err() {
            eprintln!("sigil-witness: store writer stopped");
            std::process::abort();
        }
    }

    /// Flush everything queued and stop the writer.
    pub fn close(&self) {
        self.tx.lock().expect("store lock").take();
        if let Some(w) = self.writer.lock().expect("store lock").take() {
            let _ = w.join();
        }
    }
}

impl Drop for Store {
    fn drop(&mut self) {
        self.close();
    }
}

fn writer_loop(db: Database, rx: mpsc::Receiver<Batch>, shared: Arc<Shared>) {
    while let Ok(first) = rx.recv() {
        let mut batch = vec![first];
        while let Ok(more) = rx.try_recv() {
            batch.push(more);
            if batch.len() >= 4096 {
                break;
            }
        }
        let last = batch.last().map(|(s, _)| *s).unwrap_or(0);
        if let Err(e) = commit(&db, &batch) {
            eprintln!(
                "sigil-witness: store commit failed ({e}); aborting so no vote is ever forgotten"
            );
            std::process::abort();
        }
        {
            let mut p = shared.progress.lock().expect("store lock");
            p.durable = last;
        }
        shared.watch.send_replace(last);
        shared.cond.notify_all();
        crate::failpoint!("commit:after_publish");
    }
    let mut p = shared.progress.lock().expect("store lock");
    p.closed = true;
    drop(p);
    shared.cond.notify_all();
}

// `redb::Error` is large, but a failed commit aborts the process: this path is never hot.
#[allow(clippy::result_large_err)]
fn commit(db: &Database, batch: &[Batch]) -> Result<(), redb::Error> {
    crate::failpoint!("commit:begin");
    #[cfg(feature = "failpoints")]
    if crate::failpoint::mutant("two_txns") {
        // A bug that splits one atomic batch into one transaction per row.
        for (_, entries) in batch {
            for (kind, key, value) in entries {
                let mut txn = db.begin_write()?;
                txn.set_durability(Durability::Immediate);
                txn.open_table(STATE)?.insert(
                    format!("{kind}\0{key}").as_str(),
                    value.canonical().as_slice(),
                )?;
                txn.commit()?;
                crate::failpoint!("commit:after_commit");
            }
        }
        return Ok(());
    }
    let mut txn = db.begin_write()?;
    // The one durability level that makes `commit()` return only after the data is flushed
    // (redb: "guaranteed to be persistent as soon as commit returns"); see the module comment.
    #[cfg(feature = "failpoints")]
    txn.set_durability(if crate::failpoint::mutant("none_durability") {
        Durability::None
    } else {
        Durability::Immediate
    });
    #[cfg(not(feature = "failpoints"))]
    txn.set_durability(Durability::Immediate);
    {
        let mut t = txn.open_table(STATE)?;
        for (_, entries) in batch {
            for (kind, key, value) in entries {
                let k = format!("{kind}\0{key}");
                t.insert(k.as_str(), value.canonical().as_slice())?;
            }
            crate::failpoint!("commit:batch_inserted");
        }
    }
    crate::failpoint!("commit:before_commit");
    txn.commit()?;
    crate::failpoint!("commit:after_commit");
    Ok(())
}

/// Open the database file. With the `failpoints` feature and `SIGIL_FP_POWERLOSS` set it runs on
/// the power-loss backend of `failpoint.rs`; otherwise (always, in a shipped build) redb's own.
#[cfg(not(feature = "failpoints"))]
fn open_database(path: &Path) -> Result<Database, String> {
    Database::create(path).map_err(|e| format!("cannot open store: {e}"))
}

#[cfg(feature = "failpoints")]
fn open_database(path: &Path) -> Result<Database, String> {
    if std::env::var_os("SIGIL_FP_POWERLOSS").is_some() {
        let backend =
            crate::failpoint::Lossy::open(path).map_err(|e| format!("cannot open store: {e}"))?;
        return Database::builder()
            .create_with_backend(backend)
            .map_err(|e| format!("cannot open store: {e}"));
    }
    Database::create(path).map_err(|e| format!("cannot open store: {e}"))
}

/// The raw table of the store at `path` (`kind\0key` to canonical value), for the crash sweep
/// and `dump-store`.
pub fn dump_state(
    path: impl AsRef<Path>,
) -> Result<std::collections::BTreeMap<String, Vec<u8>>, String> {
    let db = Database::create(path.as_ref()).map_err(|e| format!("cannot open store: {e}"))?;
    let txn = db.begin_read().map_err(|e| e.to_string())?;
    let mut out = std::collections::BTreeMap::new();
    let t = match txn.open_table(STATE) {
        Ok(t) => t,
        Err(redb::TableError::TableDoesNotExist(_)) => return Ok(out),
        Err(e) => return Err(e.to_string()),
    };
    for item in t.iter().map_err(|e| e.to_string())? {
        let (k, v) = item.map_err(|e| e.to_string())?;
        out.insert(k.value().to_string(), v.value().to_vec());
    }
    Ok(out)
}

fn load(db: &Database) -> Result<Loaded, String> {
    let mut out = Loaded::default();
    let txn = db.begin_read().map_err(|e| e.to_string())?;
    let t = match txn.open_table(STATE) {
        Ok(t) => t,
        Err(redb::TableError::TableDoesNotExist(_)) => return Ok(out),
        Err(e) => return Err(e.to_string()),
    };
    for item in t.iter().map_err(|e| e.to_string())? {
        let (k, v) = item.map_err(|e| e.to_string())?;
        let (kind, key) = k.value().split_once('\0').ok_or("corrupt store key")?;
        // A record nests what a request carried a few levels deeper, so it gets more depth than
        // a request: anything the witness accepted must load again after a restart.
        let value = parse_with_depth(v.value(), MAX_DEPTH + 16)
            .map_err(|e| format!("corrupt store value: {e}"))?;
        match kind {
            "pk" => out.pk = value.as_str().map(str::to_string),
            "member" => {
                let a = value.as_arr().ok_or("corrupt member entry")?;
                let cid = a
                    .first()
                    .and_then(Json::as_str)
                    .ok_or("corrupt member entry")?;
                let ver = a
                    .get(1)
                    .and_then(Json::as_int)
                    .ok_or("corrupt member entry")?;
                out.member = Some((cid.to_string(), ver));
            }
            // `true` in older stores, the successor charter's hash since successor binding.
            // Anything but false/null is frozen: misreading it must fail closed.
            "frozen" => {
                out.frozen = !matches!(value, Json::Bool(false) | Json::Null);
                out.frozen_for = value.as_str().map(str::to_string);
            }
            "stamp" => {
                out.stamps.insert(key.to_string());
            }
            "stamp_key" => out.stamp_key = Some(value),
            "record" => {
                out.records.insert(key.to_string(), value);
            }
            "standby" => out.standby = Some(value),
            "fenced" => out.fenced = Some(value),
            "mirror" => {
                out.mirror.insert(key.to_string(), value);
            }
            "checkpoint" => {
                out.checkpoint.insert(key.to_string(), value);
            }
            // Format 2 may hold settled or checkpointed records; 3 pins the stamp key.
            // A later format is refused so an older binary cannot erase a safety boundary.
            "format" => {
                if !value.as_int().is_some_and(|f| (0..=3).contains(&f)) {
                    return Err(format!(
                        "store format {} is newer than this version reads",
                        value.canonical_string()
                    ));
                }
                out.format = value.as_int().unwrap();
            }
            "charter" => {
                out.charters.insert(key.to_string(), value);
            }
            "init" => out.init = Some(value),
            // A kind a later version wrote: skipped, so a store can roll back and forward.
            _ => {}
        }
    }
    Ok(out)
}
