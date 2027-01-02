//! Crash injection for the durability sweep (`tests/crash_sweep.rs`, docs/VERIFICATION.md §4d).
//!
//! This whole module exists only with the cargo feature `failpoints`, which is off in every
//! build that ships (`cargo build --release` has no such feature, and `failpoint!` then expands
//! to nothing: no call, no string, no environment lookup). The feature is switched on for the
//! test build alone, by a self dev-dependency in `Cargo.toml`.
//!
//! A *failpoint* is a named place in the code that touches the store: `failpoint!("commit:after_commit")`.
//! The environment of a test child process says what to do there:
//!
//! * `SIGIL_FP_AT=name:N`: abort the process (SIGABRT, no destructor, no flush, as a kill does)
//!   at the N-th hit of `name` (N from 1);
//! * `SIGIL_FP_TRACE=path`: append the name of every hit to `path` (the baseline run lists the
//!   points a scenario reaches);
//! * `SIGIL_FP_BATCHES=path`: append one JSON line per batch handed to `Store::submit`, so the
//!   parent knows what a state "after batch k" is;
//! * `SIGIL_FP_DELAY_MS=n`: sleep `n` ms before aborting (lets a reply that was wrongly sent
//!   before its commit reach the client, which is how the sweep sees a reply-before-commit);
//! * `SIGIL_FP_POWERLOSS=lose|random` and `SIGIL_FP_SEED=n`: open the database on [`Lossy`], a
//!   storage backend that keeps writes in memory until redb calls `sync_data`, and at the abort
//!   drops all of them (`lose`) or keeps a random, partly torn subset (`random`): what a power
//!   cut can leave. Without it the model is a killed process (the operating system keeps what
//!   was written);
//! * `SIGIL_FP_MUTANT=name`: break one durability property on purpose (see [`mutant`]); the
//!   sweep must notice.

use std::collections::HashMap;
use std::fs::File;
use std::io::{self, Write};
use std::os::unix::fs::FileExt;
use std::sync::{Arc, Mutex, MutexGuard, OnceLock, PoisonError};
use std::time::Duration;

use redb::StorageBackend;

struct Config {
    at: Option<(String, u64)>,
    trace: Option<String>,
    delay: Duration,
    mutant: Option<String>,
}

fn config() -> &'static Config {
    static C: OnceLock<Config> = OnceLock::new();
    C.get_or_init(|| {
        let at = std::env::var("SIGIL_FP_AT").ok().and_then(|v| {
            let (n, k) = v.rsplit_once(':')?;
            Some((n.to_string(), k.parse().ok()?))
        });
        Config {
            at,
            trace: std::env::var("SIGIL_FP_TRACE").ok(),
            delay: Duration::from_millis(
                std::env::var("SIGIL_FP_DELAY_MS")
                    .ok()
                    .and_then(|v| v.parse().ok())
                    .unwrap_or(0),
            ),
            mutant: std::env::var("SIGIL_FP_MUTANT")
                .ok()
                .filter(|m| !m.is_empty()),
        }
    })
}

fn append(path: &str, line: &str) {
    if let Ok(mut f) = std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(path)
    {
        let _ = f.write_all(line.as_bytes());
    }
}

static ARMED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(true);

/// Points do not count while the database file is being opened: the creation of the file itself
/// (redb cannot reopen one that was cut short) is not swept at the store level but made atomic by
/// `init-store` (build under a temporary name, rename when complete), which
/// `tests/crash_sweep_init.rs` sweeps.
pub fn disarm() {
    ARMED.store(false, std::sync::atomic::Ordering::SeqCst);
}

pub fn arm() {
    ARMED.store(true, std::sync::atomic::Ordering::SeqCst);
}

/// Is the deliberate bug `name` switched on (`SIGIL_FP_MUTANT`)?
pub fn mutant(name: &str) -> bool {
    config().mutant.as_deref() == Some(name)
}

static ABORT: Mutex<()> = Mutex::new(());

/// While the guard lives, no failpoint ends the process: for the harness's own record of what the
/// client was told, which an abort must not cut in half.
pub fn hold_abort() -> MutexGuard<'static, ()> {
    ABORT.lock().unwrap_or_else(PoisonError::into_inner)
}

/// The named point was reached: record it, and die if it is the chosen one.
pub fn hit(name: &'static str) {
    let c = config();
    if (c.at.is_none() && c.trace.is_none()) || !ARMED.load(std::sync::atomic::Ordering::SeqCst) {
        return;
    }
    static COUNTS: OnceLock<Mutex<HashMap<&'static str, u64>>> = OnceLock::new();
    let n = {
        let mut m = COUNTS
            .get_or_init(Default::default)
            .lock()
            .expect("failpoint lock");
        let n = m.entry(name).or_insert(0);
        *n += 1;
        *n
    };
    if let Some(t) = &c.trace {
        append(t, &format!("{name}\n"));
    }
    if let Some((at, k)) = &c.at {
        if at == name && *k == n {
            power_loss();
            if !c.delay.is_zero() {
                std::thread::sleep(c.delay);
            }
            let _whole = hold_abort();
            std::process::abort();
        }
    }
}

/// Log one submitted batch (`SIGIL_FP_BATCHES`).
pub fn log_batch(seq: u64, entries: &[crate::store::Entry]) {
    if let Ok(path) = std::env::var("SIGIL_FP_BATCHES") {
        let rows: Vec<crate::json::Json> = entries
            .iter()
            .map(|(k, key, v)| {
                crate::json::Json::Arr(vec![
                    k.as_str().into(),
                    crate::json::Json::str(key),
                    crate::json::Json::str(v.canonical_string()),
                ])
            })
            .collect();
        let line = crate::json::obj([
            ("seq", crate::json::Json::Int(seq as i128)),
            ("entries", crate::json::Json::Arr(rows)),
        ]);
        append(&path, &format!("{}\n", line.canonical_string()));
    }
}

// ------------------------------------------------------------------ power-loss storage backend

type Pending = Arc<Mutex<Vec<(u64, Vec<u8>)>>>;

type Files = Mutex<Vec<(Arc<File>, Pending)>>;

fn registry() -> &'static Files {
    static R: OnceLock<Files> = OnceLock::new();
    R.get_or_init(Default::default)
}

/// A file whose writes become durable only at `sync_data`: until then they sit in `pending`,
/// visible to reads, and are lost (or partly applied) by [`power_loss`].
#[derive(Debug)]
pub struct Lossy {
    file: Arc<File>,
    pending: Pending,
}

impl Lossy {
    pub fn open(path: &std::path::Path) -> io::Result<Lossy> {
        let file = Arc::new(
            std::fs::OpenOptions::new()
                .read(true)
                .write(true)
                .create(true)
                .truncate(false)
                .open(path)?,
        );
        let pending: Pending = Default::default();
        registry()
            .lock()
            .expect("failpoint lock")
            .push((file.clone(), pending.clone()));
        Ok(Lossy { file, pending })
    }
}

impl StorageBackend for Lossy {
    fn len(&self) -> Result<u64, io::Error> {
        Ok(self.file.metadata()?.len())
    }

    fn read(&self, offset: u64, len: usize) -> Result<Vec<u8>, io::Error> {
        let mut buf = vec![0u8; len];
        self.file.read_exact_at(&mut buf, offset)?;
        for (o, data) in self.pending.lock().expect("failpoint lock").iter() {
            let (lo, hi) = (
                (*o).max(offset),
                (*o + data.len() as u64).min(offset + len as u64),
            );
            if lo < hi {
                buf[(lo - offset) as usize..(hi - offset) as usize]
                    .copy_from_slice(&data[(lo - *o) as usize..(hi - *o) as usize]);
            }
        }
        Ok(buf)
    }

    fn set_len(&self, len: u64) -> Result<(), io::Error> {
        let _on = self.pending.lock().expect("failpoint lock"); // not after a power cut
        self.file.set_len(len)
    }

    fn sync_data(&self, _eventual: bool) -> Result<(), io::Error> {
        if mutant("skip_fsync") {
            return Ok(()); // a drive (or a filesystem option) that acknowledges a flush it did not do
        }
        crate::failpoint!("backend:before_sync");
        {
            let mut p = self.pending.lock().expect("failpoint lock");
            for (o, data) in p.drain(..) {
                self.file.write_all_at(&data, o)?;
            }
        }
        self.file.sync_data()?;
        crate::failpoint!("backend:after_sync");
        Ok(())
    }

    fn write(&self, offset: u64, data: &[u8]) -> Result<(), io::Error> {
        self.pending
            .lock()
            .expect("failpoint lock")
            .push((offset, data.to_vec()));
        crate::failpoint!("backend:write");
        Ok(())
    }
}

/// What an orderly shutdown leaves: everything the process wrote reaches the file.
pub fn flush_all() {
    for (file, pending) in registry().lock().expect("failpoint lock").iter() {
        for (o, data) in pending.lock().expect("failpoint lock").drain(..) {
            let _ = file.write_all_at(&data, o);
        }
    }
}

/// Apply the power-loss model to every [`Lossy`] file: `lose` keeps nothing that was not synced;
/// `random` keeps each unsynced write whole with probability 1/2, a prefix of it (a multiple of
/// 512 bytes) with probability 1/4, and nothing otherwise. Nothing is done without the variable.
/// The cut is final: the locks of the pending writes are kept, so no thread that is still running
/// (a commit under way on the writer thread) writes or syncs anything after it.
fn power_loss() {
    let Ok(mode) = std::env::var("SIGIL_FP_POWERLOSS") else {
        return;
    };
    let mut x = std::env::var("SIGIL_FP_SEED")
        .ok()
        .and_then(|s| s.parse::<u64>().ok())
        .unwrap_or(1)
        | 1;
    let mut next = move || {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        x
    };
    for (file, pending) in registry().lock().expect("failpoint lock").iter() {
        let mut off = pending.lock().expect("failpoint lock");
        for (o, data) in off.drain(..) {
            if mode != "random" {
                continue;
            }
            let r = next() % 4;
            let keep = match r {
                0 | 1 => data.len(),
                2 => (next() as usize % (data.len() / 512 + 1)) * 512,
                _ => 0,
            };
            let _ = file.write_all_at(&data[..keep.min(data.len())], o);
        }
        std::mem::forget(off);
    }
}
