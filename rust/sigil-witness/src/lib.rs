//! A Sigil v0 witness, wire-compatible with the Python reference in `sigil/`.
//!
//! * [`json`]: JSON values and the canonical encoding (byte-identical to the reference);
//! * [`crypto`]: domain-separated BLAKE2b-256 and Ed25519, with batch verification;
//! * [`model`], [`locks`], [`proofs`], [`charter`]: SPEC §3;
//! * [`witness`]: SPEC §5 (SPEND, RELEASE, STATUS, FREEZE, ADOPT, HEARTBEAT);
//! * [`succession`]: SPEC §5.5 standby members (MIRROR, STANDBY, SUCCEED, the dead man);
//! * [`stamps`]: blind RSA-FDH stamps (SPEC §3.10);
//! * [`gossip`]: storage of gossiped charter chains, equivocation proofs and fork evidence;
//! * [`store`]: durable state with group commit; `failpoint` (feature `failpoints`, tests only) injects crashes into it;
//! * [`server`]: the v0 HTTP JSON wire protocol (docs/WIRE.md), and [`client`] the little of it a
//!   standby member calls (heartbeats);
//! * [`ratelimit`]: admission control (per-client token buckets, connection caps).

// Loop contracts (json.rs) are attributes on loops; only Kani builds see them.
#![cfg_attr(kani, feature(stmt_expr_attributes, proc_macro_hygiene))]

pub mod charter;
pub mod client;
pub mod crypto;
#[cfg(feature = "failpoints")]
pub mod failpoint;
pub mod gossip;
pub mod json;
pub mod locks;
pub mod model;
pub mod probe_url;
pub mod proofs;
pub mod ratelimit;
pub mod server;
pub mod stamps;
pub mod store;
pub mod succession;
pub mod testkit;
pub mod witness;

/// A named crash-injection point; see `failpoint.rs`. Compiled out unless the cargo feature
/// `failpoints` is on (it is on for the test build only), so a release binary has none.
#[cfg(feature = "failpoints")]
#[macro_export]
macro_rules! failpoint {
    ($name:expr) => {
        $crate::failpoint::hit($name)
    };
}

#[cfg(not(feature = "failpoints"))]
#[macro_export]
macro_rules! failpoint {
    ($name:expr) => {};
}

pub use charter::Registry;
pub use crypto::KeyPair;
pub use json::Json;
pub use succession::Standby;
pub use witness::Witness;

/// Load a key file written by `python -m sigil.witnessd keygen`: `{"seed": hex, "pk": hex}`.
pub fn load_key(path: &str) -> Result<KeyPair, String> {
    let text = std::fs::read(path).map_err(|e| format!("{path}: {e}"))?;
    let v = json::parse(&text).map_err(|e| format!("{path}: {e}"))?;
    let seed = v
        .get("seed")
        .and_then(Json::as_str)
        .ok_or_else(|| format!("{path}: no seed"))?;
    let seed: [u8; 32] = crypto::decode_hex(seed)
        .and_then(|b| b.try_into().ok())
        .ok_or_else(|| format!("{path}: seed must be 32 bytes of hex"))?;
    let kp = KeyPair::from_seed(&seed);
    if let Some(pk) = v.get("pk") {
        if pk.as_str() != Some(kp.pk.as_str()) {
            return Err(format!("{path}: public key does not match seed"));
        }
    }
    Ok(kp)
}

/// Load a charter registry file `{cid: [charter, …]}`, verifying every chain.
pub fn load_registry(path: &str) -> Result<Registry, String> {
    let text = std::fs::read(path).map_err(|e| format!("{path}: {e}"))?;
    let v = json::parse(&text).map_err(|e| format!("{path}: {e}"))?;
    Registry::from_json(&v)
}

/// Write `data` to `path` readable only by its owner (mode 0600), as the reference's
/// `_write_private` does for key files and the stamp key.
#[cfg(unix)]
pub fn write_private(path: &str, data: &[u8]) -> std::io::Result<()> {
    use std::io::Write;
    use std::os::unix::fs::{OpenOptionsExt, PermissionsExt};
    let mut f = std::fs::OpenOptions::new()
        .write(true)
        .create(true)
        .truncate(true)
        .mode(0o600)
        .open(path)?;
    f.write_all(data)?;
    f.sync_all()?;
    std::fs::set_permissions(path, std::fs::Permissions::from_mode(0o600))?;
    sync_parent_dir(path);
    Ok(())
}

/// Flush the directory that holds `path`, so that the file's directory entry (its creation, a
/// rename into place) survives a crash too. Best effort: a directory some filesystems cannot flush
/// is no reason to fail the write that was already made durable.
pub fn sync_parent_dir(path: &str) {
    let dir = std::path::Path::new(path)
        .parent()
        .filter(|d| !d.as_os_str().is_empty())
        .unwrap_or(std::path::Path::new("."));
    if let Ok(d) = std::fs::File::open(dir) {
        // `sync_all` is fcntl(F_FULLFSYNC) on macOS (std's `File::sync_all`), fsync elsewhere.
        let _ = d.sync_all();
    }
}

/// Create a private key file exclusively and atomically: the bytes are written and flushed under a
/// temporary name and linked to `path` only when complete, so a crash leaves either no file or the
/// whole one (never an empty or half-written identity that blocks a retry), and an existing file
/// is never replaced (`ErrorKind::AlreadyExists`). The directory is flushed afterwards.
#[cfg(unix)]
pub fn write_private_new(path: &str, data: &[u8]) -> std::io::Result<()> {
    use std::io::Write;
    use std::os::unix::fs::OpenOptionsExt;
    #[cfg(feature = "failpoints")]
    if failpoint::mutant("key_not_atomic") {
        // The old order: create the final file, then write it.
        let mut f = std::fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .mode(0o600)
            .open(path)?;
        failpoint!("file:created");
        f.write_all(data)?;
        return f.sync_all();
    }
    let target = std::path::Path::new(path);
    let name = target.file_name().and_then(|n| n.to_str()).unwrap_or("key");
    let tmp = target.with_file_name(format!(".{name}.tmp-{}", std::process::id()));
    let _ = std::fs::remove_file(&tmp);
    let mut f = std::fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .mode(0o600)
        .open(&tmp)?;
    let written = f.write_all(data).and_then(|_| f.sync_all());
    drop(f);
    failpoint!("file:tmp_synced");
    let linked = written.and_then(|_| std::fs::hard_link(&tmp, target));
    failpoint!("file:linked");
    let _ = std::fs::remove_file(&tmp);
    match linked {
        Ok(()) => {
            sync_parent_dir(path);
            Ok(())
        }
        Err(e) => Err(e),
    }
}

#[cfg(not(unix))]
pub fn write_private(path: &str, data: &[u8]) -> std::io::Result<()> {
    std::fs::write(path, data)
}

#[cfg(not(unix))]
pub fn write_private_new(path: &str, data: &[u8]) -> std::io::Result<()> {
    use std::io::Write;
    let mut f = std::fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(path)?;
    f.write_all(data)?;
    f.sync_all()
}

/// The operator token in `path` that authorises `/v0/freeze` and `/v0/adopt` (trimmed).
pub fn load_admin_token(path: &str) -> Result<String, String> {
    let t = std::fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
    let t = t.trim();
    if t.is_empty() {
        return Err(format!("{path}: empty admin token"));
    }
    Ok(t.to_string())
}
