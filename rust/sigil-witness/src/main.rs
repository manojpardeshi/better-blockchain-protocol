//! The witness daemon, with the same files and flags as `python -m sigil.witnessd`.
//!
//! ```text
//! sigil-witness keygen  --out key.json
//! sigil-witness genesis --name orion --keys k1.pub k2.pub k3.pub k4.pub --out registry.json \
//!                       [--committee m1.pub m2.pub m3.pub m4.pub --dead-man SECONDS] [--evidence]
//! sigil-witness init-store --key key.json --registry registry.json --constellation <cid> \
//!                       --store data.redb [--adopt] [--stamps]
//! sigil-witness init-store --standby --key key.json --registry registry.json --constellation <cid> \
//!                       --store standby.redb [--wait]
//! sigil-witness run     --key key.json --registry registry.json --constellation <cid> \
//!                       --store data.redb [--host 127.0.0.1] [--port 7000] [--stamps] \
//!                       [--init-stamps] [--admin-token FILE] [--stamp-token FILE] [--desk-config FILE] \
//!                       [--adopt] [--rate-limit R] [--rate-burst B]
//!                       [--tls-cert FILE --tls-key FILE | --insecure-http] [--admin-host H --admin-port P]
//! sigil-witness standby --key key.json --registry registry.json --constellation <cid> \
//!                       --store standby.redb [--host 127.0.0.1] [--port 7100] [--wait] \
//!                       [--admin-token FILE] [--members URL ...] [--probe-every S] \
//!                       [--rate-limit R] [--rate-burst B]
//!                       [--tls-cert FILE --tls-key FILE | --insecure-http] [--admin-host H --admin-port P]
//! ```
//!
//! `init-store` is the ONE-TIME step before a witness's (or standby's) first start: it creates the
//! store, writes the key, the join of charter version 0 and finally a marker binding the store to
//! the key, the constellation and the role. `run` and `standby` start only from a store carrying
//! that marker (or, for stores older than it, a joined identity) and refuse a missing, empty or
//! foreign store: a witness that rejoins with no memory of its votes can equivocate. A key whose
//! store is lost must never be started again; recovery is rotation (docs/OPERATOR_TESTNET.md
//! "Lost store"). `init-store` is idempotent (it completes an interrupted run and does nothing on
//! an initialised store). `--require-existing-store` is a deprecated no-op. A witness that joins by
//! ADOPT is initialised with `init-store --adopt`, a standby that waits with `--standby --wait`.
//!
//! Transport security (docs/WIRE.md "Transport security"): `--tls-cert` and `--tls-key` make the
//! listener speak HTTPS (rustls, TLS 1.2 minimum). A non-loopback `--host` (or `--admin-host`)
//! without TLS is refused unless `--insecure-http` says TLS terminates in front of the daemon.
//! `--admin-port` opens a second listener, at `--admin-host` (default 127.0.0.1), that serves the
//! operator calls only; the main listener then refuses them even with a valid token (it needs
//! `--admin-token`). The standby's heartbeat prober (`--members`) speaks `http://` and `https://`, verifying
//! certificates against the system roots or `--ca-file`.
//!
//! `standby` serves a member of a successor committee (SPEC §5.5): it mirrors bindings, probes
//! the version's members (`--members`, every `--probe-every` seconds) and signs a successor when
//! asked cooperatively or once the dead-man period has passed. A fresh store stands by for
//! version 0 at once; with `--wait` it waits for `/v0/standby` with the handover of a later
//! version. `/v0/standby`, `/v0/succeed` and `/v0/probe` need the token in `--admin-token FILE`.
//!
//! Every vote is made durable before it is sent, so the daemon may be killed at any moment,
//! even with SIGKILL, and restarted on the same store.
//!
//! `--stamps` requires a stamp with every SPEND and sells them; the stamp key lives in
//! `<store>.stamps.json` (the reference's file and format). The store
//! pins its public key; losing the file after activation refuses startup. `init-store --stamps`
//! creates and pins it; on an existing store, creating a stamp key for the first time requires
//! `run --init-stamps`. `init-store` joins charter version 0; a new member of a later version is
//! initialised with `init-store --adopt` and waits for `/v0/adopt`. The rotation calls need the token in `--admin-token FILE`.
//!
//! Stamps are sold only through a payment gate (docs/design/PAID_STAMPS.md): `/v0/sell_stamp` is
//! an operator call. `--stamp-token FILE` is a second token that authorises it and nothing else
//! (the stamp desk's); `--stamps` needs it or `--admin-token`. `--desk-config FILE` (JSON
//! `{url, pk, asset, amount, max_batch}`) is what `/v0/info` then advertises as `desk`.
//!
//! A witness listening on a non-loopback `--host` limits each client to `--rate-limit` requests
//! per second (default 20, bursts of `--rate-burst`, default 100; docs/WIRE.md "Admission
//! control"); `--rate-limit 0` disables it. On loopback there is no limit unless asked for.

use std::io::Write;
use std::sync::Arc;

use clap::{Parser, Subcommand};
use sigil_witness::charter::{constellation_id, short, Successor, MAX_WITNESSES};
use sigil_witness::json::{obj, parse, Json};
use sigil_witness::stamps::load_mint_checked;
use sigil_witness::store::Store;
use sigil_witness::witness::system_clock;
use sigil_witness::{
    load_admin_token, load_key, load_registry, probe_url, ratelimit, server, write_private_new,
    KeyPair, Standby, Witness,
};

#[derive(Parser)]
#[command(name = "sigil-witness", about = "Sigil v0 witness (Rust)", version)]
struct Cli {
    #[command(subcommand)]
    cmd: Cmd,
}

#[derive(Subcommand)]
enum Cmd {
    /// Generate a witness key (private file 0600, public key in <out>.pub).
    Keygen {
        #[arg(long)]
        out: String,
    },
    /// Create a constellation (charter version 0) from witness public keys.
    Genesis {
        #[arg(long)]
        name: String,
        /// Public keys: .pub files, key files or hex.
        #[arg(long, num_args = 1.., required = true)]
        keys: Vec<String>,
        /// Registry file (merged into if it exists).
        #[arg(long)]
        out: String,
        /// Successor committee public keys (SPEC 5.5).
        #[arg(long, num_args = 1..)]
        committee: Vec<String>,
        /// Declare that every member serves STATUS evidence (SPEC 3.7, 4 rule 3b); only if all do.
        #[arg(long)]
        evidence: bool,
        /// Dead-man period in seconds (with --committee).
        #[arg(long)]
        dead_man: Option<i64>,
    },
    /// Create the store of a witness (or, with --standby, a standby member) for its first start. Run it
    /// ONCE, before the first `run`/`standby`, never from a unit file or container start command.
    /// Refuses a store of another key, constellation or role; does nothing on an initialised store.
    InitStore {
        #[arg(long)]
        key: String,
        #[arg(long)]
        registry: String,
        #[arg(long)]
        constellation: String,
        #[arg(long)]
        store: String,
        /// A standby member's store (default: a witness's).
        #[arg(long)]
        standby: bool,
        /// Witness joining a LATER charter version by rotation: join nothing now, wait for /v0/adopt.
        #[arg(long, conflicts_with_all = ["standby", "wait"])]
        adopt: bool,
        /// Standby: wait for /v0/standby into a later charter version.
        #[arg(long, requires = "standby")]
        wait: bool,
        /// Witness: also create and pin the stamp key (<store>.stamps.json) for `run --stamps`.
        #[arg(long, conflicts_with = "standby")]
        stamps: bool,
    },
    /// Serve a successor-committee member (SPEC 5.5).
    Standby {
        #[arg(long)]
        key: String,
        #[arg(long)]
        registry: String,
        #[arg(long)]
        constellation: String,
        #[arg(long)]
        store: String,
        /// Deprecated no-op: an initialised store is now always required (see init-store).
        #[arg(long)]
        require_existing_store: bool,
        #[arg(long, default_value = "127.0.0.1")]
        host: String,
        #[arg(long, default_value_t = 7100)]
        port: u16,
        /// File holding the operator token that authorises /v0/standby, /v0/succeed, /v0/probe.
        #[arg(long, value_name = "FILE")]
        admin_token: Option<String>,
        /// Deprecated no-op: whether a standby waits is chosen by `init-store --standby --wait`.
        #[arg(long)]
        wait: bool,
        /// Member origins to probe for heartbeats (http://host:port or https://host:port).
        #[arg(long, num_args = 0..)]
        members: Vec<String>,
        /// CA bundle (PEM) for probing https:// members; replaces the system trust roots.
        #[arg(long, value_name = "FILE")]
        ca_file: Option<String>,
        /// Probe the members every this many seconds.
        #[arg(long)]
        probe_every: Option<f64>,
        /// Requests per second per client (0: no limit; default 20 on a non-loopback host, none on loopback).
        #[arg(long, value_name = "R", value_parser = parse_rate)]
        rate_limit: Option<f64>,
        /// Requests a client may burst above the rate.
        #[arg(long, value_name = "B", default_value_t = ratelimit::DEFAULT_BURST)]
        rate_burst: u32,
        /// A reverse proxy (an IP network, repeatable) whose X-Forwarded-For names the client for the rate limit; ignored from any other peer.
        #[arg(long, value_name = "CIDR")]
        trusted_proxy: Vec<String>,
        /// PEM certificate chain: serve HTTPS (TLS 1.2 minimum). Needs --tls-key.
        #[arg(long, value_name = "FILE", requires = "tls_key")]
        tls_cert: Option<String>,
        /// PEM private key of --tls-cert.
        #[arg(long, value_name = "FILE", requires = "tls_cert")]
        tls_key: Option<String>,
        /// Allow plain HTTP on a non-loopback address (only where TLS terminates in front of this daemon).
        #[arg(long)]
        insecure_http: bool,
        /// Address of the operator-only listener (default 127.0.0.1; with --admin-port).
        #[arg(long, value_name = "H", requires = "admin_port")]
        admin_host: Option<String>,
        /// Serve the operator calls only on this second listener (0: any free port); the main listener refuses them.
        #[arg(long, value_name = "P", requires = "admin_token")]
        admin_port: Option<u16>,
    },
    /// Serve a witness.
    Run {
        #[arg(long)]
        key: String,
        #[arg(long)]
        registry: String,
        #[arg(long)]
        constellation: String,
        #[arg(long)]
        store: String,
        /// Deprecated no-op: an initialised store is now always required (see init-store).
        #[arg(long, conflicts_with = "unsafe_memory_store")]
        require_existing_store: bool,
        #[arg(long, default_value = "127.0.0.1")]
        host: String,
        #[arg(long, default_value_t = 7000)]
        port: u16,
        /// Require a stamp with every spend (and sell stamps); key in <store>.stamps.json.
        #[arg(long)]
        stamps: bool,
        /// Enable stamps on an existing store for the first time.
        #[arg(long, requires = "stamps")]
        init_stamps: bool,
        /// File holding the operator token that authorises /v0/freeze and /v0/adopt.
        #[arg(long, value_name = "FILE")]
        admin_token: Option<String>,
        /// File holding a token that authorises /v0/sell_stamp and nothing else (the stamp desk's).
        #[arg(long, value_name = "FILE")]
        stamp_token: Option<String>,
        /// JSON {url, pk, asset, amount, max_batch}: the stamp desk /v0/info advertises.
        #[arg(long, value_name = "FILE", requires = "stamps")]
        desk_config: Option<String>,
        /// Deprecated no-op: whether a witness waits for /v0/adopt is chosen by `init-store --adopt`.
        #[arg(long)]
        adopt: bool,
        /// Requests per second per client (0: no limit; default 20 on a non-loopback host, none on loopback).
        #[arg(long, value_name = "R", value_parser = parse_rate)]
        rate_limit: Option<f64>,
        /// Requests a client may burst above the rate.
        #[arg(long, value_name = "B", default_value_t = ratelimit::DEFAULT_BURST)]
        rate_burst: u32,
        /// A reverse proxy (an IP network, repeatable) whose X-Forwarded-For names the client for the rate limit; ignored from any other peer.
        #[arg(long, value_name = "CIDR")]
        trusted_proxy: Vec<String>,
        /// PEM certificate chain: serve HTTPS (TLS 1.2 minimum). Needs --tls-key.
        #[arg(long, value_name = "FILE", requires = "tls_key")]
        tls_cert: Option<String>,
        /// PEM private key of --tls-cert.
        #[arg(long, value_name = "FILE", requires = "tls_cert")]
        tls_key: Option<String>,
        /// Allow plain HTTP on a non-loopback address (only where TLS terminates in front of this daemon).
        #[arg(long)]
        insecure_http: bool,
        /// Address of the operator-only listener (default 127.0.0.1; with --admin-port).
        #[arg(long, value_name = "H", requires = "admin_port")]
        admin_host: Option<String>,
        /// Serve the operator calls only on this second listener (0: any free port); the main listener refuses them.
        #[arg(long, value_name = "P", requires = "admin_token")]
        admin_port: Option<u16>,
        /// Use Ed25519 batch verification for seals and proofs (faster). Off by default: batch
        /// verification accepts a few malformed signatures that single verification, and so the
        /// Python reference, rejects (docs/BENCHMARKS.md).
        #[arg(long)]
        batch_verify: bool,
        /// Deprecated no-op: single verification is the default.
        #[arg(long, hide = true)]
        no_batch_verify: bool,
        /// Async worker threads (default: one per CPU).
        #[arg(long)]
        threads: Option<usize>,
        /// Keep state in memory only. FOR BENCHMARKS ONLY: a restart forgets every vote.
        #[arg(long)]
        unsafe_memory_store: bool,
        /// Signed bonds document served at GET /v0/bonds, re-read on every request (docs/design/BONDS.md).
        #[arg(long, value_name = "FILE")]
        bonds: Option<String>,
    },
}

/// The stamp-desk advertisement of `--desk-config`: exactly `{url, pk, asset, amount, max_batch}`
/// in the shape clients accept (`sigil.server._desk_advert`); anything else would be ignored by
/// every client, so it is refused here.
fn load_desk_config(path: &str) -> Result<Json, String> {
    let bad = || {
        format!(
            "{path}: a desk config is {{url, pk, asset, amount, max_batch}}: an http(s) url, a 64-hex-digit pk, a string asset, \
             positive integer amount, max_batch in 1..1024"
        )
    };
    let text = std::fs::read(path).map_err(|e| format!("{path}: {e}"))?;
    let v = parse(&text).map_err(|e| format!("{path}: {e}"))?;
    let m = v.as_obj().ok_or_else(bad)?;
    let text_of = |k: &str| m.get(k).and_then(Json::as_str).filter(|s| !s.is_empty());
    let int_of = |k: &str| match m.get(k) {
        Some(Json::Int(i)) => Some(*i),
        _ => None,
    };
    let ok = m.len() == 5
        && text_of("url").is_some_and(|u| u.starts_with("http://") || u.starts_with("https://"))
        && text_of("pk").is_some_and(|k| {
            k.len() == 64
                && k.bytes()
                    .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
        })
        && text_of("asset").is_some()
        && int_of("amount").is_some_and(|a| a > 0)
        && int_of("max_batch").is_some_and(|b| (1..=1024).contains(&b));
    if ok {
        Ok(v)
    } else {
        Err(bad())
    }
}

fn pub_path(key: &str) -> String {
    match key.rfind('.') {
        Some(i) if !key[i..].contains('/') => format!("{}.pub", &key[..i]),
        _ => format!("{key}.pub"),
    }
}

fn read_pk(arg: &str) -> Result<String, String> {
    if !std::path::Path::new(arg).exists() {
        let pk = arg.to_lowercase();
        if !sigil_witness::charter::is_hash_str(&pk) {
            return Err(format!("{arg}: neither a file nor hex"));
        }
        return Ok(pk);
    }
    let text = std::fs::read_to_string(arg).map_err(|e| e.to_string())?;
    let text = text.trim();
    if text.starts_with('{') {
        let v = parse(text.as_bytes()).map_err(|e| e.to_string())?;
        v.get("pk")
            .and_then(Json::as_str)
            .map(str::to_string)
            .ok_or_else(|| format!("{arg}: no pk"))
    } else {
        Ok(text.to_string())
    }
}

fn main() {
    let cli = Cli::parse();
    let r = match cli.cmd {
        Cmd::Keygen { out } => keygen(&out),
        Cmd::Genesis {
            name,
            keys,
            out,
            committee,
            dead_man,
            evidence,
        } => genesis(&name, &keys, &out, &committee, dead_man, evidence),
        Cmd::InitStore {
            key,
            registry,
            constellation,
            store,
            standby,
            adopt,
            wait,
            stamps,
        } => init_store(InitArgs {
            key,
            registry,
            cid: constellation,
            store,
            standby,
            adopt,
            wait,
            stamps,
        }),
        Cmd::Standby {
            key,
            registry,
            constellation,
            store,
            require_existing_store,
            host,
            port,
            admin_token,
            wait,
            members,
            ca_file,
            probe_every,
            rate_limit,
            rate_burst,
            trusted_proxy,
            tls_cert,
            tls_key,
            insecure_http,
            admin_host,
            admin_port,
        } => standby(StandbyArgs {
            key,
            registry,
            cid: constellation,
            store,
            require_existing_store,
            host,
            port,
            admin_token,
            wait,
            members,
            ca_file,
            probe_every,
            rate_limit,
            rate_burst,
            net: Transport {
                tls_cert,
                tls_key,
                insecure_http,
                admin_host,
                admin_port,
                trusted_proxy,
            },
        }),
        Cmd::Run {
            key,
            registry,
            constellation,
            store,
            require_existing_store,
            host,
            port,
            stamps,
            init_stamps,
            admin_token,
            stamp_token,
            desk_config,
            adopt,
            rate_limit,
            rate_burst,
            trusted_proxy,
            tls_cert,
            tls_key,
            insecure_http,
            admin_host,
            admin_port,
            batch_verify,
            no_batch_verify,
            threads,
            unsafe_memory_store,
            bonds,
        } => run(RunArgs {
            key,
            registry,
            cid: constellation,
            store,
            require_existing_store,
            host,
            port,
            stamps,
            init_stamps,
            admin_token,
            stamp_token,
            desk_config,
            adopt,
            rate_limit,
            rate_burst,
            net: Transport {
                tls_cert,
                tls_key,
                insecure_http,
                admin_host,
                admin_port,
                trusted_proxy,
            },
            batch: batch_verify && !no_batch_verify,
            threads,
            memory: unsafe_memory_store,
            bonds,
        }),
    };
    if let Err(e) = r {
        eprintln!("sigil-witness: {e}");
        std::process::exit(1);
    }
}

fn keygen(out: &str) -> Result<(), String> {
    use std::io::Write;
    let pub_file = pub_path(out);
    match std::fs::symlink_metadata(&pub_file) {
        Ok(_) => {
            return Err(format!(
                "{pub_file}: already exists; refusing to replace a witness key"
            ))
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
        Err(e) => return Err(format!("{pub_file}: {e}")),
    }
    let (kp, seed) = KeyPair::generate();
    let v = obj([
        ("seed", Json::str(hex::encode(seed))),
        ("pk", Json::str(&kp.pk)),
    ]);
    write_private_new(out, &v.canonical()).map_err(|e| format!("{out}: {e}"))?;
    let mut f = std::fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&pub_file)
        .map_err(|e| format!("{pub_file}: {e}"))?;
    f.write_all(format!("{}\n", kp.pk).as_bytes())
        .map_err(|e| format!("{pub_file}: {e}"))?;
    f.sync_all().map_err(|e| format!("{pub_file}: {e}"))?;
    sigil_witness::sync_parent_dir(&pub_file);
    println!("{}", kp.pk);
    Ok(())
}

fn genesis(
    name: &str,
    keys: &[String],
    out: &str,
    committee: &[String],
    dead_man: Option<i64>,
    evidence: bool,
) -> Result<(), String> {
    let pks = keys
        .iter()
        .map(|k| read_pk(k))
        .collect::<Result<Vec<_>, _>>()?;
    let mut uniq = pks.clone();
    uniq.sort();
    uniq.dedup();
    if pks.is_empty() || uniq.len() != pks.len() {
        return Err("witness list must be non-empty and unique".into());
    }
    if pks.len() > MAX_WITNESSES {
        return Err(format!("a charter names at most {MAX_WITNESSES} witnesses"));
    }
    if committee.is_empty() != dead_man.is_none() {
        return Err("--committee and --dead-man go together".into());
    }
    let mut body = obj([
        ("name", Json::str(name)),
        ("version", Json::Int(0)),
        (
            "witnesses",
            Json::Arr(pks.into_iter().map(Json::Str).collect()),
        ),
        ("prev", Json::Null),
    ]);
    if let Some(d) = dead_man {
        let ks = committee
            .iter()
            .map(|k| read_pk(k))
            .collect::<Result<Vec<_>, _>>()?;
        let succ = obj([
            (
                "committee",
                Json::Arr(ks.into_iter().map(Json::Str).collect()),
            ),
            ("dead_man", Json::Int(d as i128)),
        ]);
        Successor::parse(&succ).map_err(|_| {
            format!("a committee is a list of 1..{MAX_WITNESSES} distinct keys and dead_man a positive integer")
        })?;
        if let Json::Obj(m) = &mut body {
            m.insert("successor".into(), succ);
        }
    }
    if evidence {
        if let Json::Obj(m) = &mut body {
            m.insert("evidence".into(), Json::Bool(true));
        }
    }
    let cid = constellation_id(&body);
    let mut reg = match std::fs::read(out) {
        Ok(b) => parse(&b).map_err(|e| format!("{out}: {e}"))?,
        Err(_) => Json::Obj(Default::default()),
    };
    if let Json::Obj(m) = &mut reg {
        m.insert(
            cid.clone(),
            Json::Arr(vec![obj([
                ("body", body),
                ("sigs", Json::Obj(Default::default())),
            ])]),
        );
    } else {
        return Err(format!("{out}: not a registry"));
    }
    let tmp = format!("{out}.tmp");
    std::fs::write(&tmp, reg.canonical()).map_err(|e| e.to_string())?;
    std::fs::rename(&tmp, out).map_err(|e| e.to_string())?;
    println!("{cid}");
    Ok(())
}

/// The TLS and admin-listener flags both daemons take (docs/WIRE.md "Transport security").
struct Transport {
    tls_cert: Option<String>,
    tls_key: Option<String>,
    insecure_http: bool,
    admin_host: Option<String>,
    admin_port: Option<u16>,
    trusted_proxy: Vec<String>,
}

/// What a daemon serves with: an optional TLS acceptor and an optional bound admin listener.
struct Listeners {
    tls: Option<server::TlsAcceptor>,
    admin: Option<std::net::TcpListener>,
}

impl Transport {
    /// Refuse an insecure exposure and read the certificate, before anything else is opened.
    /// The admin listener is bound here (std, non-blocking) so a bad address fails at start.
    fn open(&self, host: &str) -> Result<Listeners, String> {
        let admin_host = self.admin_host.as_deref().unwrap_or("127.0.0.1");
        let mut exposed = vec![("--host", host)];
        if self.admin_port.is_some() {
            exposed.push(("--admin-host", admin_host));
        }
        server::require_secure_exposure(&exposed, self.tls_cert.is_some(), self.insecure_http)?;
        let tls = match (&self.tls_cert, &self.tls_key) {
            (Some(c), Some(k)) => Some(server::load_tls(c, k)?),
            (None, None) => None,
            _ => return Err("--tls-cert and --tls-key go together".into()),
        };
        let admin = match self.admin_port {
            Some(p) => {
                let l = std::net::TcpListener::bind((admin_host, p))
                    .map_err(|e| format!("{admin_host}:{p}: {e}"))?;
                l.set_nonblocking(true).map_err(|e| e.to_string())?;
                Some(l)
            }
            None => None,
        };
        Ok(Listeners { tls, admin })
    }
}

/// A shutdown signal that any number of servers can wait on. The signal handlers are installed
/// when this is called (before the daemon announces it is listening), not when first polled.
fn shutdown_fanout() -> (
    impl Fn() -> std::pin::Pin<Box<dyn std::future::Future<Output = ()> + Send>>,
    tokio::task::JoinHandle<()>,
) {
    let (tx, rx) = tokio::sync::watch::channel(false);
    #[cfg(unix)]
    let (mut term, mut int) = {
        use tokio::signal::unix::{signal, SignalKind};
        (
            signal(SignalKind::terminate()).expect("SIGTERM handler"),
            signal(SignalKind::interrupt()).expect("SIGINT handler"),
        )
    };
    let h = tokio::spawn(async move {
        #[cfg(unix)]
        tokio::select! {
            _ = int.recv() => {}
            _ = term.recv() => {}
        }
        #[cfg(not(unix))]
        let _ = tokio::signal::ctrl_c().await;
        let _ = tx.send(true);
    });
    let wait = move || {
        let mut rx = rx.clone();
        Box::pin(async move {
            let _ = rx.wait_for(|v| *v).await;
        }) as std::pin::Pin<Box<dyn std::future::Future<Output = ()> + Send>>
    };
    (wait, h)
}

/// Serve `public` on `listener`, and `admin` (the operator-call router) on the admin listener
/// if there is one, until a termination signal.
#[allow(clippy::too_many_arguments)]
async fn serve_all(
    listener: tokio::net::TcpListener,
    public: axum::Router,
    admin: Option<(std::net::TcpListener, axum::Router)>,
    per_client: Option<usize>,
    tls: Option<server::TlsAcceptor>,
    proxies: ratelimit::TrustedProxies,
    scheme: &str,
    wait: impl Fn() -> std::pin::Pin<Box<dyn std::future::Future<Output = ()> + Send>>,
) -> Result<(), String> {
    let main = tokio::spawn(server::serve_tls_proxied(
        listener,
        public,
        per_client,
        tls.clone(),
        proxies,
        wait(),
    ));
    let adm = match admin {
        Some((l, router)) => {
            let l = tokio::net::TcpListener::from_std(l).map_err(|e| e.to_string())?;
            if let Ok(a) = l.local_addr() {
                println!("operator calls on {scheme}://{}:{}", a.ip(), a.port());
                let _ = std::io::stdout().flush();
            }
            Some(tokio::spawn(server::serve_tls(
                l,
                router,
                None,
                tls,
                wait(),
            )))
        }
        None => None,
    };
    main.await
        .map_err(|e| e.to_string())?
        .map_err(|e| e.to_string())?;
    if let Some(a) = adm {
        a.await
            .map_err(|e| e.to_string())?
            .map_err(|e| e.to_string())?;
    }
    Ok(())
}

/// Why a daemon refuses to start without an initialised store (the Python daemon's text).
const NO_STORE_ADVICE: &str = "A witness that restarts with no memory of its votes can sign a second vote for a sigil it has \
    already voted on, and f such witnesses double-spend. Start a witness for the FIRST time with `init-store` (once, never \
    from a unit file's ExecStartPre or a container's start command). If this witness has served before, its store was lost \
    or replaced: never start this key again; rotate it out (docs/OPERATOR_TESTNET.md \"Lost store\")";

fn refuse(store: &str, why: &str, advice: bool) -> String {
    if advice {
        format!("{store}: {why}. {NO_STORE_ADVICE}")
    } else {
        format!("{store}: {why}")
    }
}

/// A missing store is refused before it can be created by opening it.
fn no_store_unless_exists(store: &str, role: &str) -> Result<(), String> {
    if std::fs::symlink_metadata(store).is_err() {
        return Err(refuse(store, &format!("no {role} store exists here"), true));
    }
    Ok(())
}

/// The `init-store` binding of a loaded store, as its `join` mode, or a refusal. A store older than
/// the marker counts as initialised when it holds a joined identity (`pk` and a member or standby
/// row); anything else never served, or lost what it held, and is refused.
fn check_marker(
    store: &str,
    role: &str,
    loaded: &sigil_witness::store::Loaded,
    pk: &str,
    cid: &str,
) -> Result<String, String> {
    let joined = if role == "witness" {
        loaded.member.is_some()
    } else {
        loaded.standby.is_some()
    };
    let Some(m) = &loaded.init else {
        if loaded.pk.as_deref() != Some(pk) || !joined {
            return Err(refuse(
                store,
                &format!("not an initialised {role} store (no init marker, no joined identity)"),
                true,
            ));
        }
        return Ok("legacy".into());
    };
    let field = |k: &str| m.get(k).and_then(Json::as_str).unwrap_or("?").to_string();
    if field("role") != role {
        return Err(refuse(
            store,
            &format!("store was initialised as a {}, not a {role}", field("role")),
            false,
        ));
    }
    if field("pk") != pk {
        return Err(refuse(
            store,
            &format!(
                "store belongs to witness key {}, not {}",
                short(&field("pk")),
                short(pk)
            ),
            false,
        ));
    }
    if field("constellation") != cid {
        return Err(refuse(
            store,
            &format!(
                "store belongs to constellation {}, not {cid}",
                field("constellation")
            ),
            false,
        ));
    }
    Ok(field("join"))
}

struct InitArgs {
    key: String,
    registry: String,
    cid: String,
    store: String,
    standby: bool,
    adopt: bool,
    wait: bool,
    stamps: bool,
}

/// `init-store`: see the module documentation. A new store is built under `<store>.init-tmp` and
/// renamed into place once complete, so the store path either does not exist or holds a finished
/// store: a crash cannot leave a half-created file (redb cannot reopen one) that neither `run` nor a
/// retried `init-store` could use. A leftover `.init-tmp` is by construction an unfinished init and
/// is discarded. An existing store path (a store from before markers, or an interrupted older init)
/// is completed in place.
fn init_store(a: InitArgs) -> Result<(), String> {
    let kp = load_key(&a.key)?;
    let reg = load_registry(&a.registry)?;
    let cid = a.cid.clone();
    if !reg.contains(&cid) {
        return Err(format!("constellation {cid} is not in {}", a.registry));
    }
    let role = if a.standby { "standby" } else { "witness" };
    let join = if a.standby {
        if a.wait {
            "wait"
        } else {
            "genesis"
        }
    } else if a.adopt {
        "adopt"
    } else {
        "genesis"
    };
    let pk = kp.pk.clone();
    let existed = std::fs::symlink_metadata(&a.store).is_ok();
    #[cfg(feature = "failpoints")]
    let in_place = sigil_witness::failpoint::mutant("init_in_place"); // the old order: build the store where it stays
    #[cfg(not(feature = "failpoints"))]
    let in_place = false;
    let work = if existed || in_place {
        a.store.clone()
    } else {
        format!("{}.init-tmp", a.store)
    };
    if !existed && !in_place {
        let _ = std::fs::remove_file(&work);
    }
    let done = init_store_at(&a, &work, kp, reg, role, join, &pk);
    if in_place {
        done?;
    } else if !existed {
        if let Err(e) = done {
            let _ = std::fs::remove_file(&work);
            return Err(e);
        }
        sigil_witness::failpoint!("init:store_built");
        std::fs::rename(&work, &a.store).map_err(|e| format!("{}: {e}", a.store))?;
        sigil_witness::failpoint!("init:renamed");
        // Make the rename durable: a directory's entries are flushed through the directory itself.
        sigil_witness::sync_parent_dir(&a.store);
        sigil_witness::failpoint!("init:dir_synced");
    } else {
        done?;
    }
    println!(
        "{}",
        obj([
            ("store", Json::str(&a.store)),
            ("role", Json::str(role)),
            ("pk", Json::str(&pk)),
            ("constellation", Json::str(&cid)),
            ("join", Json::str(join)),
            ("created", Json::Bool(!existed)),
        ])
        .canonical_string()
    );
    Ok(())
}

/// Initialise (or verify) the store file at `work`; the marker is written last.
fn init_store_at(
    a: &InitArgs,
    work: &str,
    kp: KeyPair,
    reg: sigil_witness::charter::Registry,
    role: &str,
    join: &str,
    pk: &str,
) -> Result<(), String> {
    let cid = a.cid.as_str();
    let (store, loaded) = Store::open(work)?;
    if loaded.init.is_some() {
        let have = check_marker(&a.store, role, &loaded, pk, cid)?;
        store.close();
        if have != join {
            return Err(refuse(
                &a.store,
                &format!("store was initialised to join by {have:?}, not {join:?}"),
                false,
            ));
        }
        return Ok(());
    }
    if loaded.pk.as_deref().is_some_and(|p| p != pk) {
        return Err(refuse(
            &a.store,
            &format!(
                "store belongs to witness key {}, not {}",
                short(loaded.pk.as_deref().unwrap_or("")),
                short(pk)
            ),
            false,
        ));
    }
    let bound = if a.standby {
        loaded
            .standby
            .as_ref()
            .and_then(|s| s.get("constellation"))
            .and_then(Json::as_str)
            .map(str::to_string)
    } else {
        loaded.member.as_ref().map(|(c, _)| c.clone())
    };
    if let Some(c) = bound.filter(|c| c != cid) {
        return Err(refuse(
            &a.store,
            &format!("store belongs to constellation {c}, not {cid}"),
            false,
        ));
    }
    let pinned = loaded.stamp_key.clone();
    if a.standby {
        Standby::open(kp, reg, cid, store.clone(), loaded, system_clock(), a.wait)?;
    } else {
        Witness::open_with(kp, reg, cid, store.clone(), loaded, system_clock(), a.adopt)?;
        if a.stamps {
            let path = format!("{}.stamps.json", a.store);
            let exists = std::path::Path::new(&path).exists();
            let key = load_mint_checked(&path, 2048, !exists)?;
            let public = key.public_json();
            match pinned {
                Some(p) if p != public => {
                    return Err(format!(
                        "{path}: stamp key differs from the key pinned in {}",
                        a.store
                    ))
                }
                Some(_) => {}
                None => {
                    let seq = store.submit(vec![
                        ("stamp_key".into(), String::new(), public),
                        ("format".into(), String::new(), Json::Int(3)),
                    ]);
                    store.wait(seq);
                }
            }
        }
    }
    let marker = obj([
        ("role", Json::str(role)),
        ("pk", Json::str(pk)),
        ("constellation", Json::str(cid)),
        ("join", Json::str(join)),
    ]);
    let seq = store.submit(vec![("init".into(), String::new(), marker)]);
    store.wait(seq);
    store.close();
    Ok(())
}

struct RunArgs {
    key: String,
    registry: String,
    cid: String,
    store: String,
    require_existing_store: bool,
    host: String,
    port: u16,
    stamps: bool,
    init_stamps: bool,
    admin_token: Option<String>,
    stamp_token: Option<String>,
    desk_config: Option<String>,
    adopt: bool,
    rate_limit: Option<f64>,
    rate_burst: u32,
    net: Transport,
    batch: bool,
    threads: Option<usize>,
    memory: bool,
    bonds: Option<String>,
}

fn run(a: RunArgs) -> Result<(), String> {
    let (cid, host, port) = (a.cid.as_str(), a.host.as_str(), a.port);
    let net = a.net.open(host)?;
    let kp = load_key(&a.key)?;
    let reg = load_registry(&a.registry)?;
    if !reg.contains(cid) {
        return Err(format!("constellation {cid} is not in {}", a.registry));
    }
    let token = a.admin_token.as_deref().map(load_admin_token).transpose()?;
    let stamp_token = a.stamp_token.as_deref().map(load_admin_token).transpose()?;
    let desk = a.desk_config.as_deref().map(load_desk_config).transpose()?;
    if a.stamps && token.is_none() && stamp_token.is_none() {
        return Err(
            "--stamps needs an admin or stamp token: stamps are sold only through the desk".into(),
        );
    }
    let (store, loaded) = if a.memory {
        // Gates: the flag is long and says "unsafe"; it refuses a non-loopback listener and any
        // --store that already exists, so adding it to a production unit by mistake stops the
        // daemon instead of silently serving with no durable votes.
        if !ratelimit::is_loopback(host) {
            return Err("--unsafe-memory-store is for benchmarks and tests only and listens on loopback only".into());
        }
        if std::path::Path::new(&a.store).exists() {
            return Err(format!("--unsafe-memory-store: {} exists; refusing to run a benchmark-only witness next to a real store", a.store));
        }
        eprintln!(
            "sigil-witness: WARNING --unsafe-memory-store: state is not durable (benchmarks only)"
        );
        (Store::memory(), Default::default())
    } else {
        // A run never creates or re-creates a store: `init-store` did, once.
        no_store_unless_exists(&a.store, "witness")?;
        let (store, loaded) = Store::open(&a.store)?;
        let join = check_marker(&a.store, "witness", &loaded, &kp.pk, cid)?;
        if loaded.member.is_none() && join != "adopt" {
            return Err(refuse(
                &a.store,
                "the store has no joined membership although it was not initialised for ADOPT",
                true,
            ));
        }
        (store, loaded)
    };
    let pinned_stamp_key = loaded.stamp_key.clone();
    let existing_store = true; // a run never creates a store: init-store did
    let redeemed_stamps = !loaded.stamps.is_empty();
    // `run` never joins: init-store did (or recorded that this witness waits for ADOPT).
    let _ = (a.adopt, a.require_existing_store);
    // The memory store has no `init-store` marker, so it joins version 0 of the constellation given on
    // the command line itself (it is gone at exit); every durable store waits for ADOPT only if init-store said so.
    let mut w = Witness::open_with(
        kp,
        reg,
        cid,
        store.clone(),
        loaded,
        system_clock(),
        !a.memory,
    )?;
    if a.stamps {
        // Redeemed serials come back from the witness store.
        let path = format!("{}.stamps.json", a.store);
        let exists = std::path::Path::new(&path).exists();
        if !exists && pinned_stamp_key.is_none() && redeemed_stamps {
            return Err(format!(
                "{path}: redeemed stamps exist in {}; restore the original stamp key",
                a.store
            ));
        }
        if !exists && (pinned_stamp_key.is_some() || (existing_store && !a.init_stamps)) {
            return Err(format!("{path}: missing stamp key for an existing store; restore the original key \
                (use --init-stamps only to enable stamps for the first time, or `init-store --stamps` for a new witness)"));
        }
        let key = load_mint_checked(&path, 2048, !exists && pinned_stamp_key.is_none())?;
        let public = key.public_json();
        if let Some(pinned) = pinned_stamp_key {
            if pinned != public {
                return Err(format!(
                    "{path}: stamp key differs from the key pinned in {}",
                    a.store
                ));
            }
        } else {
            let seq = store.submit(vec![
                ("stamp_key".into(), String::new(), public),
                ("format".into(), String::new(), Json::Int(3)),
            ]);
            store.wait(seq);
        }
        w = w.with_stamps(key);
    }
    if let Some(d) = desk {
        w = w.with_desk(d);
    }
    w.batch_verify = a.batch;
    let w = Arc::new(w);
    // Admission control (docs/WIRE.md): on by default unless we only listen on loopback.
    let rate = a.rate_limit.unwrap_or(if ratelimit::is_loopback(host) {
        0.0
    } else {
        ratelimit::DEFAULT_RATE
    });
    let proxies = ratelimit::TrustedProxies::new(&a.net.trusted_proxy)?;
    let limiter = if rate > 0.0 {
        Some(Arc::new(
            ratelimit::RateLimiter::new(rate, a.rate_burst)?.with_proxies(proxies.clone()),
        ))
    } else {
        None
    };
    let per_client = limiter
        .is_some()
        .then_some(ratelimit::MAX_CLIENT_CONNECTIONS);

    let mut rt = tokio::runtime::Builder::new_multi_thread();
    if let Some(n) = a.threads {
        rt.worker_threads(n.max(1));
    }
    let rt = rt.enable_all().build().map_err(|e| e.to_string())?;
    rt.block_on(async {
        let listener = tokio::net::TcpListener::bind((host, port))
            .await
            .map_err(|e| format!("{host}:{port}: {e}"))?;
        let addr = listener.local_addr().map_err(|e| e.to_string())?;
        let scheme = if net.tls.is_some() { "https" } else { "http" };
        let (wait, _signals) = shutdown_fanout();
        match (w.cid(), w.version()) {
            (Some(c), Some(v)) => {
                println!(
                    "witness {} of {} v{} listening on {scheme}://{}:{}",
                    short(&w.pk),
                    short(&c),
                    v,
                    addr.ip(),
                    addr.port()
                )
            }
            _ => println!(
                "witness {} awaiting ADOPT into {} listening on {scheme}://{}:{}",
                short(&w.pk),
                short(cid),
                addr.ip(),
                addr.port()
            ),
        }
        let _ = std::io::stdout().flush();
        let public = server::router_with_bonds(
            w.clone(),
            token.clone(),
            stamp_token.clone(),
            limiter,
            a.bonds.clone(),
        );
        let (public, admin) = match net.admin {
            Some(l) => {
                let admin = server::router_with_tokens(w.clone(), token, stamp_token, None);
                (
                    server::gate_operator_calls(
                        public,
                        server::Listener::Public,
                        &server::ADMIN_METHODS,
                    ),
                    Some((
                        l,
                        server::gate_operator_calls(
                            admin,
                            server::Listener::Admin,
                            &server::ADMIN_METHODS,
                        ),
                    )),
                )
            }
            None => (public, None),
        };
        serve_all(
            listener, public, admin, per_client, net.tls, proxies, scheme, wait,
        )
        .await
    })?;
    drop(rt);
    store.close(); // flush every queued write before exiting
    println!("stopped");
    Ok(())
}

struct StandbyArgs {
    key: String,
    registry: String,
    cid: String,
    store: String,
    require_existing_store: bool,
    host: String,
    port: u16,
    admin_token: Option<String>,
    wait: bool,
    members: Vec<String>,
    ca_file: Option<String>,
    probe_every: Option<f64>,
    rate_limit: Option<f64>,
    rate_burst: u32,
    net: Transport,
}

fn standby(a: StandbyArgs) -> Result<(), String> {
    let net = a.net.open(&a.host)?;
    probe_url::validate_probe_urls(&a.members).map_err(|e| format!("--members: {e}"))?;
    let (cid, host, port) = (a.cid.as_str(), a.host.as_str(), a.port);
    let kp = load_key(&a.key)?;
    let reg = load_registry(&a.registry)?;
    if !reg.contains(cid) {
        return Err(format!("constellation {cid} is not in {}", a.registry));
    }
    let token = a.admin_token.as_deref().map(load_admin_token).transpose()?;
    no_store_unless_exists(&a.store, "standby")?;
    let (store, loaded) = Store::open(&a.store)?;
    check_marker(&a.store, "standby", &loaded, &kp.pk, cid)?;
    let _ = (a.wait, a.require_existing_store);
    let m = Arc::new(Standby::open(
        kp,
        reg,
        cid,
        store.clone(),
        loaded,
        system_clock(),
        true,
    )?);
    if let Some(ca) = &a.ca_file {
        m.set_probe_ca_file(ca)?;
    }
    let rate = a.rate_limit.unwrap_or(if ratelimit::is_loopback(host) {
        0.0
    } else {
        ratelimit::DEFAULT_RATE
    });
    let proxies = ratelimit::TrustedProxies::new(&a.net.trusted_proxy)?;
    let limiter = if rate > 0.0 {
        Some(Arc::new(
            ratelimit::RateLimiter::new(rate, a.rate_burst)?.with_proxies(proxies.clone()),
        ))
    } else {
        None
    };
    let per_client = limiter
        .is_some()
        .then_some(ratelimit::MAX_CLIENT_CONNECTIONS);
    // The prober: challenge every member for a heartbeat every `probe_every` seconds.
    let stop = Arc::new(std::sync::atomic::AtomicBool::new(false));
    if let (Some(every), false) = (a.probe_every.filter(|e| *e > 0.0), a.members.is_empty()) {
        let (m, urls, stop) = (m.clone(), a.members.clone(), stop.clone());
        std::thread::spawn(move || {
            let tick = std::time::Duration::from_secs_f64(every);
            while !stop.load(std::sync::atomic::Ordering::SeqCst) {
                std::thread::sleep(tick);
                m.probe(&urls);
            }
        });
    }
    let rt = tokio::runtime::Builder::new_multi_thread()
        .enable_all()
        .build()
        .map_err(|e| e.to_string())?;
    rt.block_on(async {
        let listener = tokio::net::TcpListener::bind((host, port))
            .await
            .map_err(|e| format!("{host}:{port}: {e}"))?;
        let addr = listener.local_addr().map_err(|e| e.to_string())?;
        let where_ = match m.member() {
            Some((c, v)) => format!("{} v{v}", short(&c)),
            None => format!("(awaiting STANDBY into {})", short(cid)),
        };
        let scheme = if net.tls.is_some() { "https" } else { "http" };
        let (wait, _signals) = shutdown_fanout();
        println!(
            "standby {} for {} listening on {scheme}://{}:{}",
            short(&m.pk),
            where_,
            addr.ip(),
            addr.port()
        );
        let _ = std::io::stdout().flush();
        let public = server::standby_router(m.clone(), token.clone(), limiter, a.members.clone());
        let (public, admin) = match net.admin {
            Some(l) => {
                let admin = server::standby_router(m.clone(), token, None, a.members.clone());
                (
                    server::gate_operator_calls(
                        public,
                        server::Listener::Public,
                        &server::STANDBY_ADMIN_METHODS,
                    ),
                    Some((
                        l,
                        server::gate_operator_calls(
                            admin,
                            server::Listener::Admin,
                            &server::STANDBY_ADMIN_METHODS,
                        ),
                    )),
                )
            }
            None => (public, None),
        };
        serve_all(
            listener, public, admin, per_client, net.tls, proxies, scheme, wait,
        )
        .await
    })?;
    stop.store(true, std::sync::atomic::Ordering::SeqCst);
    drop(rt);
    store.close();
    println!("stopped");
    Ok(())
}

/// A `--rate-limit`: a finite number of requests per second, at least 0 (0 means no limit). A
/// negative or non-finite value is refused, so a typo cannot silently turn admission control off.
fn parse_rate(v: &str) -> Result<f64, String> {
    match v.trim().parse::<f64>() {
        Ok(r) if r.is_finite() && r >= 0.0 => Ok(r),
        _ => Err(format!(
            "must be a finite number >= 0 (0 disables the limit), not {v:?}"
        )),
    }
}
