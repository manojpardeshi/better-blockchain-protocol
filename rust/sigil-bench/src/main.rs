//! Benchmarks for the Rust witness. Every subcommand prints one JSON object on stdout.
//!
//! ```text
//! sigil-bench inproc --n 20000 --threads 1 --store memory|redb [--dir D]
//! sigil-bench seal   --sizes 4,7,10,31,100 --iters 2000
//! sigil-bench http   --url http://127.0.0.1:7000 --n 20000 --concurrency 16 [--new-conn]
//! sigil-bench http   --url https://127.0.0.1:7000 --tls-ca ca.pem --tls-name localhost ...   (TLS)
//! sigil-bench http   --url ... --bodies FILE [--path /v0/spend] --n 5000   (any request bodies, any outcome)
//! sigil-bench fsync  --dir D --iters 200
//! ```
//!
//! Requests are pre-generated (owner signing is the client's cost, not the witness's), so the
//! timed loop measures only what a witness does: parse, check the lock (one Ed25519
//! verification), update the record, persist, sign the vote (one Ed25519 signature).

use std::collections::HashSet;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::TcpStream;
use std::sync::atomic::AtomicU64;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;
use std::time::{Duration, Instant};

use clap::{Parser, Subcommand};
use rustls::pki_types::ServerName;
use rustls::{ClientConnection, StreamOwned};
use sigil_witness::charter::{quorum, Registry};
use sigil_witness::crypto::KeyPair;
use sigil_witness::json::{obj, parse, Json};
use sigil_witness::proofs::{proves_dead, verify_seal};
use sigil_witness::store::Store;
use sigil_witness::testkit::{genesis, seal_from_votes, spend_request, vote};
use sigil_witness::witness::{system_clock, Witness};

#[derive(Parser)]
struct Cli {
    #[command(subcommand)]
    cmd: Cmd,
}

#[derive(Subcommand)]
enum Cmd {
    /// Votes per second of an in-process witness.
    Inproc {
        #[arg(long, default_value_t = 20000)]
        n: usize,
        #[arg(long, default_value_t = 1)]
        threads: usize,
        #[arg(long, default_value = "memory")]
        store: String,
        #[arg(long, default_value = "/tmp")]
        dir: String,
    },
    /// Seal and death-proof verification, single vs batch Ed25519.
    Seal {
        #[arg(long, default_value = "4,7,10,31,100")]
        sizes: String,
        #[arg(long, default_value_t = 2000)]
        iters: usize,
    },
    /// HTTP load generator against any v0 witness (Rust or Python).
    Http {
        #[arg(long)]
        url: String,
        #[arg(long, default_value_t = 10000)]
        n: usize,
        #[arg(long, default_value_t = 16)]
        concurrency: usize,
        /// Open a new TCP connection per request (what Python's urllib client does).
        #[arg(long)]
        new_conn: bool,
        /// Request-generation threads.
        #[arg(long, default_value_t = 4)]
        gen_threads: usize,
        /// A file of request bodies, one per line, sent verbatim (cycled to `--n` requests). Any
        /// response counts as a completed request and is tallied by HTTP status; nothing is
        /// generated or validated (`bench` is `http_load` instead of `http_spend`).
        #[arg(long)]
        bodies: Option<String>,
        /// Request path (with `--bodies`).
        #[arg(long, default_value = "/v0/spend")]
        path: String,
        /// PEM CA bundle that signs the server's certificate: required for an `https://` URL.
        #[arg(long)]
        tls_ca: Option<String>,
        /// The name the certificate is checked against.
        #[arg(long, default_value = "localhost")]
        tls_name: String,
    },
    /// Cost of the primitives a vote is made of.
    Micro {
        #[arg(long, default_value_t = 20000)]
        iters: usize,
        /// A stamp key file `{n, e, d}` (hex): adds the stamp rows (verify, reject, blind-sign).
        #[arg(long)]
        stamp_key: Option<String>,
    },
    /// Raw fsync latency of the disk under `dir`.
    Fsync {
        #[arg(long, default_value = "/tmp")]
        dir: String,
        #[arg(long, default_value_t = 200)]
        iters: usize,
    },
}

fn now() -> i128 {
    std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_secs() as i128
}

fn pct(sorted: &[f64], p: f64) -> f64 {
    if sorted.is_empty() {
        return 0.0;
    }
    sorted[((sorted.len() as f64 - 1.0) * p).round() as usize]
}

fn requests(cid: &str, n: usize, threads: usize, tag: &str) -> Vec<Json> {
    let owner = Arc::new(KeyPair::from_py_seed(b"bench-owner"));
    let per = n.div_ceil(threads.max(1));
    let handles: Vec<_> = (0..threads.max(1))
        .map(|t| {
            let (owner, cid, tag) = (owner.clone(), cid.to_string(), tag.to_string());
            std::thread::spawn(move || {
                (t * per..((t + 1) * per).min(n))
                    .map(|i| {
                        spend_request(
                            &owner,
                            &cid,
                            &format!("{tag}-{i:08}"),
                            0,
                            now() + 86400,
                            "bench",
                        )
                        .0
                    })
                    .collect::<Vec<_>>()
            })
        })
        .collect();
    handles
        .into_iter()
        .flat_map(|h| h.join().unwrap())
        .collect()
}

fn main() {
    match Cli::parse().cmd {
        Cmd::Inproc {
            n,
            threads,
            store,
            dir,
        } => inproc(n, threads, &store, &dir),
        Cmd::Seal { sizes, iters } => seal(&sizes, iters),
        Cmd::Http {
            url,
            n,
            concurrency,
            new_conn,
            gen_threads,
            bodies,
            path,
            tls_ca,
            tls_name,
        } => http(
            &Target::new(&url, tls_ca.as_deref(), &tls_name),
            n,
            concurrency,
            new_conn,
            gen_threads,
            bodies.as_deref(),
            &path,
        ),
        Cmd::Fsync { dir, iters } => fsync(&dir, iters),
        Cmd::Micro { iters, stamp_key } => micro(iters, stamp_key.as_deref()),
    }
}

fn inproc(n: usize, threads: usize, store_kind: &str, dir: &str) {
    let keys: Vec<KeyPair> = (0..4)
        .map(|i| KeyPair::from_py_seed(format!("bench-w{i}").as_bytes()))
        .collect();
    let (cid, regj) = genesis("bench", &keys.iter().collect::<Vec<_>>());
    let reg = Registry::from_json(&regj).unwrap();
    let path = format!(
        "{dir}/sigil-bench-{}-{}.redb",
        std::process::id(),
        rand::random::<u32>()
    );
    let (store, loaded) = match store_kind {
        "memory" => (Store::memory(), Default::default()),
        "redb" => Store::open(&path).unwrap(),
        other => panic!("unknown store {other}"),
    };
    let w = Arc::new(
        Witness::open(
            KeyPair::from_py_seed(b"bench-w0"),
            reg,
            &cid,
            store.clone(),
            loaded,
            system_clock(),
        )
        .unwrap(),
    );
    // Requests arrive as JSON bytes, as over the wire: parsing is part of the witness's cost.
    let reqs: Vec<Vec<u8>> = requests(&cid, n, 4, "inproc")
        .iter()
        .map(Json::canonical)
        .collect();
    let reqs = Arc::new(reqs);
    let next = Arc::new(AtomicUsize::new(0));
    let t0 = Instant::now();
    let handles: Vec<_> = (0..threads)
        .map(|_| {
            let (w, reqs, next) = (w.clone(), reqs.clone(), next.clone());
            std::thread::spawn(move || loop {
                let i = next.fetch_add(1, Ordering::Relaxed);
                if i >= reqs.len() {
                    break;
                }
                let req = parse(&reqs[i]).unwrap();
                let (v, seq) = w.spend(&req);
                w.store.wait(seq);
                let _reply = obj([("ok", v.expect("vote"))]).canonical();
            })
        })
        .collect();
    for h in handles {
        h.join().unwrap();
    }
    let dt = t0.elapsed().as_secs_f64();
    store.close();
    let store_bytes = std::fs::metadata(&path)
        .map(|m| m.len() as i128)
        .unwrap_or(0);
    let _ = std::fs::remove_file(&path);
    println!(
        "{}",
        obj([
            ("bench", "rust_inproc".into()),
            ("store_bytes", Json::Int(store_bytes)),
            ("store", Json::str(store_kind)),
            ("threads", Json::Int(threads as i128)),
            ("n", Json::Int(n as i128)),
            ("seconds", Json::Float(dt)),
            ("votes_per_s", Json::Float(n as f64 / dt)),
            ("us_per_vote", Json::Float(dt * 1e6 / n as f64)),
        ])
        .canonical_string()
    );
}

fn seal(sizes: &str, iters: usize) {
    let mut rows = Vec::new();
    for n in sizes.split(',').map(|s| s.trim().parse::<usize>().unwrap()) {
        let keys: Vec<KeyPair> = (0..n)
            .map(|i| KeyPair::from_py_seed(format!("seal-{n}-{i}").as_bytes()))
            .collect();
        let (cid, regj) = genesis("sealbench", &keys.iter().collect::<Vec<_>>());
        let reg = Registry::from_json(&regj).unwrap();
        let q = quorum(n);
        let lock = obj([("op", "sig".into()), ("pk", Json::str(&keys[0].pk))]);
        let parcel = obj([
            ("home", Json::str(&cid)),
            ("lock", lock.clone()),
            ("salt", "aa".into()),
        ]);
        let sigil = sigil_witness::model::sigil_of(&Json::str(&cid), &lock, &Json::str("aa"));
        let tid = "e".repeat(64);
        let votes: Vec<Json> = keys[..q]
            .iter()
            .map(|k| vote(k, &cid, &sigil, 0, &tid, 1_700_000_000))
            .collect();
        let s = seal_from_votes(&votes);
        let header = obj([
            (
                "inputs",
                Json::Arr(vec![Json::Arr(vec![Json::str(&sigil), Json::Int(0)])]),
            ),
            ("body", Json::str("b".repeat(64))),
        ]);
        let target = sigil_witness::model::transition_id(&header);
        let proof = obj([
            ("kind", "seal".into()),
            ("sigil", Json::str(&sigil)),
            ("gen", Json::Int(0)),
            ("parcel", parcel),
            ("seal", s.clone()),
        ]);
        let none = HashSet::new();
        let mut row = vec![
            ("witnesses", Json::Int(n as i128)),
            ("quorum", Json::Int(q as i128)),
        ];
        for batch in [false, true] {
            assert!(verify_seal(&s, &reg, &none, batch));
            assert!(proves_dead(&header, &target, &proof, &reg, batch));
            let it = (iters * 10 / n.max(1)).max(20);
            let t0 = Instant::now();
            for _ in 0..it {
                assert!(verify_seal(&s, &reg, &none, batch));
            }
            let us = t0.elapsed().as_secs_f64() * 1e6 / it as f64;
            let t0 = Instant::now();
            for _ in 0..it {
                assert!(proves_dead(&header, &target, &proof, &reg, batch));
            }
            let us_dead = t0.elapsed().as_secs_f64() * 1e6 / it as f64;
            row.push((
                if batch {
                    "seal_us_batch"
                } else {
                    "seal_us_single"
                },
                Json::Float(us),
            ));
            row.push((
                if batch {
                    "death_proof_us_batch"
                } else {
                    "death_proof_us_single"
                },
                Json::Float(us_dead),
            ));
        }
        rows.push(Json::Obj(
            row.into_iter().map(|(k, v)| (k.to_string(), v)).collect(),
        ));
    }
    println!(
        "{}",
        obj([("bench", "rust_seal".into()), ("rows", Json::Arr(rows))]).canonical_string()
    );
}

/// Where to send requests: plain TCP, or TLS with a CA and the name the certificate must carry.
#[derive(Clone)]
struct Target {
    addr: String,
    tls: Option<(Arc<rustls::ClientConfig>, ServerName<'static>)>,
}

impl Target {
    fn new(url: &str, ca: Option<&str>, name: &str) -> Target {
        let tls = url.starts_with("https://");
        let addr = url
            .trim_start_matches("https://")
            .trim_start_matches("http://")
            .trim_end_matches('/')
            .to_string();
        if !tls {
            return Target { addr, tls: None };
        }
        let cfg =
            sigil_witness::client::tls_config(Some(ca.expect("an https:// URL needs --tls-ca")))
                .expect("TLS client configuration");
        let name = ServerName::try_from(name.to_string()).expect("--tls-name");
        Target {
            addr,
            tls: Some((cfg, name)),
        }
    }
}

/// A socket that counts the bytes it carries (for TLS, the encrypted bytes on the wire).
struct Counted {
    inner: TcpStream,
    out: Arc<AtomicU64>,
    inn: Arc<AtomicU64>,
}

impl Read for Counted {
    fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
        let n = self.inner.read(buf)?;
        self.inn.fetch_add(n as u64, Ordering::Relaxed);
        Ok(n)
    }
}

impl Write for Counted {
    fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
        let n = self.inner.write(buf)?;
        self.out.fetch_add(n as u64, Ordering::Relaxed);
        Ok(n)
    }
    fn flush(&mut self) -> std::io::Result<()> {
        self.inner.flush()
    }
}

trait Rw: Read + Write {}
impl<T: Read + Write> Rw for T {}

/// A minimal blocking HTTP/1.1 client that reuses connections when the server allows it.
struct Conn {
    target: Target,
    stream: Option<BufReader<Box<dyn Rw>>>,
    out: Arc<AtomicU64>,
    inn: Arc<AtomicU64>,
}

impl Conn {
    fn new(target: Target, out: Arc<AtomicU64>, inn: Arc<AtomicU64>) -> Conn {
        Conn {
            target,
            stream: None,
            out,
            inn,
        }
    }

    fn connect(&mut self) -> std::io::Result<()> {
        let s = TcpStream::connect(&self.target.addr)?;
        s.set_nodelay(true)?;
        s.set_read_timeout(Some(Duration::from_secs(30)))?;
        let counted = Counted {
            inner: s,
            out: self.out.clone(),
            inn: self.inn.clone(),
        };
        let boxed: Box<dyn Rw> = match &self.target.tls {
            None => Box::new(counted),
            Some((cfg, name)) => {
                let c = ClientConnection::new(cfg.clone(), name.clone())
                    .map_err(std::io::Error::other)?;
                Box::new(StreamOwned::new(c, counted))
            }
        };
        self.stream = Some(BufReader::new(boxed));
        Ok(())
    }

    fn post(&mut self, path: &str, body: &[u8], new_conn: bool) -> std::io::Result<(u16, Vec<u8>)> {
        self.send("POST", path, body, new_conn)
    }

    fn send(
        &mut self,
        method: &str,
        path: &str,
        body: &[u8],
        new_conn: bool,
    ) -> std::io::Result<(u16, Vec<u8>)> {
        if new_conn || self.stream.is_none() {
            self.connect()?;
        }
        let r = self.stream.as_mut().unwrap();
        let head = format!(
            "{method} {path} HTTP/1.1\r\nHost: {}\r\nContent-Type: application/json\r\nContent-Length: {}\r\n{}\r\n",
            self.target.addr,
            body.len(),
            if new_conn { "Connection: close\r\n" } else { "" }
        );
        // One write for head and body: two small writes per request would interact with
        // delayed ACKs on a reused connection.
        let mut msg = head.into_bytes();
        msg.extend_from_slice(body);
        r.get_mut().write_all(&msg)?;
        r.get_mut().flush()?;
        let mut line = String::new();
        r.read_line(&mut line)?;
        let code: u16 = line
            .split_whitespace()
            .nth(1)
            .and_then(|c| c.parse().ok())
            .unwrap_or(0);
        let mut keep = line.starts_with("HTTP/1.1");
        let mut len = None;
        loop {
            let mut h = String::new();
            r.read_line(&mut h)?;
            let h = h.trim_end();
            if h.is_empty() {
                break;
            }
            let lower = h.to_ascii_lowercase();
            if let Some(v) = lower.strip_prefix("content-length:") {
                len = v.trim().parse::<usize>().ok();
            } else if lower.starts_with("connection:") && lower.contains("close") {
                keep = false;
            }
        }
        let mut out = Vec::new();
        match len {
            Some(n) => {
                out.resize(n, 0);
                r.read_exact(&mut out)?;
            }
            None => {
                // No length: the body runs to the end of the connection. A TLS peer that closes
                // without a close_notify still delivered the whole body.
                let _ = r.read_to_end(&mut out);
                keep = false;
            }
        }
        if !keep || new_conn {
            self.stream = None;
        }
        Ok((code, out))
    }
}

/// Check the response without doing signature verification in the timed load loop.
/// The benchmark measures witness throughput, so client-side verification would
/// add another Ed25519 operation to every request.
fn valid_spend_response(body: &[u8], cid: &str, sigil: &str, tid: &str) -> bool {
    let Ok(reply) = parse(body) else {
        return false;
    };
    if reply.get("error").is_some() {
        return false;
    }
    let Some(v) = reply.get("ok") else {
        return false;
    };
    v.get("constellation").and_then(Json::as_str) == Some(cid)
        && v.get("sigil").and_then(Json::as_str) == Some(sigil)
        && v.get("tid").and_then(Json::as_str) == Some(tid)
        && v.get("gen").and_then(Json::as_int) == Some(0)
        && v.get("version")
            .and_then(Json::as_int)
            .is_some_and(|n| n >= 0)
        && v.get("time").and_then(Json::as_int).is_some()
        && v.get("witness")
            .and_then(Json::as_str)
            .is_some_and(|s| !s.is_empty())
        && v.get("sig")
            .and_then(Json::as_str)
            .is_some_and(|s| !s.is_empty())
}

fn percentiles(lat: &mut [f64]) -> Vec<(&'static str, Json)> {
    lat.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let mean = if lat.is_empty() {
        0.0
    } else {
        lat.iter().sum::<f64>() / lat.len() as f64
    };
    vec![
        ("p50_ms", Json::Float(pct(lat, 0.5))),
        ("p90_ms", Json::Float(pct(lat, 0.9))),
        ("p99_ms", Json::Float(pct(lat, 0.99))),
        ("max_ms", Json::Float(lat.last().copied().unwrap_or(0.0))),
        ("mean_ms", Json::Float(mean)),
    ]
}

fn http(
    target: &Target,
    n: usize,
    concurrency: usize,
    new_conn: bool,
    gen_threads: usize,
    bodies_file: Option<&str>,
    path: &str,
) {
    let tls = target.tls.is_some();
    let (out_bytes, in_bytes) = (Arc::new(AtomicU64::new(0)), Arc::new(AtomicU64::new(0)));
    if let Some(file) = bodies_file {
        return http_load(
            target,
            n,
            concurrency,
            new_conn,
            file,
            path,
            &out_bytes,
            &in_bytes,
        );
    }
    let cid = {
        let mut c = Conn::new(
            target.clone(),
            Arc::new(AtomicU64::new(0)),
            Arc::new(AtomicU64::new(0)),
        );
        let (_, b) = c.send("GET", "/v0/info", b"", true).expect("GET /v0/info");
        let info = parse(&b).expect("info JSON");
        match info
            .get("ok")
            .and_then(|o| o.get("constellation"))
            .and_then(Json::as_str)
        {
            Some(cid) => cid.to_string(),
            None => {
                eprintln!("sigil-bench: /v0/info of {} reports no constellation: the witness has not joined one \
                    (a store initialised with `init-store --adopt` waits for ADOPT). Start it on a joined store, \
                    or with --unsafe-memory-store and --constellation, and retry.", target.addr);
                std::process::exit(2);
            }
        }
    };
    let tag = format!("http-{}-{}", std::process::id(), rand::random::<u32>());
    let bodies: Vec<(Vec<u8>, String, String)> = requests(&cid, n, gen_threads, &tag)
        .into_iter()
        .map(|r| {
            let sigil = r
                .get("sigil")
                .and_then(Json::as_str)
                .expect("request sigil")
                .to_string();
            let tid = sigil_witness::model::transition_id(r.get("header").expect("request header"));
            (obj([("request", r)]).canonical(), sigil, tid)
        })
        .collect();
    let bodies = Arc::new(bodies);
    let next = Arc::new(AtomicUsize::new(0));
    let t0 = Instant::now();
    let handles: Vec<_> = (0..concurrency)
        .map(|_| {
            let (bodies, next, cid, target) =
                (bodies.clone(), next.clone(), cid.clone(), target.clone());
            let (o, i) = (out_bytes.clone(), in_bytes.clone());
            std::thread::spawn(move || {
                let mut c = Conn::new(target, o, i);
                let mut lat = Vec::new();
                let mut errors = 0usize;
                loop {
                    let i = next.fetch_add(1, Ordering::Relaxed);
                    if i >= bodies.len() {
                        break;
                    }
                    let t = Instant::now();
                    match c.post("/v0/spend", &bodies[i].0, new_conn) {
                        Ok((200, body))
                            if valid_spend_response(&body, &cid, &bodies[i].1, &bodies[i].2) =>
                        {
                            lat.push(t.elapsed().as_secs_f64() * 1e3);
                        }
                        Ok((200, body)) => {
                            errors += 1;
                            if errors < 3 {
                                eprintln!(
                                    "HTTP 200 without matching vote: {}",
                                    String::from_utf8_lossy(&body)
                                );
                            }
                        }
                        Ok((code, body)) => {
                            errors += 1;
                            if errors < 3 {
                                eprintln!("HTTP {code}: {}", String::from_utf8_lossy(&body));
                            }
                        }
                        Err(e) => {
                            errors += 1;
                            c.stream = None;
                            if errors < 3 {
                                eprintln!("io error: {e}");
                            }
                        }
                    }
                }
                (lat, errors)
            })
        })
        .collect();
    let mut lat = Vec::new();
    let mut errors = 0;
    for h in handles {
        let (l, e) = h.join().unwrap();
        lat.extend(l);
        errors += e;
    }
    let dt = t0.elapsed().as_secs_f64();
    let ok = lat.len();
    let mut row = vec![
        ("bench", "http_spend".into()),
        ("url", Json::str(&target.addr)),
        ("tls", Json::Bool(tls)),
        ("n", Json::Int(n as i128)),
        ("ok", Json::Int(ok as i128)),
        ("errors", Json::Int(errors as i128)),
        ("concurrency", Json::Int(concurrency as i128)),
        ("new_conn", Json::Bool(new_conn)),
        ("seconds", Json::Float(dt)),
        ("votes_per_s", Json::Float(ok as f64 / dt)),
        (
            "bytes_out_per_request",
            Json::Float(out_bytes.load(Ordering::Relaxed) as f64 / n as f64),
        ),
        (
            "bytes_in_per_request",
            Json::Float(in_bytes.load(Ordering::Relaxed) as f64 / n as f64),
        ),
    ];
    row.extend(percentiles(&mut lat));
    println!(
        "{}",
        Json::Obj(row.into_iter().map(|(k, v)| (k.to_string(), v)).collect()).canonical_string()
    );
}

/// Send recorded request bodies as they are and tally what comes back, whatever it is.
#[allow(clippy::too_many_arguments)]
fn http_load(
    target: &Target,
    n: usize,
    concurrency: usize,
    new_conn: bool,
    file: &str,
    path: &str,
    out_bytes: &Arc<AtomicU64>,
    in_bytes: &Arc<AtomicU64>,
) {
    let text = std::fs::read(file).unwrap_or_else(|e| panic!("{file}: {e}"));
    let bodies: Arc<Vec<Vec<u8>>> = Arc::new(
        text.split(|b| *b == b'\n')
            .filter(|l| !l.is_empty())
            .map(<[u8]>::to_vec)
            .collect(),
    );
    assert!(!bodies.is_empty(), "{file}: no request bodies");
    let next = Arc::new(AtomicUsize::new(0));
    let t0 = Instant::now();
    let handles: Vec<_> = (0..concurrency)
        .map(|_| {
            let (bodies, next, target, path) = (
                bodies.clone(),
                next.clone(),
                target.clone(),
                path.to_string(),
            );
            let (o, i) = (out_bytes.clone(), in_bytes.clone());
            std::thread::spawn(move || {
                let mut c = Conn::new(target, o, i);
                let mut lat = Vec::new();
                let mut statuses: std::collections::BTreeMap<u16, usize> = Default::default();
                let mut io_errors = 0usize;
                loop {
                    let i = next.fetch_add(1, Ordering::Relaxed);
                    if i >= n {
                        break;
                    }
                    let t = Instant::now();
                    match c.post(&path, &bodies[i % bodies.len()], new_conn) {
                        Ok((code, _)) => {
                            lat.push(t.elapsed().as_secs_f64() * 1e3);
                            *statuses.entry(code).or_default() += 1;
                        }
                        Err(_) => {
                            io_errors += 1;
                            c.stream = None;
                        }
                    }
                }
                (lat, statuses, io_errors)
            })
        })
        .collect();
    let mut lat = Vec::new();
    let mut statuses: std::collections::BTreeMap<u16, usize> = Default::default();
    let mut io_errors = 0;
    for h in handles {
        let (l, s, e) = h.join().unwrap();
        lat.extend(l);
        io_errors += e;
        for (k, v) in s {
            *statuses.entry(k).or_default() += v;
        }
    }
    let dt = t0.elapsed().as_secs_f64();
    let done = lat.len();
    let mut row = vec![
        ("bench", "http_load".into()),
        ("url", Json::str(&target.addr)),
        ("tls", Json::Bool(target.tls.is_some())),
        ("path", Json::str(path)),
        ("n", Json::Int(n as i128)),
        ("completed", Json::Int(done as i128)),
        ("io_errors", Json::Int(io_errors as i128)),
        ("concurrency", Json::Int(concurrency as i128)),
        ("new_conn", Json::Bool(new_conn)),
        ("seconds", Json::Float(dt)),
        ("requests_per_s", Json::Float(done as f64 / dt)),
        (
            "bytes_out_per_request",
            Json::Float(out_bytes.load(Ordering::Relaxed) as f64 / n as f64),
        ),
        (
            "bytes_in_per_request",
            Json::Float(in_bytes.load(Ordering::Relaxed) as f64 / n as f64),
        ),
        (
            "statuses",
            Json::Obj(
                statuses
                    .into_iter()
                    .map(|(k, v)| (k.to_string(), Json::Int(v as i128)))
                    .collect(),
            ),
        ),
    ];
    row.extend(percentiles(&mut lat));
    println!(
        "{}",
        Json::Obj(row.into_iter().map(|(k, v)| (k.to_string(), v)).collect()).canonical_string()
    );
}

fn fsync(dir: &str, iters: usize) {
    let path = format!("{dir}/sigil-fsync-{}", std::process::id());
    let mut f = std::fs::OpenOptions::new()
        .create(true)
        .write(true)
        .truncate(true)
        .open(&path)
        .unwrap();
    let mut lat = Vec::new();
    for i in 0..iters {
        f.write_all(&[i as u8; 512]).unwrap();
        let t = Instant::now();
        f.sync_data().unwrap();
        lat.push(t.elapsed().as_secs_f64() * 1e3);
    }
    let _ = std::fs::remove_file(&path);
    lat.sort_by(|a, b| a.partial_cmp(b).unwrap());
    println!(
        "{}",
        obj([
            ("bench", "fsync".into()),
            ("dir", Json::str(dir)),
            ("p50_ms", Json::Float(pct(&lat, 0.5))),
            ("p99_ms", Json::Float(pct(&lat, 0.99))),
        ])
        .canonical_string()
    );
}

fn time_us(iters: usize, mut f: impl FnMut()) -> Json {
    let t0 = Instant::now();
    for _ in 0..iters {
        f();
    }
    Json::Float(t0.elapsed().as_secs_f64() * 1e6 / iters as f64)
}

fn micro(iters: usize, stamp_key: Option<&str>) {
    use sigil_witness::crypto::{decode_pk, decode_sig, signing_message, verify_message};
    let owner = KeyPair::from_py_seed(b"micro");
    let (req, sigil, tid) = spend_request(&owner, &"c".repeat(64), "aa", 0, 1 << 40, "m");
    let bytes = req.canonical();
    let msg = signing_message(
        "unlock",
        &sigil_witness::model::unlock_message(&sigil, &tid, Json::Int(1 << 40)),
    );
    let sig_hex = req
        .get("unlock")
        .unwrap()
        .get("sigs")
        .unwrap()
        .get(&owner.pk)
        .unwrap()
        .as_str()
        .unwrap()
        .to_string();
    let vk = decode_pk(&owner.pk).unwrap();
    let sig = decode_sig(&sig_hex).unwrap();
    let header = req.get("header").unwrap().clone();
    let v = vote(&owner, "c", &sigil, 0, &tid, 1);
    let payload = sigil_witness::model::vote_payload(&v).unwrap();
    let rows = obj([
        (
            "parse_request_us",
            time_us(iters, || drop(parse(&bytes).unwrap())),
        ),
        (
            "canonical_request_us",
            time_us(iters, || drop(req.canonical())),
        ),
        (
            "tid_hash_us",
            time_us(iters, || drop(sigil_witness::model::transition_id(&header))),
        ),
        (
            "decode_pk_us",
            time_us(iters, || assert!(decode_pk(&owner.pk).is_some())),
        ),
        (
            "ed25519_verify_us",
            time_us(iters, || assert!(verify_message(&vk, &msg, &sig))),
        ),
        (
            "ed25519_sign_vote_us",
            time_us(iters, || drop(owner.sign("vote", &payload))),
        ),
        (
            "lock_eval_us",
            time_us(iters, || {
                assert!(sigil_witness::locks::evaluate(
                    req.get("lock").unwrap(),
                    req.get("unlock").unwrap(),
                    &sigil,
                    &tid,
                    Some(1),
                    true
                ))
            }),
        ),
    ]);
    let mut rows = rows;
    if let (Some(path), Json::Obj(map)) = (stamp_key, &mut rows) {
        use sigil_witness::stamps::{full_domain_hash, parse_hex, StampKey};
        let key = StampKey::from_json(
            &parse(&std::fs::read(path).expect("--stamp-key file")).expect("stamp key JSON"),
        )
        .expect("stamp key");
        let serial = "0123456789abcdef0123456789abcdef";
        let blinded = full_domain_hash(&key.n, serial);
        let sig = key.sign_blinded(&blinded).unwrap();
        let good = obj([
            ("serial", Json::str(serial)),
            ("sig", Json::str(sigil_witness::stamps::to_hex(&sig))),
        ]);
        let bad = obj([
            ("serial", Json::str(serial)),
            (
                "sig",
                Json::str(sigil_witness::stamps::to_hex(&(sig + 1u32))),
            ),
        ]);
        let _ = parse_hex;
        let it = (iters / 20).max(50);
        assert!(key.verify(&good) && !key.verify(&bad));
        map.insert(
            "stamp_verify_valid_us".into(),
            time_us(iters, || assert!(key.verify(&good))),
        );
        map.insert(
            "stamp_verify_invalid_us".into(),
            time_us(iters, || assert!(!key.verify(&bad))),
        );
        map.insert(
            "stamp_fdh_us".into(),
            time_us(iters, || drop(full_domain_hash(&key.n, serial))),
        );
        map.insert(
            "stamp_sign_blinded_us".into(),
            time_us(it, || drop(key.sign_blinded(&blinded).unwrap())),
        );
    }
    println!(
        "{}",
        obj([("bench", "rust_micro".into()), ("rows", rows)]).canonical_string()
    );
}
