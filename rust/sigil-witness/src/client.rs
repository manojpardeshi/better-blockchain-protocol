//! A minimal blocking HTTP/1.1 client for the v0 wire protocol: a standby member challenging the
//! members of its version for heartbeats (SPEC §5.5). One request per connection, `http://` or
//! `https://`; for `https://` the certificate chain and host name are always verified (against
//! the system trust roots or one CA bundle, see [`tls_config`]). Nothing it reads is trusted:
//! callers verify what comes back.

use std::io::{self, ErrorKind, Read, Write};
use std::net::{SocketAddr, TcpStream, ToSocketAddrs};
use std::sync::{Arc, OnceLock};
use std::time::{Duration, Instant};

use rustls::pki_types::{CertificateDer, ServerName};
use rustls::{ClientConfig, ClientConnection, RootCertStore, StreamOwned};

use crate::json::{parse, Json};

/// The largest reply read (a heartbeat is a few hundred bytes).
pub const MAX_REPLY: usize = 64 << 10;

/// The whole exchange (connect, request, reply) must finish within this many timeouts.
pub const REPLY_DEADLINE: u32 = 4;

/// What is left of the exchange's budget, as a socket timeout (an error once it is spent).
fn left(url: &str, deadline: Instant, timeout: Duration) -> Result<Duration, String> {
    let rest = deadline.saturating_duration_since(Instant::now());
    if rest.is_zero() {
        return Err(format!("{url}: no complete reply in time"));
    }
    Ok(rest.min(timeout))
}

// DNS may return an unreachable address first. Reserve a share of the connect
// budget for every remaining address while respecting the exchange deadline.
fn connect_any(
    url: &str,
    addrs: impl IntoIterator<Item = SocketAddr>,
    deadline: Instant,
    timeout: Duration,
) -> Result<TcpStream, String> {
    connect_any_with(url, addrs, deadline, timeout, TcpStream::connect_timeout)
}

fn connect_any_with(
    url: &str,
    addrs: impl IntoIterator<Item = SocketAddr>,
    deadline: Instant,
    timeout: Duration,
    mut connect: impl FnMut(&SocketAddr, Duration) -> io::Result<TcpStream>,
) -> Result<TcpStream, String> {
    let addrs: Vec<_> = addrs.into_iter().collect();
    if addrs.is_empty() {
        return Err(format!("{url}: no address"));
    }
    let mut last_error = String::new();
    for (index, addr) in addrs.iter().enumerate() {
        let slice = left(url, deadline, timeout)? / (addrs.len() - index) as u32;
        if slice.is_zero() {
            return Err(format!("{url}: connection timed out"));
        }
        match connect(addr, slice) {
            Ok(stream) => return Ok(stream),
            Err(error) => last_error = error.to_string(),
        }
    }
    Err(format!("{url}: {last_error}"))
}

/// A verified-TLS client configuration for `https://` members: the certificate chain and the
/// host name are always checked, and there is no way to switch that off.
pub type TlsConfig = Arc<ClientConfig>;

fn provider() -> Arc<rustls::crypto::CryptoProvider> {
    #[allow(deprecated)]
    // the ring provider's own default list; the PQ-capable defaults need aws-lc
    Arc::new(rustls::crypto::ring::default_provider())
}

pub(crate) fn unix_now() -> i64 {
    std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |d| d.as_secs() as i64)
}

/// Trust roots from a CA bundle: the path of a PEM file, or PEM text itself (anything containing
/// `-----BEGIN`), as the Python clients accept it (docs/WIRE.md "Files"). Certificates that are not
/// in date are left out; a bundle with anything broken in it, or with none in date, is refused.
fn roots_from_ca(ca: &str) -> Result<RootCertStore, String> {
    let (name, data) = if ca.contains("-----BEGIN") {
        ("CA bundle", ca.as_bytes().to_vec())
    } else {
        (
            ca,
            crate::config::read_file(ca, Some(crate::config::MAX_TLS_FILE))?,
        )
    };
    let fail = |e: String| format!("{name}: {e}");
    let now = unix_now();
    let mut roots = RootCertStore::empty();
    for der in crate::config::pem_certificates(&data).map_err(fail)? {
        let broken = || fail("a CERTIFICATE block holds no certificate".into());
        let (not_before, not_after) =
            crate::config::certificate_validity(&der).ok_or_else(broken)?;
        let mut one = RootCertStore::empty();
        one.add(CertificateDer::from(der)).map_err(|_| broken())?;
        if not_before <= now && now <= not_after {
            roots.roots.append(&mut one.roots);
        }
    }
    if roots.is_empty() {
        return Err(fail("no certificate in the bundle is in date".into()));
    }
    Ok(roots)
}

/// The client configuration for probing `https://` members: TLS 1.2 or 1.3, the server's chain
/// verified against `ca_file` (a PEM bundle, which then replaces the system roots, as `--ca-file`
/// does for the Python standby) or, without it, the system trust store.
pub fn tls_config(ca_file: Option<&str>) -> Result<TlsConfig, String> {
    let roots = match ca_file {
        Some(ca) => roots_from_ca(ca)?,
        None => {
            let native = rustls_native_certs::load_native_certs();
            let mut roots = RootCertStore::empty();
            let (added, _) = roots.add_parsable_certificates(native.certs);
            if added == 0 {
                return Err("no system trust roots found for https:// members (install the CA certificates or pass a CA file)".into());
            }
            roots
        }
    };
    let config = ClientConfig::builder_with_provider(provider())
        .with_protocol_versions(&[&rustls::version::TLS13, &rustls::version::TLS12])
        .map_err(|e| e.to_string())?
        .with_root_certificates(roots)
        .with_no_client_auth();
    Ok(Arc::new(config))
}

/// The configuration `post` uses for `https://` without one given: system trust, built once.
fn default_tls() -> Result<TlsConfig, String> {
    static DEFAULT: OnceLock<Result<TlsConfig, String>> = OnceLock::new();
    DEFAULT.get_or_init(|| tls_config(None)).clone()
}

/// One connection, plain or TLS; every read and write is bounded through the socket's timeouts.
enum Conn {
    Plain(TcpStream),
    Tls(Box<StreamOwned<ClientConnection, TcpStream>>),
}

impl Conn {
    fn sock(&self) -> &TcpStream {
        match self {
            Conn::Plain(s) => s,
            Conn::Tls(s) => &s.sock,
        }
    }
}

impl Read for Conn {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        match self {
            Conn::Plain(s) => s.read(buf),
            // A member that closes without a close_notify (Connection: close) ends the reply; a
            // truncated body is caught by the Content-Length and JSON checks, not trusted here.
            Conn::Tls(s) => match s.read(buf) {
                Err(e) if e.kind() == ErrorKind::UnexpectedEof => Ok(0),
                other => other,
            },
        }
    }
}

impl Write for Conn {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        match self {
            Conn::Plain(s) => s.write(buf),
            Conn::Tls(s) => s.write(buf),
        }
    }
    fn flush(&mut self) -> io::Result<()> {
        match self {
            Conn::Plain(s) => s.flush(),
            Conn::Tls(s) => s.flush(),
        }
    }
}

/// The host of `host:port` / `[v6]:port`, without brackets (what the certificate must cover).
fn host_of(hostport: &str) -> &str {
    let host = hostport.rsplit_once(':').map_or(hostport, |(h, _)| h);
    host.strip_prefix('[')
        .and_then(|h| h.strip_suffix(']'))
        .unwrap_or(host)
}

/// The name the TLS handshake verifies for URL host `host` (no brackets); the twin of Python's
/// `sigil.server.tls_server_name`, pinned by `tests/tls_name_cases.json`.
///
/// A-labels only: a non-ASCII host is refused (RFC 6125 / 9525 compare A-labels; mapping a U-label is
/// IDNA, whose tables differ between stacks, so a mapping could make one stack accept a name the other
/// refuses; write `xn--...`). One trailing dot is the root label (RFC 1034 3.1) and is dropped; two
/// dots, a lone dot, or a dotted-quad IPv4 with a trailing dot are refused. A certificate name with a
/// trailing dot never matches.
pub fn tls_server_name(host: &str) -> Result<String, String> {
    if !host.is_ascii() {
        return Err(format!(
            "host is not ASCII (write internationalised names as xn-- A-labels): {host:?}"
        ));
    }
    match host.strip_suffix('.') {
        None => Ok(host.to_string()),
        Some(h) if h.is_empty() || h.ends_with('.') || h.parse::<std::net::Ipv4Addr>().is_ok() => {
            Err(format!("malformed absolute host name: {host:?}"))
        }
        Some(h) => Ok(h.to_string()),
    }
}

/// Run the TLS handshake step by step so the exchange deadline bounds it too (a peer trickling
/// handshake bytes cannot hold the prober).
fn handshake(
    url: &str,
    tls: &mut StreamOwned<ClientConnection, TcpStream>,
    deadline: Instant,
    timeout: Duration,
) -> Result<(), String> {
    let StreamOwned { conn, sock } = tls;
    while conn.is_handshaking() {
        if conn.wants_write() {
            sock.set_write_timeout(Some(left(url, deadline, timeout)?))
                .map_err(|e| e.to_string())?;
            conn.write_tls(sock)
                .map_err(|e| format!("{url}: TLS handshake: {e}"))?;
            continue;
        }
        sock.set_read_timeout(Some(left(url, deadline, timeout)?))
            .map_err(|e| e.to_string())?;
        match conn.read_tls(sock) {
            Ok(0) => return Err(format!("{url}: TLS handshake: connection closed")),
            Ok(_) => {}
            Err(e) if e.kind() == ErrorKind::Interrupted => continue,
            Err(e) => return Err(format!("{url}: TLS handshake: {e}")),
        }
        conn.process_new_packets()
            .map_err(|e| format!("{url}: TLS handshake: {e}"))?;
    }
    Ok(())
}

/// `POST {url}/v0/{method}` with `body`; the `ok` result of an HTTP 200 reply, else an error.
/// `http://` and `https://` URLs; `https://` uses the system trust roots (see [`post_with`]).
pub fn post(url: &str, method: &str, body: &Json, timeout: Duration) -> Result<Json, String> {
    post_with(url, method, body, timeout, None)
}

/// [`post`] with the TLS configuration to use for an `https://` URL (`tls_config`); `None` means
/// the system trust roots. Certificate chain and host name are always verified.
///
/// Every socket operation is bounded by `timeout` and the whole exchange by `REPLY_DEADLINE`
/// timeouts, so a member trickling bytes (handshake, status line, headers or body) cannot hold
/// the prober.
pub fn post_with(
    url: &str,
    method: &str,
    body: &Json,
    timeout: Duration,
    tls: Option<&TlsConfig>,
) -> Result<Json, String> {
    post_to(url, method, body, timeout, tls, None)
}

/// [`post_with`], connecting to `connect_to` instead of resolving the URL's host: the URL still
/// decides the name the certificate must cover and the `Host` header. For tests that need to
/// present an arbitrary name (`tests/tls_names.rs`) without a resolver; the daemons never pass one.
pub fn post_to(
    url: &str,
    method: &str,
    body: &Json,
    timeout: Duration,
    tls: Option<&TlsConfig>,
    connect_to: Option<SocketAddr>,
) -> Result<Json, String> {
    let deadline = Instant::now() + timeout * REPLY_DEADLINE;
    let (secure, rest) = match (url.strip_prefix("http://"), url.strip_prefix("https://")) {
        (Some(rest), _) => (false, rest),
        (_, Some(rest)) => (true, rest),
        _ => {
            return Err(format!(
                "{url}: only http:// and https:// URLs are supported"
            ))
        }
    };
    let hostport = rest.split('/').next().unwrap_or(rest);
    let addrs: Vec<SocketAddr> = match connect_to {
        Some(addr) => vec![addr],
        None => hostport
            .to_socket_addrs()
            .map_err(|e| format!("{url}: {e}"))?
            .collect(),
    };
    let tcp = connect_any(url, addrs, deadline, timeout)?;
    let mut s = if secure {
        let config = match tls {
            Some(config) => config.clone(),
            None => default_tls().map_err(|e| format!("{url}: {e}"))?,
        };
        let name = tls_server_name(host_of(hostport))
            .and_then(|h| ServerName::try_from(h).map_err(|e| e.to_string()))
            .map_err(|e| format!("{url}: {e}"))?;
        let conn = ClientConnection::new(config, name).map_err(|e| format!("{url}: {e}"))?;
        let mut stream = StreamOwned::new(conn, tcp);
        handshake(url, &mut stream, deadline, timeout)?;
        Conn::Tls(Box::new(stream))
    } else {
        Conn::Plain(tcp)
    };
    let data = body.canonical();
    let head = format!(
        "POST /v0/{method} HTTP/1.1\r\nHost: {hostport}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
        data.len()
    );
    let mut out = head.into_bytes();
    out.extend_from_slice(&data);
    let mut sent = 0;
    while sent < out.len() {
        s.sock()
            .set_write_timeout(Some(left(url, deadline, timeout)?))
            .map_err(|e| e.to_string())?;
        match s.write(&out[sent..]) {
            Ok(0) => return Err(format!("{url}: connection closed")),
            Ok(n) => sent += n,
            Err(e) if e.kind() == ErrorKind::Interrupted => continue,
            Err(e) => return Err(format!("{url}: {e}")),
        }
    }
    let _ = s.flush();
    let mut buf = Vec::new();
    let mut chunk = [0u8; 16 << 10];
    loop {
        s.sock()
            .set_read_timeout(Some(left(url, deadline, timeout)?))
            .map_err(|e| e.to_string())?;
        let n = match s.read(&mut chunk) {
            Ok(n) => n,
            Err(e) if e.kind() == ErrorKind::Interrupted => continue,
            Err(e) => return Err(format!("{url}: {e}")),
        };
        if n == 0 {
            break;
        }
        buf.extend_from_slice(&chunk[..n]);
        if buf.len() > MAX_REPLY {
            return Err(format!("{url}: reply too large"));
        }
    }
    let end = buf
        .windows(4)
        .position(|w| w == b"\r\n\r\n")
        .ok_or_else(|| format!("{url}: malformed reply"))?;
    let head = std::str::from_utf8(&buf[..end]).map_err(|_| format!("{url}: malformed reply"))?;
    let status = head
        .split_whitespace()
        .nth(1)
        .ok_or_else(|| format!("{url}: malformed reply"))?;
    let mut payload = &buf[end + 4..];
    for line in head.lines().skip(1) {
        if let Some((k, v)) = line.split_once(':') {
            if k.trim().eq_ignore_ascii_case("content-length") {
                let n: usize = v
                    .trim()
                    .parse()
                    .map_err(|_| format!("{url}: malformed reply"))?;
                payload = payload
                    .get(..n)
                    .ok_or_else(|| format!("{url}: short reply"))?;
            }
        }
    }
    if status != "200" {
        return Err(format!("{url}: HTTP {status}"));
    }
    let v = parse(payload).map_err(|e| format!("{url}: {e}"))?;
    v.get("ok")
        .cloned()
        .ok_or_else(|| format!("{url}: no result"))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::net::{SocketAddr, TcpListener};
    use std::time::Instant;

    #[test]
    fn tries_next_address_after_connection_failure() {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let reachable = listener.local_addr().unwrap();
        let unreachable: SocketAddr = "127.0.0.1:0".parse().unwrap();
        let stream = connect_any(
            "test",
            [unreachable, reachable],
            Instant::now() + Duration::from_secs(4),
            Duration::from_secs(1),
        )
        .unwrap();
        assert_eq!(stream.peer_addr().unwrap(), reachable);
    }

    /// A timed-out first address (as with a blackholed DNS result) still leaves
    /// a connect budget for the next address. Simulating the OS timeout keeps
    /// the test independent of network routes and elapsed wall-clock time.
    #[test]
    fn tries_next_address_after_connect_timeout() {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let reachable = listener.local_addr().unwrap();
        let blackholed: SocketAddr = "127.0.0.1:1".parse().unwrap();
        let mut attempts = Vec::new();
        let stream = connect_any_with(
            "test",
            [blackholed, reachable],
            Instant::now() + Duration::from_secs(4),
            Duration::from_secs(1),
            |addr, slice| {
                attempts.push((*addr, slice));
                if *addr == blackholed {
                    Err(io::Error::new(ErrorKind::TimedOut, "simulated blackhole"))
                } else {
                    TcpStream::connect_timeout(addr, slice)
                }
            },
        )
        .unwrap();
        assert_eq!(stream.peer_addr().unwrap(), reachable);
        assert_eq!(attempts.len(), 2);
        assert_eq!(attempts[0].0, blackholed);
        assert!(
            attempts[0].1 <= Duration::from_millis(500),
            "first attempt used too much connect budget"
        );
        assert_eq!(attempts[1].0, reachable);
        assert!(attempts[1].1 > Duration::ZERO);
    }

    /// A member that trickles its reply one byte at a time, each just inside the socket
    /// timeout, must not hold the prober: the whole reply has a deadline (before: the prober
    /// kept reading for as long as the bytes kept coming, up to `MAX_REPLY` of them).
    #[test]
    fn a_trickling_reply_hits_the_deadline() {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let url = format!("http://{}", listener.local_addr().unwrap());
        std::thread::spawn(move || {
            if let Ok((mut s, _)) = listener.accept() {
                let _ = s.write_all(b"HTTP/1.1 200 OK\r\n\r\n");
                for _ in 0..150 {
                    std::thread::sleep(Duration::from_millis(100));
                    if s.write_all(b" ").is_err() {
                        break;
                    }
                }
            }
        });
        let t0 = Instant::now();
        let out = post(&url, "heartbeat", &Json::Null, Duration::from_millis(500));
        assert!(out.is_err());
        assert!(
            t0.elapsed() < Duration::from_secs(3),
            "read for {:?}",
            t0.elapsed()
        );
    }

    /// The deadline covers the whole exchange: a status line trickled from the first byte, by a
    /// member that never reads the request, ends within `REPLY_DEADLINE` timeouts.
    #[test]
    fn a_trickled_status_line_hits_the_deadline() {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let url = format!("http://{}", listener.local_addr().unwrap());
        std::thread::spawn(move || {
            if let Ok((mut s, _)) = listener.accept() {
                for b in b"HTTP/1.1 200 OK\r\nX-Pad: "
                    .iter()
                    .chain([b'a'; 200].iter())
                {
                    std::thread::sleep(Duration::from_millis(300));
                    if s.write_all(&[*b]).is_err() {
                        break;
                    }
                }
            }
        });
        let t0 = Instant::now();
        assert!(post(&url, "heartbeat", &Json::Null, Duration::from_millis(500)).is_err());
        assert!(
            t0.elapsed() < Duration::from_secs(3),
            "read for {:?}",
            t0.elapsed()
        );
    }

    /// Replies that are not JSON, not an object, have no `ok`, or are too large are errors.
    #[test]
    fn malformed_replies_are_errors() {
        let big = format!("{{\"ok\": \"{}\"}}", "A".repeat(MAX_REPLY));
        let deep = format!("{{\"ok\": {}{}}}", "[".repeat(100_000), "]".repeat(100_000));
        for body in [
            "{not json",
            "[1, 2]",
            "{}",
            "\u{0}\u{ff}",
            big.as_str(),
            deep.as_str(),
        ] {
            let listener = TcpListener::bind("127.0.0.1:0").unwrap();
            let url = format!("http://{}", listener.local_addr().unwrap());
            let reply = format!(
                "HTTP/1.1 200 OK\r\nContent-Length: {}\r\n\r\n{body}",
                body.len()
            );
            std::thread::spawn(move || {
                if let Ok((mut s, _)) = listener.accept() {
                    let mut buf = [0u8; 4096];
                    let _ = s.read(&mut buf);
                    let _ = s.write_all(reply.as_bytes());
                }
            });
            assert!(
                post(&url, "heartbeat", &Json::Null, Duration::from_secs(2)).is_err(),
                "{:.20}",
                body
            );
        }
    }

    // ---- https:// ----

    use rcgen::{BasicConstraints, CertificateParams, DnType, IsCa, KeyPair as TlsKey, SanType};
    use rustls::pki_types::{PrivateKeyDer, PrivatePkcs8KeyDer};
    use rustls::{ServerConfig, ServerConnection};

    struct Pki {
        ca: rcgen::Certificate,
        ca_key: TlsKey,
    }

    impl Pki {
        fn new(name: &str) -> Pki {
            let mut p = CertificateParams::new(vec![]).unwrap();
            p.distinguished_name.push(DnType::CommonName, name);
            p.is_ca = IsCa::Ca(BasicConstraints::Unconstrained);
            let ca_key = TlsKey::generate().unwrap();
            let ca = p.self_signed(&ca_key).unwrap();
            Pki { ca, ca_key }
        }

        fn ca_file(&self, dir: &std::path::Path) -> String {
            let path = dir.join(format!("{:016x}.pem", rand::random::<u64>()));
            std::fs::write(&path, self.ca.pem()).unwrap();
            path.to_str().unwrap().to_string()
        }

        /// A server certificate for `sans`, as a rustls server config.
        fn server(&self, sans: Vec<SanType>) -> Arc<ServerConfig> {
            let mut p = CertificateParams::new(vec![]).unwrap();
            p.subject_alt_names = sans;
            let key = TlsKey::generate().unwrap();
            let cert = p.signed_by(&key, &self.ca, &self.ca_key).unwrap();
            #[allow(deprecated)]
            let provider = Arc::new(rustls::crypto::ring::default_provider());
            let config = ServerConfig::builder_with_provider(provider)
                .with_safe_default_protocol_versions()
                .unwrap()
                .with_no_client_auth()
                .with_single_cert(
                    vec![cert.der().clone()],
                    PrivateKeyDer::Pkcs8(PrivatePkcs8KeyDer::from(key.serialize_der())),
                )
                .unwrap();
            Arc::new(config)
        }
    }

    /// Serve one TLS connection with `config`, answering any request with `body`; the result of
    /// the handshake (and whether a request was read) is sent back for the test to inspect.
    fn tls_member(
        config: Arc<ServerConfig>,
        body: &'static str,
    ) -> (String, std::sync::mpsc::Receiver<bool>) {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let (tx, rx) = std::sync::mpsc::channel();
        std::thread::spawn(move || {
            let Ok((sock, _)) = listener.accept() else {
                return;
            };
            let mut tls = StreamOwned::new(ServerConnection::new(config).unwrap(), sock);
            let mut buf = [0u8; 4096];
            let served = match tls.read(&mut buf) {
                Ok(n) if n > 0 => {
                    let reply = format!(
                        "HTTP/1.1 200 OK\r\nContent-Length: {}\r\n\r\n{body}",
                        body.len()
                    );
                    let _ = tls.write_all(reply.as_bytes());
                    tls.conn.send_close_notify();
                    let _ = tls.flush();
                    true
                }
                _ => false,
            };
            let _ = tx.send(served);
        });
        (format!("https://127.0.0.1:{}", addr.port()), rx)
    }

    fn localhost() -> Vec<SanType> {
        vec![SanType::IpAddress("127.0.0.1".parse().unwrap())]
    }

    fn scratch() -> std::path::PathBuf {
        let dir =
            std::env::temp_dir().join(format!("sigil-client-tls-{:016x}", rand::random::<u64>()));
        std::fs::create_dir_all(&dir).unwrap();
        dir
    }

    #[test]
    fn probes_a_member_over_verified_tls() {
        let dir = scratch();
        let pki = Pki::new("test CA");
        let (url, served) = tls_member(pki.server(localhost()), "{\"ok\": {\"hello\": 1}}");
        let tls = tls_config(Some(&pki.ca_file(&dir))).unwrap();
        let out = post_with(
            &url,
            "heartbeat",
            &Json::Null,
            Duration::from_secs(5),
            Some(&tls),
        )
        .unwrap();
        assert_eq!(out.get("hello").and_then(Json::as_int), Some(1));
        assert!(served.recv().unwrap());
        let _ = std::fs::remove_dir_all(dir);
    }

    #[test]
    fn a_ca_given_as_pem_text_is_trusted_too() {
        let pki = Pki::new("test CA");
        let (url, _served) = tls_member(pki.server(localhost()), "{\"ok\": 1}");
        let tls = tls_config(Some(&pki.ca.pem())).unwrap();
        assert!(post_with(
            &url,
            "heartbeat",
            &Json::Null,
            Duration::from_secs(5),
            Some(&tls)
        )
        .is_ok());
    }

    #[test]
    fn a_certificate_from_an_untrusted_ca_is_refused() {
        let dir = scratch();
        let (trusted, rogue) = (Pki::new("trusted CA"), Pki::new("rogue CA"));
        let (url, served) = tls_member(rogue.server(localhost()), "{\"ok\": 1}");
        let tls = tls_config(Some(&trusted.ca_file(&dir))).unwrap();
        let err = post_with(
            &url,
            "heartbeat",
            &Json::Null,
            Duration::from_secs(5),
            Some(&tls),
        )
        .unwrap_err();
        assert!(err.contains("TLS handshake"), "{err}");
        assert!(
            !served.recv().unwrap(),
            "no request may be sent to an unverified member"
        );
        let _ = std::fs::remove_dir_all(dir);
    }

    #[test]
    fn a_certificate_for_another_host_is_refused() {
        let dir = scratch();
        let pki = Pki::new("test CA");
        let wrong = vec![
            SanType::DnsName("elsewhere.example".try_into().unwrap()),
            SanType::IpAddress("10.9.8.7".parse().unwrap()),
        ];
        let (url, served) = tls_member(pki.server(wrong), "{\"ok\": 1}");
        let tls = tls_config(Some(&pki.ca_file(&dir))).unwrap();
        let err = post_with(
            &url,
            "heartbeat",
            &Json::Null,
            Duration::from_secs(5),
            Some(&tls),
        )
        .unwrap_err();
        assert!(err.contains("TLS handshake"), "{err}");
        assert!(!served.recv().unwrap());
        let _ = std::fs::remove_dir_all(dir);
    }

    /// The default (no CA given) is the system trust store, which does not contain a test CA.
    #[test]
    fn the_default_trusts_the_system_roots_only() {
        let pki = Pki::new("test CA");
        let (url, served) = tls_member(pki.server(localhost()), "{\"ok\": 1}");
        let out = post(&url, "heartbeat", &Json::Null, Duration::from_secs(5));
        assert!(out.is_err(), "{out:?}");
        assert!(!served.recv().unwrap());
    }

    #[test]
    fn plain_http_to_a_tls_member_and_tls_to_a_plain_member_fail() {
        let dir = scratch();
        let pki = Pki::new("test CA");
        let (url, _served) = tls_member(pki.server(localhost()), "{\"ok\": 1}");
        let plain = url.replace("https://", "http://");
        assert!(post(&plain, "heartbeat", &Json::Null, Duration::from_secs(2)).is_err());
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let https = format!("https://{}", listener.local_addr().unwrap());
        std::thread::spawn(move || {
            if let Ok((mut s, _)) = listener.accept() {
                let mut b = [0u8; 4096];
                let _ = s.read(&mut b);
                let _ = s.write_all(b"HTTP/1.1 200 OK\r\nContent-Length: 11\r\n\r\n{\"ok\": 1}  ");
            }
        });
        let tls = tls_config(Some(&pki.ca_file(&dir))).unwrap();
        assert!(post_with(
            &https,
            "heartbeat",
            &Json::Null,
            Duration::from_secs(2),
            Some(&tls)
        )
        .is_err());
        let _ = std::fs::remove_dir_all(dir);
    }

    #[test]
    fn a_bad_ca_file_is_an_error() {
        let dir = scratch();
        assert!(tls_config(Some("/nonexistent/ca.pem")).is_err());
        let empty = dir.join("empty.pem");
        std::fs::write(&empty, "not a certificate\n").unwrap();
        assert!(tls_config(Some(empty.to_str().unwrap())).is_err());
        let _ = std::fs::remove_dir_all(dir);
    }

    #[test]
    fn host_of_strips_port_and_brackets() {
        assert_eq!(host_of("example.test:7000"), "example.test");
        assert_eq!(host_of("[::1]:7000"), "::1");
        assert_eq!(host_of("127.0.0.1:1"), "127.0.0.1");
    }
}
