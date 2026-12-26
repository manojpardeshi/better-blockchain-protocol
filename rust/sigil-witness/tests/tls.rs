//! Transport security (docs/WIRE.md "Transport security"): the TLS listener of `serve_tls`, the
//! certificate checks a client makes against it, the refusal of insecure exposure and the
//! operator-only listener (`gate_operator_calls`).

use std::sync::Arc;
use std::time::Duration;

use rcgen::{BasicConstraints, CertificateParams, DnType, IsCa, KeyPair as TlsKey, SanType};
use sigil_witness::charter::Registry;
use sigil_witness::crypto::KeyPair;
use sigil_witness::json::{parse, Json};
use sigil_witness::server::{self, Listener};
use sigil_witness::store::Store;
use sigil_witness::testkit::genesis;
use sigil_witness::witness::{system_clock, Witness};
use tokio::io::{AsyncReadExt, AsyncWriteExt};
use tokio_rustls::rustls::pki_types::{CertificateDer, ServerName};
use tokio_rustls::rustls::{ClientConfig, RootCertStore};
use tokio_rustls::TlsConnector;

struct Pki {
    ca: rcgen::Certificate,
    ca_key: TlsKey,
}

impl Pki {
    fn new() -> Pki {
        let mut p = CertificateParams::new(vec![]).unwrap();
        p.distinguished_name
            .push(DnType::CommonName, format!("test CA {}", rand_name()));
        p.is_ca = IsCa::Ca(BasicConstraints::Unconstrained);
        let ca_key = TlsKey::generate().unwrap();
        let ca = p.self_signed(&ca_key).unwrap();
        Pki { ca, ca_key }
    }

    /// Write a server certificate for `sans` to `dir`; returns `(cert file, key file)`.
    fn issue(&self, dir: &std::path::Path, sans: Vec<SanType>) -> (String, String) {
        let mut p = CertificateParams::new(vec![]).unwrap();
        p.subject_alt_names = sans;
        let key = TlsKey::generate().unwrap();
        let cert = p.signed_by(&key, &self.ca, &self.ca_key).unwrap();
        let (c, k) = (
            dir.join(format!("{}.crt", rand_name())),
            dir.join(format!("{}.key", rand_name())),
        );
        std::fs::write(&c, cert.pem()).unwrap();
        std::fs::write(&k, key.serialize_pem()).unwrap();
        (c.to_str().unwrap().into(), k.to_str().unwrap().into())
    }

    fn client(
        &self,
        versions: &[&'static tokio_rustls::rustls::SupportedProtocolVersion],
    ) -> TlsConnector {
        let mut roots = RootCertStore::empty();
        roots
            .add(CertificateDer::from(self.ca.der().to_vec()))
            .unwrap();
        #[allow(deprecated)]
        let provider = Arc::new(tokio_rustls::rustls::crypto::ring::default_provider());
        let cfg = ClientConfig::builder_with_provider(provider)
            .with_protocol_versions(versions)
            .unwrap()
            .with_root_certificates(roots)
            .with_no_client_auth();
        TlsConnector::from(Arc::new(cfg))
    }
}

fn rand_name() -> String {
    format!("{:016x}", rand::random::<u64>())
}

const ALL: &[&tokio_rustls::rustls::SupportedProtocolVersion] = &[
    &tokio_rustls::rustls::version::TLS13,
    &tokio_rustls::rustls::version::TLS12,
];

fn witness() -> Arc<Witness> {
    let keys: Vec<KeyPair> = (0..4)
        .map(|i| KeyPair::from_py_seed(format!("tls{i}").as_bytes()))
        .collect();
    let (cid, regj) = genesis("tls", &keys.iter().collect::<Vec<_>>());
    let reg = Registry::from_json(&regj).unwrap();
    Arc::new(
        Witness::open(
            KeyPair::from_py_seed(b"tls0"),
            reg,
            &cid,
            Store::memory(),
            Default::default(),
            system_clock(),
        )
        .unwrap(),
    )
}

fn localhost() -> Vec<SanType> {
    vec![
        SanType::DnsName("localhost".try_into().unwrap()),
        SanType::IpAddress("127.0.0.1".parse().unwrap()),
    ]
}

async fn exchange<S: tokio::io::AsyncRead + tokio::io::AsyncWrite + Unpin>(
    mut s: S,
    method: &str,
    path: &str,
    token: Option<&str>,
    body: &str,
) -> (u16, Json) {
    let auth = token
        .map(|t| format!("Authorization: Bearer {t}\r\n"))
        .unwrap_or_default();
    let req = format!("{method} {path} HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n{auth}Content-Length: {}\r\n\r\n{body}", body.len());
    s.write_all(req.as_bytes()).await.unwrap();
    let mut out = Vec::new();
    let _ = s.read_to_end(&mut out).await; // a peer may close without close_notify
    let text = String::from_utf8_lossy(&out).to_string();
    let code = text.get(9..12).and_then(|c| c.parse().ok()).unwrap_or(0);
    let json = text.split_once("\r\n\r\n").map(|(_, j)| j).unwrap_or("");
    (code, parse(json.as_bytes()).unwrap_or(Json::Null))
}

async fn tls_call(
    c: &TlsConnector,
    addr: std::net::SocketAddr,
    method: &str,
    path: &str,
    token: Option<&str>,
) -> Result<(u16, Json), String> {
    let tcp = tokio::net::TcpStream::connect(addr)
        .await
        .map_err(|e| e.to_string())?;
    let name = ServerName::try_from("localhost").unwrap();
    let s = c.connect(name, tcp).await.map_err(|e| e.to_string())?;
    Ok(exchange(
        s,
        method,
        path,
        token,
        if method == "POST" { "{}" } else { "" },
    )
    .await)
}

async fn serve_tls(app: axum::Router, acceptor: server::TlsAcceptor) -> std::net::SocketAddr {
    let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
    let addr = listener.local_addr().unwrap();
    tokio::spawn(server::serve_tls(
        listener,
        app,
        None,
        Some(acceptor),
        std::future::pending(),
    ));
    addr
}

fn tmp() -> std::path::PathBuf {
    let d = std::env::temp_dir().join(format!("sigil-tls-{}", rand_name()));
    std::fs::create_dir_all(&d).unwrap();
    d
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn a_client_trusting_the_ca_is_served_over_tls_1_3_and_1_2() {
    let (pki, dir) = (Pki::new(), tmp());
    let (cert, key) = pki.issue(&dir, localhost());
    let app = server::router_with_limits(witness(), Some("tok".into()), None);
    let addr = serve_tls(app, server::load_tls(&cert, &key).unwrap()).await;
    for versions in [
        ALL,
        &[&tokio_rustls::rustls::version::TLS12][..],
        &[&tokio_rustls::rustls::version::TLS13][..],
    ] {
        let (code, body) = tls_call(&pki.client(versions), addr, "GET", "/v0/info", None)
            .await
            .unwrap();
        assert_eq!(code, 200);
        assert!(body.get("ok").and_then(|o| o.get("pk")).is_some());
    }
    // Admin calls without a separate listener work as before: the token on the main listener.
    assert_eq!(
        tls_call(&pki.client(ALL), addr, "POST", "/v0/settled", Some("tok"))
            .await
            .unwrap()
            .0,
        200
    );
    assert_eq!(
        tls_call(&pki.client(ALL), addr, "POST", "/v0/settled", None)
            .await
            .unwrap()
            .0,
        403
    );
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn clients_refuse_an_untrusted_ca_and_a_certificate_for_another_host() {
    let (pki, dir) = (Pki::new(), tmp());
    let (cert, key) = pki.issue(&dir, localhost());
    let addr = serve_tls(
        server::router_with_limits(witness(), None, None),
        server::load_tls(&cert, &key).unwrap(),
    )
    .await;
    let other = Pki::new();
    let err = tls_call(&other.client(ALL), addr, "GET", "/v0/info", None)
        .await
        .unwrap_err();
    assert!(err.contains("UnknownIssuer"), "{err}");

    let (wcert, wkey) = pki.issue(
        &dir,
        vec![SanType::DnsName("witness.example".try_into().unwrap())],
    );
    let addr = serve_tls(
        server::router_with_limits(witness(), None, None),
        server::load_tls(&wcert, &wkey).unwrap(),
    )
    .await;
    let err = tls_call(&pki.client(ALL), addr, "GET", "/v0/info", None)
        .await
        .unwrap_err();
    assert!(err.contains("not valid for name"), "{err}");
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn a_plain_or_silent_client_does_not_hurt_a_tls_listener() {
    let (pki, dir) = (Pki::new(), tmp());
    let (cert, key) = pki.issue(&dir, localhost());
    let addr = serve_tls(
        server::router_with_limits(witness(), None, None),
        server::load_tls(&cert, &key).unwrap(),
    )
    .await;
    let _silent = tokio::net::TcpStream::connect(addr).await.unwrap(); // never speaks
    let plain = tokio::net::TcpStream::connect(addr).await.unwrap();
    let (code, _) = tokio::time::timeout(
        Duration::from_secs(5),
        exchange(plain, "GET", "/v0/info", None, ""),
    )
    .await
    .unwrap();
    assert_eq!(
        code, 0,
        "plain HTTP gets no HTTP answer from a TLS listener"
    );
    assert_eq!(
        tls_call(&pki.client(ALL), addr, "GET", "/v0/info", None)
            .await
            .unwrap()
            .0,
        200
    );
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn operator_calls_are_served_on_the_admin_listener_only() {
    let (pki, dir) = (Pki::new(), tmp());
    let (cert, key) = pki.issue(&dir, localhost());
    let w = witness();
    let public = server::gate_operator_calls(
        server::router_with_limits(w.clone(), Some("tok".into()), None),
        Listener::Public,
        &server::ADMIN_METHODS,
    );
    let admin = server::gate_operator_calls(
        server::router_with_limits(w, Some("tok".into()), None),
        Listener::Admin,
        &server::ADMIN_METHODS,
    );
    let (pa, aa) = (
        serve_tls(public, server::load_tls(&cert, &key).unwrap()).await,
        serve_tls(admin, server::load_tls(&cert, &key).unwrap()).await,
    );
    let c = pki.client(ALL);
    // Public: everything but the operator calls, which are refused even with the token.
    assert_eq!(
        tls_call(&c, pa, "POST", "/v0/status", None)
            .await
            .unwrap()
            .0,
        400
    ); // reaches the call (no sigil)
    let (code, body) = tls_call(&c, pa, "POST", "/v0/settled", Some("tok"))
        .await
        .unwrap();
    assert_eq!(code, 403);
    assert!(body
        .get("message")
        .and_then(Json::as_str)
        .unwrap()
        .contains("admin listener"));
    // Admin: the operator calls with the token, and /v0/info; nothing else.
    assert_eq!(
        tls_call(&c, aa, "POST", "/v0/settled", Some("tok"))
            .await
            .unwrap()
            .0,
        200
    );
    assert_eq!(
        tls_call(&c, aa, "POST", "/v0/settled", None)
            .await
            .unwrap()
            .0,
        403
    );
    assert_eq!(
        tls_call(&c, aa, "POST", "/v0/settled", Some("bad"))
            .await
            .unwrap()
            .0,
        403
    );
    assert_eq!(
        tls_call(&c, aa, "GET", "/v0/info", None).await.unwrap().0,
        200
    );
    assert_eq!(
        tls_call(&c, aa, "POST", "/v0/status", Some("tok"))
            .await
            .unwrap()
            .0,
        404
    );
    assert_eq!(
        tls_call(&c, aa, "GET", "/v0/charters", None)
            .await
            .unwrap()
            .0,
        404
    );
}

#[test]
fn load_tls_reports_bad_files() {
    let dir = tmp();
    let empty = dir.join("empty.pem");
    std::fs::write(&empty, "").unwrap();
    let e = server::load_tls(empty.to_str().unwrap(), empty.to_str().unwrap())
        .err()
        .unwrap();
    assert!(e.contains("empty.pem"), "{e}");
    assert!(server::load_tls("/nonexistent/cert.pem", "/nonexistent/key.pem").is_err());
    // A key that does not belong to the certificate is refused at start, not at first handshake.
    let pki = Pki::new();
    let (c1, _k1) = pki.issue(&dir, localhost());
    let (_c2, k2) = pki.issue(&dir, localhost());
    assert!(server::load_tls(&c1, &k2).is_err());
}

#[test]
fn plain_http_on_a_non_loopback_address_is_refused_unless_asked_for() {
    use server::require_secure_exposure as check;
    assert!(check(
        &[
            ("--host", "127.0.0.1"),
            ("--host", "localhost"),
            ("--host", "::1")
        ],
        false,
        false
    )
    .is_ok());
    for host in ["0.0.0.0", "::", "192.0.2.1", "example.org"] {
        let e = check(&[("--host", host)], false, false).unwrap_err();
        assert!(e.contains("--insecure-http") && e.contains(host), "{e}");
        assert!(check(&[("--host", host)], true, false).is_ok());
        assert!(check(&[("--host", host)], false, true).is_ok());
    }
    assert!(check(
        &[("--host", "127.0.0.1"), ("--admin-host", "10.0.0.5")],
        false,
        false
    )
    .is_err());
}
