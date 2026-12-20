//! TLS name verification of the standby prober (`client::tls_config` + `client::post_to`), driven by
//! `tests/tls_name_cases.json`, the table the Python clients are tested with
//! (`tests/test_tls_names.py`): hostile and legitimate certificates, each with the host the client
//! dials and the verdict it must give. A row's `expect_rust` overrides `expect` where the two
//! stacks are known to differ (and `docs/AI_THREAT_MODEL.md` §3.2 says how).
//!
//! The URL decides the name the certificate must cover; the TCP connection goes to a loopback
//! listener (`post_to`'s `connect_to`), so any host name can be exercised without a resolver.

use std::io::{Read, Write};
use std::net::{SocketAddr, TcpListener};
use std::sync::Arc;
use std::time::Duration;

use rcgen::{
    date_time_ymd, BasicConstraints, CertificateParams, DistinguishedName, DnType,
    ExtendedKeyUsagePurpose, IsCa, KeyPair as TlsKey, KeyUsagePurpose, SanType,
};
use rustls::pki_types::{CertificateDer, PrivateKeyDer, PrivatePkcs8KeyDer};
use rustls::{ServerConfig, ServerConnection, StreamOwned};
use sigil_witness::client::{post_to, tls_config, tls_server_name};
use sigil_witness::json::{parse_str, Json};

const TABLE: &str = include_str!("../../../tests/tls_name_cases.json");

struct Ca {
    cert: rcgen::Certificate,
    key: TlsKey,
}

fn dn(cn: Option<&str>) -> DistinguishedName {
    let mut d = DistinguishedName::new();
    if let Some(cn) = cn {
        d.push(DnType::CommonName, cn);
    }
    d
}

fn window(params: &mut CertificateParams, expired: bool, future: bool) {
    let (a, b) = if expired {
        (date_time_ymd(2000, 1, 1), date_time_ymd(2001, 1, 1))
    } else if future {
        (date_time_ymd(2080, 1, 1), date_time_ymd(2090, 1, 1))
    } else {
        (date_time_ymd(2020, 1, 1), date_time_ymd(2090, 1, 1))
    };
    params.not_before = a;
    params.not_after = b;
}

fn ca_params(name: &str, is_ca: IsCa, expired: bool) -> CertificateParams {
    let mut p = CertificateParams::new(vec![]).unwrap();
    p.distinguished_name = dn(Some(name));
    p.is_ca = is_ca;
    p.key_usages = vec![
        KeyUsagePurpose::KeyCertSign,
        KeyUsagePurpose::CrlSign,
        KeyUsagePurpose::DigitalSignature,
    ];
    window(&mut p, expired, false);
    p
}

fn sub_ca(issuer: &Ca, name: &str, is_ca: IsCa, expired: bool) -> Ca {
    let key = TlsKey::generate().unwrap();
    let cert = ca_params(name, is_ca, expired)
        .signed_by(&key, &issuer.cert, &issuer.key)
        .unwrap();
    Ca { cert, key }
}

fn leaf_params(cert: &Json) -> CertificateParams {
    let mut p = CertificateParams::new(vec![]).unwrap();
    let cn = match cert.get("cn") {
        None => Some("server"),
        Some(v) => v.as_str(),
    };
    p.distinguished_name = dn(cn);
    let mut sans = vec![];
    for d in cert.get("dns").and_then(Json::as_arr).into_iter().flatten() {
        let name = d.as_str().unwrap().to_string();
        sans.push(SanType::DnsName(
            name.try_into()
                .expect("this name cannot be encoded in a certificate"),
        ));
    }
    for i in cert.get("ip").and_then(Json::as_arr).into_iter().flatten() {
        sans.push(SanType::IpAddress(i.as_str().unwrap().parse().unwrap()));
    }
    p.subject_alt_names = sans;
    p.is_ca = IsCa::ExplicitNoCa;
    p.extended_key_usages = match cert.get("eku").and_then(Json::as_str).unwrap_or("server") {
        "server" => vec![ExtendedKeyUsagePurpose::ServerAuth],
        "client" => vec![ExtendedKeyUsagePurpose::ClientAuth],
        "any" => vec![ExtendedKeyUsagePurpose::Any],
        _ => vec![],
    };
    let nb = cert.get("nb").and_then(Json::as_int).unwrap_or(-300);
    let na = cert.get("na").and_then(Json::as_int).unwrap_or(86400);
    window(&mut p, na < 0, nb > 0);
    p
}

/// What a server presents for `cert`, and the CA file (PEM text) a client trusts.
fn forge(cert: &Json) -> (Arc<ServerConfig>, String) {
    let root_key = TlsKey::generate().unwrap();
    let root = Ca {
        cert: ca_params("root", IsCa::Ca(BasicConstraints::Unconstrained), false)
            .self_signed(&root_key)
            .unwrap(),
        key: root_key,
    };
    let leaf_key = TlsKey::generate().unwrap();
    let kind = cert.get("chain").and_then(Json::as_str).unwrap_or("direct");
    // Intermediates, nearest the root first; each is signed by the one before it.
    let mut cas: Vec<Ca> = vec![];
    let add = |cas: &mut Vec<Ca>, name: &str, is_ca: IsCa, expired: bool| {
        let c = sub_ca(cas.last().unwrap_or(&root), name, is_ca, expired);
        cas.push(c);
    };
    match kind {
        "int" => add(
            &mut cas,
            "int1",
            IsCa::Ca(BasicConstraints::Unconstrained),
            false,
        ),
        "int_not_ca" => add(&mut cas, "int1", IsCa::ExplicitNoCa, false),
        "int_no_bc" => add(&mut cas, "int1", IsCa::NoCa, false),
        "pathlen0_ok" => add(
            &mut cas,
            "int1",
            IsCa::Ca(BasicConstraints::Constrained(0)),
            false,
        ),
        "pathlen0_deep" => {
            add(
                &mut cas,
                "int1",
                IsCa::Ca(BasicConstraints::Constrained(0)),
                false,
            );
            add(
                &mut cas,
                "int2",
                IsCa::Ca(BasicConstraints::Unconstrained),
                false,
            );
        }
        "expired_int" => add(
            &mut cas,
            "int1",
            IsCa::Ca(BasicConstraints::Unconstrained),
            true,
        ),
        "leaf_as_ca" => {
            let ee_key = TlsKey::generate().unwrap();
            let p = leaf_params(&parse_str("{\"cn\": \"ee\", \"dns\": [\"ee.example\"]}").unwrap());
            let ee = p.signed_by(&ee_key, &root.cert, &root.key).unwrap();
            cas.push(Ca {
                cert: ee,
                key: ee_key,
            });
        }
        _ => {}
    }
    let issuer = cas.last().unwrap_or(&root);
    let chain: Vec<CertificateDer<'static>> =
        cas.iter().rev().map(|c| c.cert.der().clone()).collect();
    let params = leaf_params(cert);
    let leaf = if kind == "self_signed" {
        params.self_signed(&leaf_key).unwrap()
    } else {
        params
            .signed_by(&leaf_key, &issuer.cert, &issuer.key)
            .unwrap()
    };
    let anchor = if kind == "self_signed" || kind == "trust_leaf" {
        leaf.pem()
    } else {
        root.cert.pem()
    };
    let mut presented = vec![leaf.der().clone()];
    presented.extend(chain);
    #[allow(deprecated)]
    let provider = Arc::new(rustls::crypto::ring::default_provider());
    let config = ServerConfig::builder_with_provider(provider)
        .with_safe_default_protocol_versions()
        .unwrap()
        .with_no_client_auth()
        .with_single_cert(
            presented,
            PrivateKeyDer::Pkcs8(PrivatePkcs8KeyDer::from(leaf_key.serialize_der())),
        )
        .unwrap();
    (Arc::new(config), anchor)
}

/// Serve one TLS connection; the channel says whether a request was read through the handshake.
fn serve(config: Arc<ServerConfig>) -> (SocketAddr, std::sync::mpsc::Receiver<bool>) {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    listener.set_nonblocking(true).unwrap();
    let addr = listener.local_addr().unwrap();
    let (tx, rx) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        let deadline = std::time::Instant::now() + Duration::from_secs(5);
        let sock = loop {
            match listener.accept() {
                Ok((s, _)) => break s,
                Err(_) if std::time::Instant::now() < deadline => {
                    std::thread::sleep(Duration::from_millis(5))
                }
                Err(_) => {
                    let _ = tx.send(false);
                    return;
                }
            }
        };
        sock.set_nonblocking(false).unwrap();
        sock.set_read_timeout(Some(Duration::from_secs(3))).unwrap();
        let mut tls = StreamOwned::new(ServerConnection::new(config).unwrap(), sock);
        let mut buf = [0u8; 4096];
        let served = match tls.read(&mut buf) {
            Ok(n) if n > 0 => {
                let body = "{\"ok\": 1}";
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
    (addr, rx)
}

#[test]
fn the_name_table_gives_the_expected_verdict() {
    let table = parse_str(TABLE).unwrap();
    let cases = table.get("cases").and_then(Json::as_arr).unwrap();
    assert!(cases.len() > 40);
    let mut failures = vec![];
    for case in cases {
        let id = case.get("id").and_then(Json::as_str).unwrap();
        let host = case.get("host").and_then(Json::as_str).unwrap();
        let expect = case
            .get("expect_rust")
            .or_else(|| case.get("expect"))
            .and_then(Json::as_str)
            .unwrap();
        let (config, anchor) = forge(case.get("cert").unwrap());
        let (addr, served) = serve(config);
        let tls = tls_config(Some(&anchor)).unwrap();
        let url = format!("https://{host}:{}", addr.port());
        let out = post_to(
            &url,
            "heartbeat",
            &Json::Null,
            Duration::from_secs(2),
            Some(&tls),
            Some(addr),
        );
        let got = if out.is_ok() { "accept" } else { "reject" };
        if got != expect {
            failures.push(format!("{id}: expected {expect}, got {got} ({out:?})"));
            continue;
        }
        if got == "reject" {
            // Nothing may be sent to a member whose name did not verify.
            let sent = served.recv_timeout(Duration::from_secs(6)).unwrap_or(false);
            assert!(
                !sent,
                "{id}: a request reached a member whose certificate did not verify"
            );
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// A server that offers TLS 1.1 (a hand-built ServerHello) is refused: the prober's floor is TLS 1.2.
#[test]
fn a_server_that_selects_tls_1_1_is_refused() {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap();
    let hello_versions = std::thread::spawn(move || {
        let (mut s, _) = listener.accept().unwrap();
        s.set_read_timeout(Some(Duration::from_secs(3))).unwrap();
        let mut buf = vec![0u8; 8192];
        let n = s.read(&mut buf).unwrap();
        buf.truncate(n);
        // ServerHello selecting TLS 1.1 (0x0302), a TLS 1.0/1.1 cipher suite and no extensions.
        let mut hs = vec![0x02, 0, 0, 0, 0x03, 0x02];
        hs.extend([7u8; 32]);
        hs.extend([0u8, 0x00, 0x2f, 0]);
        let len = hs.len() - 4;
        hs[1..4].copy_from_slice(&(len as u32).to_be_bytes()[1..]);
        let mut rec = vec![0x16, 0x03, 0x02];
        rec.extend((hs.len() as u16).to_be_bytes());
        rec.extend(hs);
        let _ = s.write_all(&rec);
        let mut rest = [0u8; 1024];
        let alert = s.read(&mut rest).unwrap_or(0);
        (buf, alert, rest[0])
    });
    let (config, anchor) =
        forge(&parse_str("{\"dns\": [\"localhost\"], \"ip\": [\"127.0.0.1\"]}").unwrap());
    drop(config);
    let tls = tls_config(Some(&anchor)).unwrap();
    let url = format!("https://localhost:{}", addr.port());
    let err = post_to(
        &url,
        "heartbeat",
        &Json::Null,
        Duration::from_secs(3),
        Some(&tls),
        Some(addr),
    )
    .unwrap_err();
    assert!(err.contains("TLS handshake"), "{err}");
    let (hello, alert_len, first) = hello_versions.join().unwrap();
    // The ClientHello offers 1.2 and 1.3 only: no 0x0301 / 0x0302 in supported_versions, legacy_version 1.2.
    assert_eq!(hello[0], 0x16);
    assert_eq!(&hello[9..11], &[0x03, 0x03], "legacy_version is TLS 1.2");
    let supported = find(&hello, &[0x00, 0x2b]).expect("supported_versions extension");
    let n = hello[supported + 4] as usize;
    let offered: Vec<u16> = hello[supported + 5..supported + 5 + n]
        .chunks(2)
        .map(|c| u16::from_be_bytes([c[0], c[1]]))
        .collect();
    assert!(
        offered.iter().all(|v| *v == 0x0304 || *v == 0x0303),
        "{offered:x?}"
    );
    assert!(
        alert_len == 0 || first == 0x15,
        "the client ends the handshake with an alert or a close"
    );
}

fn find(hay: &[u8], needle: &[u8]) -> Option<usize> {
    hay.windows(needle.len()).position(|w| w == needle)
}

/// `tls_server_name` over the table Python's `sigil.server.tls_server_name` is tested with.
#[test]
fn the_server_name_table_matches_python() {
    let table = parse_str(TABLE).unwrap();
    let rows = table
        .get("server_names")
        .and_then(|t| t.get("cases"))
        .and_then(Json::as_arr)
        .unwrap();
    assert!(rows.len() > 10);
    for row in rows {
        let row = row.as_arr().unwrap();
        let host = row[0].as_str().unwrap();
        let want = row[1].as_str().map(str::to_string);
        assert_eq!(tls_server_name(host).ok(), want, "host {host:?}");
    }
}
