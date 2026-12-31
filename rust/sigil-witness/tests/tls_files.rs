//! The TLS certificate, key and CA files both daemons take or refuse alike (docs/WIRE.md "Files"):
//! the cases of `tests/tls_file_cases.json`, which `tests/test_tls_files.py` runs for the reference.

use std::path::{Path, PathBuf};
use std::sync::Arc;

use rustls::pki_types::pem::PemObject;
use rustls::pki_types::{CertificateDer, PrivateKeyDer, ServerName};
use sigil_witness::client::tls_config;
use sigil_witness::json::{parse, Json};
use sigil_witness::server::load_tls;

fn cases() -> Json {
    let text = std::fs::read(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../tests/tls_file_cases.json"
    ))
    .expect("tls_file_cases.json");
    parse(&text).expect("cases parse")
}

fn s<'a>(v: &'a Json, k: &str) -> &'a str {
    v.get(k).and_then(Json::as_str).unwrap()
}

fn write(dir: &Path, name: &str, text: &str) -> String {
    let p = dir.join(name);
    std::fs::write(&p, text).unwrap();
    p.to_string_lossy().into_owned()
}

fn scratch(tag: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!("sigil-tls-{tag}-{}", std::process::id()));
    std::fs::create_dir_all(&d).unwrap();
    d
}

/// Does a client with `config` complete a handshake with test server `which`? In memory.
fn trusts(config: Arc<rustls::ClientConfig>, server: &Json) -> bool {
    let certs: Vec<_> = CertificateDer::pem_slice_iter(s(server, "cert").as_bytes())
        .collect::<Result<_, _>>()
        .unwrap();
    let key = PrivateKeyDer::from_pem_slice(s(server, "key").as_bytes()).unwrap();
    #[allow(deprecated)] // the ring provider, as the daemon
    let provider = Arc::new(rustls::crypto::ring::default_provider());
    let sc = rustls::ServerConfig::builder_with_provider(provider)
        .with_safe_default_protocol_versions()
        .unwrap()
        .with_no_client_auth()
        .with_single_cert(certs, key)
        .unwrap();
    let mut server = rustls::ServerConnection::new(Arc::new(sc)).unwrap();
    let mut client =
        rustls::ClientConnection::new(config, ServerName::try_from("localhost").unwrap()).unwrap();
    for _ in 0..16 {
        let mut up = Vec::new();
        while client.wants_write() {
            client.write_tls(&mut up).unwrap();
        }
        let mut rest = up.as_slice();
        while !rest.is_empty() {
            server.read_tls(&mut rest).unwrap();
            if server.process_new_packets().is_err() {
                return false;
            }
        }
        let mut down = Vec::new();
        while server.wants_write() {
            server.write_tls(&mut down).unwrap();
        }
        let mut rest = down.as_slice();
        while !rest.is_empty() {
            client.read_tls(&mut rest).unwrap();
            if client.process_new_packets().is_err() {
                return false;
            }
        }
        if !client.is_handshaking() && !server.is_handshaking() {
            return true;
        }
    }
    false
}

#[test]
fn certificate_key_and_ca_files() {
    let all = cases();
    let dir = scratch("files");
    let servers = all.get("servers").unwrap();
    let mut bad = vec![];
    let mut n = 0;
    for case in all.get("cases").and_then(Json::as_arr).unwrap() {
        n += 1;
        let name = s(case, "name");
        let want = case.get("ok") == Some(&Json::Bool(true));
        if s(case, "kind") == "server" {
            let cert = write(&dir, "server.crt", s(case, "cert"));
            let key = write(&dir, "server.key", s(case, "key"));
            let got = load_tls(&cert, &key).map(drop);
            if got.is_ok() != want {
                bad.push(format!("server {name:?}: wanted ok={want}, got {got:?}"));
            }
        } else {
            let ca = write(&dir, "ca.pem", s(case, "text"));
            // As a path and, where it looks like PEM, as the text itself (a directory's "ca").
            let text = s(case, "text");
            let mut forms = vec![ca.as_str()];
            if text.contains("-----BEGIN") {
                forms.push(text);
            }
            for form in forms {
                match tls_config(Some(form)) {
                    Err(e) => {
                        if want {
                            bad.push(format!("ca {name:?}: refused: {e}"));
                        }
                    }
                    Ok(config) => {
                        let got: Vec<Json> = ["a", "b", "c"]
                            .iter()
                            .filter(|w| trusts(config.clone(), servers.get(w).unwrap()))
                            .map(|w| Json::str(*w))
                            .collect();
                        if !want || Some(&Json::Arr(got.clone())) != case.get("trusts") {
                            bad.push(format!(
                                "ca {name:?}: wanted ok={want}, taken, trusts {got:?}"
                            ));
                        }
                    }
                }
            }
        }
    }
    let a = servers.get("a").unwrap();
    let big = write(
        &dir,
        "big.pem",
        &format!("{}{}", s(a, "cert"), "#".repeat(4 << 20)),
    );
    let key = write(&dir, "a.key", s(a, "key"));
    for got in [
        tls_config(Some(&big)).map(drop),
        load_tls(&big, &key).map(drop),
    ] {
        assert!(
            got.as_ref().is_err_and(|e| e.contains("file too large")),
            "{got:?}"
        );
    }
    let _ = std::fs::remove_dir_all(&dir);
    assert!(n >= 60, "{n} cases");
    assert!(bad.is_empty(), "{} differ:\n{}", bad.len(), bad.join("\n"));
}
