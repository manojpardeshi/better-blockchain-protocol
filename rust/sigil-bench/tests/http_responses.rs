use std::io::{BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::process::Command;
use std::time::{Duration, Instant};

use sigil_witness::crypto::KeyPair;
use sigil_witness::json::{parse, Json};
use sigil_witness::model::transition_id;
use sigil_witness::testkit::vote;

fn request(stream: TcpStream) -> (String, Vec<u8>, BufReader<TcpStream>) {
    let mut reader = BufReader::new(stream);
    let mut line = String::new();
    reader.read_line(&mut line).unwrap();
    let path = line.split_whitespace().nth(1).unwrap().to_string();
    let mut len = 0;
    loop {
        line.clear();
        reader.read_line(&mut line).unwrap();
        if line == "\r\n" {
            break;
        }
        if let Some(value) = line.to_ascii_lowercase().strip_prefix("content-length:") {
            len = value.trim().parse().unwrap();
        }
    }
    let mut body = vec![0; len];
    reader.read_exact(&mut body).unwrap();
    (path, body, reader)
}

fn respond(mut reader: BufReader<TcpStream>, body: &[u8]) {
    write!(reader.get_mut(), "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n", body.len()).unwrap();
    reader.get_mut().write_all(body).unwrap();
}

fn accept_with_timeout(listener: &TcpListener) -> TcpStream {
    let deadline = Instant::now() + Duration::from_secs(10);
    loop {
        match listener.accept() {
            Ok((stream, _)) => return stream,
            Err(e) if e.kind() == std::io::ErrorKind::WouldBlock && Instant::now() < deadline => {
                std::thread::sleep(Duration::from_millis(10));
            }
            Err(e) => panic!("fake witness did not receive request: {e}"),
        }
    }
}

#[test]
fn http_load_counts_only_matching_votes() {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    listener.set_nonblocking(true).unwrap();
    let url = format!("http://{}", listener.local_addr().unwrap());
    let server = std::thread::spawn(move || {
        let key = KeyPair::from_py_seed(b"fake-bench-witness");
        for i in 0..5 {
            let (path, body, reader) = request(accept_with_timeout(&listener));
            if i == 0 {
                assert_eq!(path, "/v0/info");
                respond(reader, br#"{"ok":{"constellation":"c"}}"#);
                continue;
            }
            assert_eq!(path, "/v0/spend");
            let payload = parse(&body).unwrap();
            let req = payload.get("request").unwrap();
            let sigil = req.get("sigil").and_then(Json::as_str).unwrap();
            let tid = transition_id(req.get("header").unwrap());
            let response = match i {
                1 => format!(
                    "{{\"ok\":{}}}",
                    vote(&key, "c", sigil, 0, &tid, 1).canonical_string()
                ),
                2 => r#"{"error":"rejected","message":"no vote"}"#.to_string(),
                3 => "not JSON".to_string(),
                4 => format!(
                    "{{\"ok\":{}}}",
                    vote(&key, "c", sigil, 0, &"f".repeat(64), 1).canonical_string()
                ),
                _ => unreachable!(),
            };
            respond(reader, response.as_bytes());
        }
    });

    let output = Command::new(env!("CARGO_BIN_EXE_sigil-bench"))
        .args([
            "http",
            "--url",
            &url,
            "--n",
            "4",
            "--concurrency",
            "1",
            "--gen-threads",
            "1",
        ])
        .output()
        .unwrap();
    server.join().unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let result = parse(&output.stdout).unwrap();
    assert_eq!(result.get("n").and_then(Json::as_int), Some(4));
    assert_eq!(result.get("ok").and_then(Json::as_int), Some(1));
    assert_eq!(result.get("errors").and_then(Json::as_int), Some(3));
}

#[test]
fn http_load_sends_recorded_bodies_and_tallies_every_status() {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    listener.set_nonblocking(true).unwrap();
    let url = format!("http://{}", listener.local_addr().unwrap());
    let dir = std::env::temp_dir().join(format!("sigil-bench-bodies-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("bodies.jsonl");
    std::fs::write(
        &file,
        "{\"request\":{\"a\":1}}\n\n{\"request\":{\"a\":2}}\nnot json at all\n",
    )
    .unwrap();
    let server = std::thread::spawn(move || {
        // Each response closes the connection, so the client reconnects for the next request.
        for i in 0..4 {
            let (path, body, mut reader) = request(accept_with_timeout(&listener));
            assert_eq!(path, "/v0/spend");
            // Bodies are cycled in file order, empty lines skipped, and sent verbatim.
            let want: [&[u8]; 3] = [
                br#"{"request":{"a":1}}"#,
                br#"{"request":{"a":2}}"#,
                b"not json at all",
            ];
            assert_eq!(body, want[i % 3]);
            let (status, text) = match i {
                0 => ("200 OK", r#"{"ok":{}}"#),
                1 => ("403 Forbidden", r#"{"error":"rejected"}"#),
                2 => ("429 Too Many Requests", r#"{"error":"rejected"}"#),
                _ => ("200 OK", r#"{"ok":{}}"#),
            };
            write!(
                reader.get_mut(),
                "HTTP/1.1 {status}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{text}",
                text.len()
            )
            .unwrap();
        }
    });
    let output = Command::new(env!("CARGO_BIN_EXE_sigil-bench"))
        .args([
            "http",
            "--url",
            &url,
            "--n",
            "4",
            "--concurrency",
            "1",
            "--bodies",
        ])
        .arg(&file)
        .output()
        .unwrap();
    server.join().unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let result = parse(&output.stdout).unwrap();
    assert_eq!(
        result.get("bench").and_then(Json::as_str),
        Some("http_load")
    );
    assert_eq!(result.get("completed").and_then(Json::as_int), Some(4));
    assert_eq!(result.get("io_errors").and_then(Json::as_int), Some(0));
    let statuses = result.get("statuses").unwrap();
    assert_eq!(statuses.get("200").and_then(Json::as_int), Some(2));
    assert_eq!(statuses.get("403").and_then(Json::as_int), Some(1));
    assert_eq!(statuses.get("429").and_then(Json::as_int), Some(1));
    assert!(result.get("bytes_out_per_request").is_some() && result.get("p99_ms").is_some());
}
