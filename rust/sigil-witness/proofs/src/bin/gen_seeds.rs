//! Write seed corpora for the byte-level fuzz targets.
//!
//!     cargo run --release --bin gen_seeds -- ../fuzz/corpus
//!
//! * `json_roundtrip/`: the inputs of tests/vectors.json "canonical" plus protocol messages;
//! * `witness_http_body/`: message sequences (spend, then releases and statuses) in the
//!   target's framing: method byte, body, 0x00 separator.

use std::fs;
use std::path::Path;

use sigil_witness::json::{obj, parse, Json};
use sigil_witness_proofs::checker::Checker;
use sigil_witness_proofs::world::{default_headers, ProofSpec, Src, UChoice, World};

fn write(dir: &Path, name: &str, bytes: &[u8]) {
    fs::create_dir_all(dir).expect("mkdir");
    fs::write(dir.join(name), bytes).expect("write");
}

fn main() {
    let out = std::env::args()
        .nth(1)
        .unwrap_or_else(|| "../fuzz/corpus".into());
    let out = Path::new(&out);
    let world = World::new(&default_headers());

    // json_roundtrip
    let jdir = out.join("json_roundtrip");
    let vectors = fs::read(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../tests/vectors.json"
    ))
    .expect("vectors.json");
    let v = parse(&vectors).expect("parse vectors");
    for (n, c) in v
        .get("canonical")
        .and_then(Json::as_arr)
        .expect("canonical")
        .iter()
        .enumerate()
    {
        if n % 7 == 0 {
            write(
                &jdir,
                &format!("vec{n}"),
                c.get("json")
                    .and_then(Json::as_str)
                    .expect("json")
                    .as_bytes(),
            );
        }
    }
    for (i, hi) in [0usize, 2, 4].iter().enumerate() {
        write(
            &jdir,
            &format!("req{i}"),
            world
                .spend_request(0, *hi, true, false)
                .canonical_string()
                .as_bytes(),
        );
    }

    // witness_http_body: spend a in t_hi, then a release with a valid proof, then status.
    let hdir = out.join("witness_http_body");
    for (k, hi) in [0usize, 2, 3, 4, 6].into_iter().enumerate() {
        let si = 0;
        let req = world.spend_request(si, hi, true, false);
        let mut c = Checker::new(&world);
        let _ = c.w.spend(&req);
        for (j, spec) in [
            ProofSpec {
                k: 0,
                seal: true,
                src: Src::Home,
                u: UChoice::Phantom,
                full: true,
                with_w0: false,
                wrong_parcel: false,
            },
            ProofSpec {
                k: 1,
                seal: false,
                src: Src::Home,
                u: UChoice::Phantom,
                full: true,
                with_w0: false,
                wrong_parcel: false,
            },
            ProofSpec {
                k: 0,
                seal: true,
                src: Src::Rogue,
                u: UChoice::Phantom,
                full: true,
                with_w0: false,
                wrong_parcel: false,
            },
        ]
        .iter()
        .enumerate()
        {
            let (sigil, proof) = c.build_release_proof(si, spec);
            let mut bytes = Vec::new();
            bytes.push(0u8);
            bytes.extend(obj([("request", req.clone())]).canonical());
            bytes.push(0);
            bytes.push(1);
            bytes.extend(obj([("sigil", Json::str(&sigil)), ("proof", proof)]).canonical());
            bytes.push(0);
            bytes.push(2);
            bytes.extend(obj([("sigil", Json::str(&sigil))]).canonical());
            let next = world.spend_request(si, 3, true, false);
            bytes.push(0);
            bytes.push(0);
            bytes.extend(obj([("request", next)]).canonical());
            write(&hdir, &format!("seq{k}-{j}"), &bytes);
        }
    }
    // server_router: operator calls on every listener config with each token, plain and encoded.
    let rdir = out.join("server_router");
    let mut n = 0;
    for cfg in 0u8..5 {
        let mut bytes = vec![cfg];
        for (sel, mask, auth, body) in [
            (9u8, 0u8, 1u8, &b"{}"[..]),
            (8, 0, 2, &[1, 0xab, 0xcd][..]),
            (8, 0x7f, 2, &b"{}"[..]),
            (10, 0x01, 1, &b"{}"[..]),
            (0, 0, 0, &b""[..]),
            (4, 0, 0, &b""[..]),
        ] {
            bytes.extend([1u8, sel, mask, auth]);
            bytes.extend(body);
            bytes.push(0xff);
        }
        // a GET of /v0/info and /v0/bonds
        bytes.extend([0u8, 0, 0, 0, 0xff, 0, 4, 0, 0]);
        write(&rdir, &format!("cfg{cfg}"), &bytes);
        n += 1;
    }
    let _ = n;

    // bonds_body: a document, a padded one, an array, junk.
    let bdir = out.join("bonds_body");
    for (name, b) in [
        (
            "doc",
            &br#"{"version":0,"bonds":[{"witness":"ab","amount":5}],"sig":"cd"}"#[..],
        ),
        ("padded", &b" \n\t{\"a\":{\"b\":[1,2,3]}}\r\n\x0c"[..]),
        ("array", &b"[1,2]"[..]),
        ("empty", &b""[..]),
        ("junk", &b"{\"a\":"[..]),
    ] {
        write(&bdir, name, b);
    }

    // store_open: rows `kind byte, key, 0x02, value`, separated by 0x01.
    let sdir = out.join("store_open");
    let rec =
        br#"{"gen":0,"tid":null,"header":null,"vote":null,"log":[],"votes":[],"abstain":false}"#;
    let mut rows: Vec<u8> = Vec::new();
    for (sel, key, val) in [
        (0u8, &b""[..], &br#""ab""#[..]),
        (1, b"", br#"["aa",0]"#),
        (2, b"", b"false"),
        (3, b"deadbeef", &rec[..]),
        (4, b"serial1", b"true"),
        (10, b"", b"3"),
        (
            12,
            b"",
            br#"{"role":"witness","pk":"ab","constellation":"cc","join":"genesis"}"#,
        ),
    ] {
        if !rows.is_empty() {
            rows.push(1);
        }
        rows.push(sel);
        rows.extend(key);
        rows.push(2);
        rows.extend(val);
    }
    write(&sdir, "all_kinds", &rows);
    write(&sdir, "bad_record", b"\x03abc\x02{\"gen\":\"x\"}");
    eprintln!("seeds written under {}", out.display());
}
