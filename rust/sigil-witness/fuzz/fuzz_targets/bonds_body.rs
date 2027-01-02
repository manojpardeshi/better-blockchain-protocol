//! `GET /v0/bonds` reads the operator's bonds file with `server::bonds_body`: the bytes are
//! served verbatim inside `{"ok": ...}` if they are a JSON object within the size limit, else
//! `{"ok":null}`. The file is semi-trusted (an operator's, but never interpreted by the
//! witness), so: no panic on any bytes, the answer is always one JSON object with an `ok`
//! member, and a served document is byte-for-byte the file's content with surrounding
//! whitespace (the five bytes the reference strips) removed.
#![no_main]
use libfuzzer_sys::fuzz_target;
use sigil_witness::json::{parse, Json};
use sigil_witness::server::bonds_body;

fn dir() -> std::path::PathBuf {
    let base = if std::path::Path::new("/dev/shm").is_dir() {
        "/dev/shm".into()
    } else {
        std::env::temp_dir()
    };
    let d = base.join(format!("sigil-fuzz-bonds-{}", std::process::id()));
    let _ = std::fs::create_dir_all(&d);
    d
}

fuzz_target!(|data: &[u8]| {
    let d = dir();
    let f = d.join("bonds.json");
    std::fs::write(&f, data).unwrap();
    let out = bonds_body(f.to_str());
    let v = parse(&out).expect("the bonds reply is JSON");
    let ok = v.get("ok").expect("ok member");
    match ok {
        Json::Null => {}
        Json::Obj(_) => {
            let ws = |c: &u8| matches!(c, b' ' | b'\t' | b'\n' | b'\r' | 0x0c);
            let start = data.iter().position(|c| !ws(c)).unwrap_or(data.len());
            let end = data.iter().rposition(|c| !ws(c)).map_or(start, |i| i + 1);
            let mut want = b"{\"ok\":".to_vec();
            want.extend_from_slice(&data[start..end]);
            want.push(b'}');
            assert_eq!(out, want, "served bytes differ from the file");
        }
        other => panic!(
            "bonds reply ok is neither null nor an object: {}",
            other.canonical_string()
        ),
    }
    // A missing path and no path both mean no document.
    assert_eq!(bonds_body(None), b"{\"ok\":null}");
    assert_eq!(bonds_body(d.join("absent").to_str()), b"{\"ok\":null}");
});
