//! `GET /v0/bonds` serves the operator's signed document byte for byte, or `null`
//! (docs/design/BONDS.md 3.2). The Python daemon must return the same bytes for the same file
//! (tests/test_bonds_wire.py::test_python_and_rust_serve_identical_bytes).

use sigil_witness::server::{bonds_body, MAX_BONDS_FILE};

fn tmp(name: &str) -> String {
    let dir = std::env::temp_dir().join(format!(
        "sigil-bonds-{}-{}",
        std::process::id(),
        rand::random::<u64>()
    ));
    std::fs::create_dir_all(&dir).unwrap();
    dir.join(name).to_string_lossy().into_owned()
}

#[test]
fn serves_the_file_byte_for_byte_inside_ok() {
    let path = tmp("bonds.json");
    std::fs::write(&path, "  {\"manifest\": {\"seq\": 1},\n \"sig\": \"ab\"}\n").unwrap();
    assert_eq!(
        bonds_body(Some(&path)),
        b"{\"ok\":{\"manifest\": {\"seq\": 1},\n \"sig\": \"ab\"}}".to_vec()
    );
    // The file is re-read on every call.
    std::fs::write(&path, "{\"manifest\":{\"seq\":2},\"sig\":\"cd\"}").unwrap();
    assert_eq!(
        bonds_body(Some(&path)),
        b"{\"ok\":{\"manifest\":{\"seq\":2},\"sig\":\"cd\"}}".to_vec()
    );
}

#[test]
fn serves_null_without_a_usable_file() {
    let null = b"{\"ok\":null}".to_vec();
    assert_eq!(bonds_body(None), null);
    assert_eq!(bonds_body(Some(&tmp("missing.json"))), null);
    let path = tmp("bad.json");
    for junk in ["", "not json", "[1,2]", "7", "{\"a\":"] {
        std::fs::write(&path, junk).unwrap();
        assert_eq!(bonds_body(Some(&path)), null, "{junk:?}");
    }
    std::fs::write(
        &path,
        format!("{{\"pad\":\"{}\"}}", "x".repeat(MAX_BONDS_FILE)),
    )
    .unwrap();
    assert_eq!(bonds_body(Some(&path)), null, "over the size cap");
}
