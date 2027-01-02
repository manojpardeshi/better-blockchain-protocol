//! The operator files both daemons read have one form each (docs/WIRE.md "Files").
//! `tests/config_file_cases.json` is the table the Python loaders are tested with
//! (`tests/test_config_files.py`), so a case added there holds both to it.

use sigil_witness::json::{parse, Json};
use sigil_witness::stamps::load_mint_checked;
use sigil_witness::{config, load_admin_token, load_key, load_registry, server};

const TABLE: &str = include_str!("../../../tests/config_file_cases.json");

fn content(case: &Json) -> Vec<u8> {
    match case.get("hex").and_then(Json::as_str) {
        Some(h) => hex::decode(h).unwrap(),
        None => case
            .get("text")
            .and_then(Json::as_str)
            .unwrap()
            .as_bytes()
            .to_vec(),
    }
}

/// Read `path` as the daemon does at start; a registry is judged by its form alone.
fn read(kind: &str, path: &str, data: &[u8]) -> Result<(), String> {
    match kind {
        "token" => load_admin_token(path).map(drop),
        "key" => load_key(path).map(drop),
        "public_key" => config::load(
            path,
            Some(config::MAX_SECRET_FILE),
            config::parse_public_key,
        )
        .map(drop),
        "stamp" => load_mint_checked(path, 512, false).map(drop),
        "registry" => {
            let form = config::load(path, None, config::parse_registry).map(drop);
            // `load_registry` refuses everything the form does (and bad chains, which are not
            // this table's subject).
            if form.is_err() {
                assert!(load_registry(path).is_err());
            }
            form
        }
        "desk" => config::parse_desk_config(data).map(drop),
        "bonds" => {
            if server::bonds_body(Some(path)) == b"{\"ok\":null}" {
                Err("not served".into())
            } else {
                Ok(())
            }
        }
        other => panic!("unknown kind {other}"),
    }
}

#[test]
fn every_case() {
    // A lone surrogate in a case's text cannot be parsed here: the table spells those with "\\u".
    let table = parse(TABLE.as_bytes()).unwrap();
    let path = std::env::temp_dir().join(format!("sigil-config-{}", std::process::id()));
    let path = path.to_str().unwrap();
    let mut wrong = Vec::new();
    for case in table.as_arr().unwrap() {
        let kind = case.get("kind").and_then(Json::as_str).unwrap();
        let name = case.get("name").and_then(Json::as_str).unwrap();
        let data = content(case);
        std::fs::write(path, &data).unwrap();
        let took = read(kind, path, &data).is_ok();
        if Some(&Json::Bool(took)) != case.get("ok") {
            wrong.push(format!(
                "{kind}: {name}: {}",
                if took { "taken" } else { "refused" }
            ));
        }
    }
    let _ = std::fs::remove_file(path);
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
