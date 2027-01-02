//! The file-flush helpers on the real filesystem, nothing mocked. They run in the macOS CI job too:
//! there `File::sync_all` and `File::sync_data` are std's `fcntl(F_FULLFSYNC)`, so this is the check
//! that the kernel accepts the flush for a file and for a directory (docs/VERIFICATION.md section 4d).

use std::os::unix::fs::PermissionsExt;

use sigil_witness::{sync_parent_dir, write_private, write_private_new};

fn scratch(tag: &str) -> std::path::PathBuf {
    let p = std::env::temp_dir().join(format!(
        "sigil-flush-{tag}-{}-{}",
        std::process::id(),
        rand::random::<u64>()
    ));
    std::fs::create_dir_all(&p).unwrap();
    p
}

#[test]
fn private_files_are_written_whole_exclusively_and_flushed() {
    let dir = scratch("priv");
    let new = dir.join("key.json");
    let new = new.to_str().unwrap();
    write_private_new(new, b"{\"seed\":\"00\"}").unwrap();
    assert_eq!(std::fs::read(new).unwrap(), b"{\"seed\":\"00\"}");
    assert_eq!(
        std::fs::metadata(new).unwrap().permissions().mode() & 0o777,
        0o600
    );
    let again = write_private_new(new, b"other").unwrap_err();
    assert_eq!(again.kind(), std::io::ErrorKind::AlreadyExists);
    assert_eq!(std::fs::read(new).unwrap(), b"{\"seed\":\"00\"}");
    // no temporary file is left behind
    assert_eq!(std::fs::read_dir(&dir).unwrap().count(), 1);

    let over = dir.join("pub.json");
    let over = over.to_str().unwrap();
    write_private(over, b"one").unwrap();
    write_private(over, b"two").unwrap();
    assert_eq!(std::fs::read(over).unwrap(), b"two");
    sync_parent_dir(over);
    sync_parent_dir("relative-file-in-cwd");
    let _ = std::fs::remove_dir_all(&dir);
}
