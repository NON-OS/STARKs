// NONOS Operating System (AGPL-3.0-or-later)
//! spec/transfer8 is what emit_transfer8 writes: the pinned transfer proof,
//! its words and its known answers regenerate byte for byte.

#[test]
fn the_pinned_transfer_proof_regenerates() {
    let dir = std::env::temp_dir().join(format!("transfer8-spec-{}", std::process::id()));
    let ok = std::process::Command::new(env!("CARGO_BIN_EXE_emit_transfer8"))
        .arg(&dir)
        .status()
        .unwrap();
    assert!(ok.success());
    let spec = concat!(env!("CARGO_MANIFEST_DIR"), "/../spec/transfer8");
    for f in ["proof.bin", "words.json", "kat.txt", "MANIFEST.md"] {
        let fresh = std::fs::read(dir.join(f)).unwrap();
        let pinned = std::fs::read(format!("{spec}/{f}")).unwrap();
        assert!(fresh == pinned, "{f}");
    }
    let _ = std::fs::remove_dir_all(dir);
}
