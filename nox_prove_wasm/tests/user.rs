// NONOS Operating System (AGPL-3.0-or-later)

//! The NPW1 export on the golden vectors of spec/t1-user: the user transfer
//! proves to its proof.bin from the golden entropy, and every invalid
//! witness is refused with the code its file name carries.

use nox_prove_wasm::witness::{np_prove_witness, prove_npw};

const DIR: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../spec/t1-user");
const ENTROPY: &[u8] = b"t1 user golden vector";

#[test]
fn the_user_witness_proves_to_the_golden_proof() {
    let npw = std::fs::read(format!("{DIR}/witness.npw")).expect("witness");
    let want = std::fs::read(format!("{DIR}/proof.bin")).expect("proof");
    assert!(prove_npw(&npw, ENTROPY).expect("proves") == want);
}

#[test]
fn each_invalid_witness_is_refused_with_its_code_and_zeroed() {
    let mut seen = 0;
    for e in std::fs::read_dir(format!("{DIR}/invalid")).expect("invalid/") {
        let path = e.expect("entry").path();
        let name = path
            .file_name()
            .and_then(|n| n.to_str())
            .expect("name")
            .to_owned();
        let code: i32 = name
            .split('-')
            .next()
            .and_then(|c| c.parse().ok())
            .expect("a code");
        let mut npw = std::fs::read(&path).expect("read");
        let mut entropy = ENTROPY.to_vec();
        let mut out = vec![0u8; 1 << 17];
        // SAFETY: each pointer and length comes from a live buffer here.
        let got = unsafe {
            np_prove_witness(
                npw.as_mut_ptr(),
                npw.len(),
                entropy.as_mut_ptr(),
                entropy.len(),
                out.as_mut_ptr(),
                out.len(),
            )
        };
        assert_eq!(got, -code, "{name}");
        assert!(npw.iter().all(|&b| b == 0), "{name}: the input is zeroed");
        assert!(
            entropy.iter().all(|&b| b == 0),
            "{name}: the entropy is zeroed"
        );
        seen += 1;
    }
    assert_eq!(seen, 7);
}

#[test]
fn a_proved_witness_leaves_neither_its_bytes_nor_its_entropy() {
    // The entropy with the public proof gives every mask, so it is wiped
    // like the witness (NKA-2026-175).
    let mut npw = std::fs::read(format!("{DIR}/witness.npw")).expect("witness");
    let mut entropy = ENTROPY.to_vec();
    let mut out = vec![0u8; 1 << 17];
    // SAFETY: each pointer and length comes from a live buffer here.
    let got = unsafe {
        np_prove_witness(
            npw.as_mut_ptr(),
            npw.len(),
            entropy.as_mut_ptr(),
            entropy.len(),
            out.as_mut_ptr(),
            out.len(),
        )
    };
    let want = std::fs::read(format!("{DIR}/proof.bin")).expect("proof");
    assert_eq!(&out[..got as usize], &want[..]);
    assert!(npw.iter().all(|&b| b == 0), "the input is zeroed");
    assert!(entropy.iter().all(|&b| b == 0), "the entropy is zeroed");
}
