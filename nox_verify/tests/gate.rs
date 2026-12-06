// NONOS Operating System (AGPL-3.0-or-later)

//! The attestation gate over both formats: each format's pinned proof passes a
//! gate that requires it and is refused by a gate that requires the other,
//! the two sharing the same nine words; format 7's acceptance through the gate
//! is exactly `verify` with the attestation statement; and a proof naming no
//! format is refused.

mod common;

use common::*;
use nox_verify::gate::{format_of, verify_attestation, Format, Refusal};
use nox_verify::statements::ATTEST;

fn slot(dir: &str, s: &str) -> (Vec<u8>, Vec<u64>) {
    let proof = std::fs::read(format!("{SPEC}/{dir}/{s}/proof.bin")).expect("a pinned proof");
    (proof, publics(&format!("{SPEC}/{dir}/{s}/publics.json")))
}

#[test]
fn each_format_passes_its_own_gate() {
    for s in ["kernel", "capsule", "bootloader"] {
        let (p7, w7) = slot("attest", s);
        let (p8, w8) = slot("attest8", s);
        assert_eq!(w7, w8, "{s}: both formats state the same words");
        assert_eq!(format_of(&p7), Some(Format::Seven));
        assert_eq!(format_of(&p8), Some(Format::Eight));
        assert_eq!(verify_attestation(Format::Seven, &p7, &w7), Ok(()), "{s}");
        assert_eq!(verify_attestation(Format::Eight, &p8, &w8), Ok(()), "{s}");
    }
}

#[test]
fn no_gate_accepts_the_other_format() {
    for s in ["kernel", "capsule", "bootloader"] {
        let (p7, w) = slot("attest", s);
        let (p8, _) = slot("attest8", s);
        assert_eq!(verify_attestation(Format::Eight, &p7, &w), Err(Refusal::Format), "{s}: format 7 under 8");
        assert_eq!(verify_attestation(Format::Seven, &p8, &w), Err(Refusal::Format), "{s}: format 8 under 7");
    }
}

#[test]
fn format_seven_through_the_gate_is_format_seven() {
    for s in ["kernel", "capsule", "bootloader"] {
        let (p7, w) = slot("attest", s);
        let mut bad = p7.clone();
        let at = bad.len() / 2;
        bad[at] ^= 1;
        for proof in [&p7, &bad] {
            let direct = nox_verify::verify(&ATTEST, proof, &w);
            assert_eq!(verify_attestation(Format::Seven, proof, &w), direct.map_err(Refusal::Seven), "{s}");
        }
    }
}

#[test]
fn a_proof_naming_no_format_is_refused() {
    let (mut p8, w) = slot("attest8", "kernel");
    p8[3] = b'9';
    assert_eq!(format_of(&p8), None);
    assert_eq!(verify_attestation(Format::Eight, &p8, &w), Err(Refusal::Format));
    assert_eq!(verify_attestation(Format::Seven, &[], &w), Err(Refusal::Format));
}
