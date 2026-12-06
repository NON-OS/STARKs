// NONOS Operating System (AGPL-3.0-or-later)
//! Every pinned format 8 attestation proof verifies through the gate's entry
//! point with its words, which equal format 7's for the same slot; each is
//! refused with a word moved, a byte flipped, a byte cut or another slot's
//! words.

use nox_verify::format8::{proof_bytes, verify_attestation, Refusal};

const SPEC: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../spec");
const SLOTS: [&str; 3] = ["kernel", "capsule", "bootloader"];

fn words(dir: &str) -> Vec<u64> {
    let s = std::fs::read_to_string(format!("{SPEC}/{dir}/publics.json")).expect("publics");
    let inner = s
        .split('[')
        .nth(1)
        .and_then(|t| t.split(']').next())
        .expect("a list");
    inner
        .split(',')
        .map(|w| w.trim().parse().expect("a word"))
        .collect()
}

fn proof(slot: &str) -> Vec<u8> {
    std::fs::read(format!("{SPEC}/attest8/{slot}/proof.bin")).expect("proof")
}

#[test]
fn every_pinned_proof_verifies_and_states_format_7s_words() {
    for slot in SLOTS {
        let w = words(&format!("attest8/{slot}"));
        assert_eq!(w, words(&format!("attest/{slot}")), "{slot}");
        assert_eq!(proof(slot).len(), proof_bytes());
        assert_eq!(verify_attestation(&proof(slot), &w), Ok(()), "{slot}");
    }
}

#[test]
fn each_is_refused_when_anything_moves() {
    for (i, slot) in SLOTS.iter().enumerate() {
        let (p, w) = (proof(slot), words(&format!("attest8/{slot}")));
        let other = words(&format!("attest8/{}", SLOTS[(i + 1) % 3]));
        assert!(verify_attestation(&p, &other).is_err());
        for k in 0..9 {
            let mut moved = w.clone();
            moved[k] = if k == 8 {
                [1, 3, 0][i]
            } else {
                (moved[k] + 1) % 0xFFFF_FFFF_0000_0001
            };
            assert!(verify_attestation(&p, &moved).is_err(), "{slot} word {k}");
        }
        let mut flipped = p.clone();
        flipped[p.len() / 2] ^= 1;
        assert!(verify_attestation(&flipped, &w).is_err());
        assert_eq!(
            verify_attestation(&p[..p.len() - 1], &w),
            Err(Refusal::Encoding)
        );
        assert_eq!(verify_attestation(&p, &w[..8]), Err(Refusal::Words));
        let mut pad = w.clone();
        pad[8] = 2;
        assert_eq!(verify_attestation(&p, &pad), Err(Refusal::Words));
    }
}
