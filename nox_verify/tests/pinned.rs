// NONOS Operating System (AGPL-3.0-or-later)

//! Every pinned proof verifies through the program image, and every change a
//! gate must refuse is refused: a public word moved, a byte flipped, the wrong
//! statement, a word count or value out of range, a length out of bounds.

mod common;

#[allow(unused_imports)]
use common::*;
#[allow(unused_imports)]
use nox_verify::statements::{ACTIVITY, ATTEST, CLAIM, NOT_BEFORE, TRANSFER};
#[allow(unused_imports)]
use nox_verify::{verify, Refusal, Statement};

#[test]
fn every_pinned_proof_verifies_through_its_image() {
    for (st, set, file) in sets() {
        for (name, proof, words) in pinned(set, file) {
            assert_eq!(verify(st, &proof, &words), Ok(()), "{name}");
        }
    }
}

#[test]
fn a_moved_public_word_is_refused() {
    for (st, set, file) in sets() {
        for (name, proof, words) in pinned(set, file) {
            let last = words.len() - 1;
            for i in [0, 4, 8, 16, 24, 25, 26, 28, 32, last]
                .into_iter()
                .filter(|&i| i <= last)
            {
                let mut w = words.clone();
                w[i] = (w[i] + 1) % P;
                assert_eq!(
                    verify(st, &proof, &w),
                    Err(Refusal::Proof),
                    "{name} word {i}"
                );
            }
        }
    }
}

#[test]
fn a_flipped_byte_is_refused() {
    for (st, set, file) in sets() {
        for (name, proof, words) in pinned(set, file) {
            for at in [8, 40, 41, 200, 5_000, proof.len() / 2, proof.len() - 5] {
                let mut p = proof.clone();
                p[at] ^= 0x01;
                assert!(verify(st, &p, &words).is_err(), "{name} byte {at}");
            }
        }
    }
}

#[test]
fn a_proof_is_refused_under_another_statement() {
    let (_, tr, w36) = pinned("transfer", "proof.bin").remove(0);
    let (_, nb, w37) = pinned("not-before", "proof.bin").remove(0);
    let (_, cl, w38) = pinned("claim", "proof.bin").remove(0);
    assert_eq!(verify(&NOT_BEFORE, &tr, &w36), Err(Refusal::Header));
    assert_eq!(verify(&TRANSFER, &nb, &w37), Err(Refusal::Header));
    assert_eq!(verify(&NOT_BEFORE, &cl, &w38), Err(Refusal::Header));
    assert_eq!(verify(&CLAIM, &nb, &w37), Err(Refusal::Header));
    let (_, at, w9) = pinned("attest", "proof.bin").remove(0);
    assert_eq!(verify(&TRANSFER, &at, &w9), Err(Refusal::Header));
    assert_eq!(verify(&ATTEST, &nb, &w37), Err(Refusal::Header));
    let (_, ac, w14) = pinned("activity", "proof.bin").remove(0);
    assert_eq!(verify(&CLAIM, &ac, &w14), Err(Refusal::Header));
    assert_eq!(verify(&ATTEST, &ac, &w14), Err(Refusal::Header));
    assert_eq!(verify(&ACTIVITY, &cl, &w38), Err(Refusal::Header));
    assert_eq!(verify(&ACTIVITY, &at, &w9), Err(Refusal::Header));
}

/// A slot's proof under another kind, another context or another root: the
/// three things a gate computes, each moved alone.
#[test]
fn an_attestation_is_refused_for_another_kind_context_or_root() {
    for (name, proof, words) in pinned("attest", "proof.bin") {
        let kind = words[8];
        for other in [0u64, 1, 3].into_iter().filter(|&k| k != kind) {
            let mut w = words.clone();
            w[8] = other;
            assert_eq!(
                verify(&ATTEST, &proof, &w),
                Err(Refusal::Proof),
                "{name} as kind {other}"
            );
        }
        for i in 0..8 {
            let mut w = words.clone();
            w[i] = (w[i] + 1) % P;
            assert_eq!(
                verify(&ATTEST, &proof, &w),
                Err(Refusal::Proof),
                "{name} word {i}"
            );
        }
    }
}

#[test]
fn the_wrong_word_count_or_a_word_above_p_is_refused() {
    let (_, proof, words) = pinned("not-before", "proof.bin").remove(0);
    assert_eq!(
        verify(&NOT_BEFORE, &proof, &words[..36]),
        Err(Refusal::Publics)
    );
    let mut longer = words.clone();
    longer.push(0);
    assert_eq!(verify(&NOT_BEFORE, &proof, &longer), Err(Refusal::Publics));
    let mut high = words.clone();
    high[3] = P;
    assert_eq!(verify(&NOT_BEFORE, &proof, &high), Err(Refusal::Publics));
}

#[test]
fn lengths_out_of_bounds_are_refused() {
    let (_, proof, words) = pinned("not-before", "proof.bin").remove(0);
    assert_eq!(
        verify(&NOT_BEFORE, &proof[..39], &words),
        Err(Refusal::Length)
    );
    assert_eq!(
        verify(&NOT_BEFORE, &proof[..proof.len() - 1], &words),
        Err(Refusal::Encoding)
    );
    let mut long = proof.clone();
    long.resize(NOT_BEFORE.max_proof_bytes + 1, 0);
    assert_eq!(verify(&NOT_BEFORE, &long, &words), Err(Refusal::Length));
    let mut trailing = proof.clone();
    trailing.push(0);
    assert_eq!(
        verify(&NOT_BEFORE, &trailing, &words),
        Err(Refusal::Encoding)
    );
}
