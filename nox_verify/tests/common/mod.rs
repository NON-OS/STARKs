// NONOS Operating System (AGPL-3.0-or-later)

//! What the gate tests share: the pinned proofs, their words and statements.

#![allow(dead_code)]

#[allow(unused_imports)]
use nox_verify::statements::{ACTIVITY, ATTEST, CLAIM, NOT_BEFORE, TRANSFER};
#[allow(unused_imports)]
use nox_verify::{verify, Refusal, Statement};

pub const SPEC: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../spec");
pub const P: u64 = 0xFFFF_FFFF_0000_0001;

pub fn publics(path: &str) -> Vec<u64> {
    let s = std::fs::read_to_string(path).expect("pinned publics");
    let (a, b) = (s.find('[').expect("["), s.find(']').expect("]"));
    s[a + 1..b]
        .split(',')
        .map(|w| w.trim().parse().expect("a word"))
        .collect()
}

/// `(directory, proof file)` for every pinned proof of a set.
pub fn pinned(set: &str, file: &str) -> Vec<(String, Vec<u8>, Vec<u64>)> {
    let mut out = Vec::new();
    let mut dirs: Vec<_> = std::fs::read_dir(format!("{SPEC}/{set}"))
        .expect("pinned set")
        .filter_map(|e| e.ok())
        .map(|e| e.path())
        .filter(|p| p.join(file).exists())
        .collect();
    dirs.sort();
    for d in dirs {
        let proof = std::fs::read(d.join(file)).expect("proof");
        let words = publics(d.join("publics.json").to_str().expect("utf-8 path"));
        out.push((d.display().to_string(), proof, words));
    }
    assert!(!out.is_empty(), "no pinned proofs in {set}");
    out
}

pub fn sets() -> [(&'static Statement, &'static str, &'static str); 7] {
    [
        (&ACTIVITY, "activity", "proof.bin"),
        (&ACTIVITY, "wallet-vectors-activity", "proof.bin"),
        (&ATTEST, "attest", "proof.bin"),
        (&TRANSFER, "transfer", "proof.bin"),
        (&NOT_BEFORE, "not-before", "proof.bin"),
        (&CLAIM, "claim", "proof.bin"),
        (
            &NOT_BEFORE,
            "wallet-vectors-not-before",
            "proof-format7.bin",
        ),
    ]
}

pub fn copy(s: &Statement) -> Statement {
    Statement {
        program: s.program,
        program_hash: s.program_hash,
        periodic_root: s.periodic_root,
        shape: s.shape,
        extra_blowup_bits: s.extra_blowup_bits,
        points: s.points,
        words: s.words,
        max_proof_bytes: s.max_proof_bytes,
    }
}

/// Every quoted decimal in a file, in order.
pub fn quoted_words(text: &str) -> Vec<u64> {
    text.split('"')
        .skip(1)
        .step_by(2)
        .filter(|t| !t.is_empty() && t.bytes().all(|b| b.is_ascii_digit()))
        .map(|t| t.parse().expect("a word"))
        .collect()
}
