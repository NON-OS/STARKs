// NONOS Operating System (AGPL-3.0-or-later)
//! The statement is bound: a public word moved, the proof replayed for
//! other statements, and every cut or extended encoding.

use super::{stream, tally, Pin};
use air8::shield::air::TransferAir;
use stark8::hash::Keccak25;
use stark8::stark::{verify_with, T1};
use stark8::wire::decode_compact;

pub fn run(pin: &Pin) -> usize {
    let (words, proof, bytes) = (&pin.words, &pin.proof, &pin.bytes);
    let mut rand = stream(0x9e37_79b9_7f4a_7c15);
    let mut bad = 0;

    // Each public word changed, the proof unchanged: the statement is bound.
    let edits: Vec<(usize, u64)> = (0..words.len())
        .flat_map(|i| [1u64, 2, 1 << 20, 1 << 40].map(|d| (i, words[i] ^ d)))
        .filter(|&(i, v)| {
            let mut w = words.clone();
            w[i] = v;
            TransferAir::new(&w).is_some()
        })
        .collect();
    bad += tally("tampered public input", edits.len(), |k| {
        let mut w = words.clone();
        w[edits[k].0] = edits[k].1;
        let other = TransferAir::new(&w).expect("in range");
        verify_with::<Keccak25, _>(&other, proof, &T1).is_ok()
    });

    // The valid proof replayed for other statements.
    let others: Vec<Vec<u64>> = (0..2000)
        .map(|_| words.iter().map(|_| rand() >> 16).collect::<Vec<u64>>())
        .filter(|w| TransferAir::new(w).is_some())
        .collect();
    bad += tally("replayed, other statement", others.len(), |k| {
        let other = TransferAir::new(&others[k]).expect("in range");
        verify_with::<Keccak25, _>(&other, proof, &T1).is_ok()
    });

    // Every proper prefix, and every length past the end.
    bad += tally("truncated or extended", bytes.len() + 64, |k| {
        let mut b = bytes.clone();
        if k < bytes.len() {
            b.truncate(k)
        } else {
            b.resize(k + 1, 0)
        }
        decode_compact::<Keccak25, _>(&b, &pin.air, &T1)
            .is_some_and(|p| verify_with::<Keccak25, _>(&pin.air, &p, &T1).is_ok())
    });
    bad
}
