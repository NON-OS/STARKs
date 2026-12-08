// NONOS Operating System (AGPL-3.0-or-later)

//! The five ops of the device API, each over an NPW1 transfer or a proof.

use crate::{BAD_REQUEST, ENTROPY};
use air8::shield::air::TransferAir;
use air8::shield::check::{check, wipe};
use air8::shield::input::{parse, Transfer};
use air8::shield::layout::public::WORDS;
use air8::shield::trace::trace;
use alloc::vec::Vec;
use stark8::hash::Keccak25;
use stark8::stark::{prove_with, verify_with, T1};
use stark8::wire::{decode_compact, encode_compact};

const PROVER_REFUSED: u32 = 10;

fn le(words: impl IntoIterator<Item = u64>) -> Vec<u8> {
    words.into_iter().flat_map(u64::to_le_bytes).collect()
}

/// `f` on the checked transfer in `npw`, the witness wiped after.
fn with(npw: &[u8], f: impl FnOnce(&Transfer) -> (u32, Vec<u8>)) -> (u32, Vec<u8>) {
    let Some(mut t) = parse(npw) else {
        return (1, Vec::new());
    };
    let out = match check(&t) {
        Ok(()) => f(&t),
        Err(r) => (r.code(), Vec::new()),
    };
    wipe(&mut t.w);
    out
}

fn prove(t: &Transfer, entropy: &[u8]) -> (u32, Vec<u8>) {
    let Some(air) = TransferAir::new(&t.w.words()) else {
        return (PROVER_REFUSED, Vec::new());
    };
    let mut cols = trace(&t.w);
    let proof = prove_with::<Keccak25, _>(&air, &cols, &T1, entropy);
    cols.iter_mut()
        .flatten()
        .for_each(|x| *x = stark8::Fp::ZERO);
    match proof
        .ok()
        .and_then(|p| encode_compact::<Keccak25, _>(&air, &T1, &p))
    {
        Some(bytes) => (0, bytes),
        None => (PROVER_REFUSED, Vec::new()),
    }
}

fn verify(body: &[u8]) -> (u32, Vec<u8>) {
    let Some((w, proof)) = body.split_at_checked(8 * WORDS) else {
        return (BAD_REQUEST, Vec::new());
    };
    let words: Vec<u64> = w
        .chunks_exact(8)
        .map(|c| u64::from_le_bytes([c[0], c[1], c[2], c[3], c[4], c[5], c[6], c[7]]))
        .collect();
    let ok = TransferAir::new(&words).is_some_and(|air| {
        decode_compact::<Keccak25, _>(proof, &air, &T1)
            .is_some_and(|p| verify_with::<Keccak25, _>(&air, &p, &T1).is_ok())
    });
    (u32::from(!ok), Vec::new())
}

/// The status and body of op `op` on `body`.
pub fn run(op: u16, body: &mut [u8]) -> (u32, Vec<u8>) {
    match op {
        1 => with(body, |_| (0, Vec::new())),
        2 => with(body, |t| (0, le(t.w.words()))),
        3 => with(body, |t| {
            (0, le((0..2).flat_map(|i| t.w.nf(i).map(|x| x.value()))))
        }),
        4 => match body.split_at_checked(ENTROPY) {
            Some((seed, npw)) => with(npw, |t| prove(t, seed)),
            None => (BAD_REQUEST, Vec::new()),
        },
        5 => verify(body),
        _ => (BAD_REQUEST, Vec::new()),
    }
}
