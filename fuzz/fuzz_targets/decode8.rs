// NONOS Operating System (AGPL-3.0-or-later)
//! Arbitrary bytes into the format 8 decoder at the attestation shape. It
//! never panics; whatever it accepts re-encodes to the same bytes, and
//! verifying it never panics.
#![no_main]

use libfuzzer_sys::fuzz_target;
use stark8::stark::{verify, FORMAT8};
use stark8::wire::{decode, encode};

#[path = "pin8.rs"]
mod pin8;

fuzz_target!(|data: &[u8]| {
    let p = pin8::pin();
    // Short inputs are spliced over the honest proof, so the decoder is reached
    // past its length check as well as refused by it.
    let mut bytes = data.to_vec();
    if data.len() < p.bytes.len() && data.len() >= 4 {
        let at = u32::from_le_bytes([data[0], data[1], data[2], data[3]]) as usize % p.bytes.len();
        bytes = p.bytes.clone();
        for (i, b) in data[4..].iter().enumerate() {
            if let Some(x) = bytes.get_mut(at + i) {
                *x = *b;
            }
        }
    }
    if let Some(proof) = decode(&bytes, &p.shape) {
        assert_eq!(encode(&proof), bytes, "one encoding per proof");
        let _ = verify(&p.air, &proof, &FORMAT8);
    }
});
