// NONOS Operating System (AGPL-3.0-or-later)
//! The honest format 8 attestation proof with up to eight byte flips the
//! fuzzer chooses. Anything that differs from the honest bytes is refused, by
//! the decoder or the verifier.
#![no_main]

use libfuzzer_sys::fuzz_target;
use stark8::stark::{verify, FORMAT8};
use stark8::wire::decode;

#[path = "pin8.rs"]
mod pin8;

fuzz_target!(|data: &[u8]| {
    let p = pin8::pin();
    let mut bytes = p.bytes.clone();
    for op in data.chunks_exact(5).take(8) {
        let at = u32::from_le_bytes([op[0], op[1], op[2], op[3]]) as usize % bytes.len();
        bytes[at] ^= op[4];
    }
    let accepted = decode(&bytes, &p.shape).is_some_and(|proof| verify(&p.air, &proof, &FORMAT8).is_ok());
    assert_eq!(accepted, bytes == p.bytes, "only the honest bytes verify");
});
