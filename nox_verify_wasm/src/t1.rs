// NONOS Operating System (AGPL-3.0-or-later)

//! The T1 transfer (format 8 at the T1 set, `spec/t1`, 80 public words) for a
//! page, with the verifier the on-chain verifiers are generated against:
//!
//! ```text
//! nv_verify_t1(proof_ptr, proof_len, words_ptr, n_words) -> code
//! ```
//!
//! 0 verified; 1 not a T1 proof (it does not decode); 2 decoded and refused;
//! 100 a null or misaligned buffer, or words that are not a T1 statement.
//! `nv_reason` gives the reason of the last refusal.

use air8::shield::air::TransferAir;
use stark8::hash::Keccak25;
use stark8::stark::{verify_with, T1};
use stark8::wire::decode_compact;

use crate::{record, UNKNOWN};

/// The proof against the public words, or the code and reason it is refused.
pub fn verify_t1(proof: &[u8], words: &[u64]) -> Result<(), (u32, &'static str)> {
    let air = TransferAir::new(words).ok_or((UNKNOWN, "not the public words of a T1 transfer"))?;
    let p = decode_compact::<Keccak25, _>(proof, &air, &T1).ok_or((1, "not a T1 proof"))?;
    verify_with::<Keccak25, _>(&air, &p, &T1).map_err(|_| (2, "refused by the T1 verifier"))
}

/// # Safety
/// `proof` points to `proof_len` readable bytes and `words` to `n_words`
/// readable, 8-byte aligned u64s, or either is null.
#[no_mangle]
pub unsafe extern "C" fn nv_verify_t1(
    proof: *const u8,
    proof_len: usize,
    words: *const u64,
    n_words: usize,
) -> u32 {
    if proof.is_null() || words.is_null() || (words as usize) % 8 != 0 {
        record("a null or misaligned buffer");
        return UNKNOWN;
    }
    if !crate::memory::inside(proof, proof_len) || !crate::memory::inside_words(words, n_words) {
        record("a buffer past memory");
        return UNKNOWN;
    }
    // SAFETY: non-null and aligned, and the contract of the caller gives the lengths.
    let (p, w) = unsafe {
        (
            core::slice::from_raw_parts(proof, proof_len),
            core::slice::from_raw_parts(words, n_words),
        )
    };
    match verify_t1(p, w) {
        Ok(()) => {
            record("");
            0
        }
        Err((code, why)) => {
            record(why);
            code
        }
    }
}

#[cfg(test)]
mod tests {
    use super::verify_t1;

    const PROOF: &[u8] = include_bytes!("../../spec/t1/proof.bin");
    const WORDS: &str = include_str!("../../spec/t1/words.json");

    fn words() -> Vec<u64> {
        let inner = WORDS
            .split('[')
            .nth(1)
            .and_then(|s| s.split(']').next())
            .expect("a list");
        inner
            .split(',')
            .map(|w| w.trim().parse().expect("a word"))
            .collect()
    }

    #[test]
    fn the_pinned_t1_proof_verifies_and_a_flip_does_not() {
        let w = words();
        assert_eq!(verify_t1(PROOF, &w), Ok(()));
        for at in [0, 100, PROOF.len() / 2, PROOF.len() - 1] {
            let mut p = PROOF.to_vec();
            p[at] ^= 1;
            assert!(verify_t1(&p, &w).is_err(), "flip at {at} accepted");
        }
        let mut changed = w.clone();
        changed[0] ^= 1;
        assert!(verify_t1(PROOF, &changed).is_err());
        assert_eq!(verify_t1(PROOF, &w[..79]).map_err(|e| e.0), Err(100));
    }
}
