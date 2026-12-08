// NONOS Operating System (AGPL-3.0-or-later)
//! `nox_verify` as a WebAssembly module a page instantiates with nothing but
//! `WebAssembly.instantiate`: no bindings generator, no imports, these exports:
//!
//! ```text
//! nv_alloc(len) -> ptr              a buffer the page fills
//! nv_free(ptr, len)                 give it back
//! nv_verify(statement, proof_ptr, proof_len, words_ptr, n_words) -> code
//! nv_statement_words(statement) -> words, 0 for an unknown statement
//! nv_reason(buf_ptr, buf_len) -> len   why the last nv_verify refused, UTF-8
//! nv_verify_t1(proof_ptr, proof_len, words_ptr, n_words) -> code
//!                                   the T1 transfer, 80 words, module t1
//! nv_attest_words(root_ptr, ctx_ptr, ctx_len, kind, out_ptr) -> code
//!                                   the nine words of the attestation from a
//!                                   root (four u64) and the context bytes
//! nv_leaf(kind, digest_ptr, out_ptr) -> code      the leaf of a slot, four u64
//! nv_fold_tree(leaves_ptr, n, out_ptr) -> code     the root of a complete tree
//! nv_b3_reset() / nv_b3_update(ptr, len) / nv_b3_finish(out_ptr)
//!                                   BLAKE3 over a stream, one at a time
//! ```
//!
//! Statements: 1 the 36-word transfer, 2 the 37-word transfer with
//! `not_before`, 3 the 38-word claim, 4 the attestation (a kernel, capsule
//! or bootloader slot, nine words), 5 the 18-word activity claim. The code is 0 for a proof that
//! verifies, `Refusal::code` for one that does not, and 100 for an unknown
//! statement, a null buffer or a range past the module memory. Words are little-endian u64, one per public
//! word, the way a `BigUint64Array` lays them out.

pub mod attest;
pub mod hashing;
pub mod memory;
pub mod t1;

use nox_verify::statements::{ACTIVITY, ATTEST, CLAIM, NOT_BEFORE, TRANSFER};
use nox_verify::{verify_why, Statement};
use std::sync::Mutex;

pub(crate) const UNKNOWN: u32 = 100;

/// The last refusal's reason. A page runs one verification at a time.
static REASON: Mutex<&'static str> = Mutex::new("");

pub(crate) fn record(r: &'static str) {
    if let Ok(mut g) = REASON.lock() {
        *g = r;
    }
}

/// # Safety
/// `buf` is null or points to `len` writable bytes. Copies at most `len` bytes
/// of the last reason and returns its full length.
#[no_mangle]
pub unsafe extern "C" fn nv_reason(buf: *mut u8, len: usize) -> usize {
    let r = REASON.lock().map(|g| *g).unwrap_or("");
    let n = r.len().min(len);
    if !buf.is_null() && memory::inside(buf, n) {
        // SAFETY: the caller's contract gives `len` writable bytes at `buf`.
        unsafe { core::ptr::copy_nonoverlapping(r.as_ptr(), buf, n) };
    }
    r.len()
}

fn statement(id: u32) -> Option<&'static Statement> {
    match id {
        1 => Some(&TRANSFER),
        2 => Some(&NOT_BEFORE),
        3 => Some(&CLAIM),
        4 => Some(&ATTEST),
        5 => Some(&ACTIVITY),
        _ => None,
    }
}

#[no_mangle]
pub extern "C" fn nv_statement_words(id: u32) -> u32 {
    statement(id).map_or(0, |s| s.words as u32)
}

/// # Safety
/// `proof` points to `proof_len` readable bytes and `words` to `n_words`
/// readable u64s, both from `nv_alloc`, which aligns them to 8.
#[no_mangle]
pub unsafe extern "C" fn nv_verify(
    id: u32,
    proof: *const u8,
    proof_len: usize,
    words: *const u64,
    n_words: usize,
) -> u32 {
    let Some(st) = statement(id) else {
        record("unknown statement");
        return UNKNOWN;
    };
    if proof.is_null() || words.is_null() || (words as usize) % 8 != 0 {
        record("a null or misaligned buffer");
        return UNKNOWN;
    }
    if !crate::memory::inside(proof, proof_len) || !crate::memory::inside_words(words, n_words) {
        record("a buffer past memory");
        return UNKNOWN;
    }
    // SAFETY: non-null, and the caller's contract gives the lengths.
    let (p, w) = unsafe {
        (
            core::slice::from_raw_parts(proof, proof_len),
            core::slice::from_raw_parts(words, n_words),
        )
    };
    match verify_why(st, p, w) {
        Ok(()) => {
            record("");
            0
        }
        Err((r, why)) => {
            record(why);
            r.code()
        }
    }
}
