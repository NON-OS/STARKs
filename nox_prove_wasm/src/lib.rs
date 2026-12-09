// NONOS Operating System (AGPL-3.0-or-later)

//! The T1 transfer prover in WebAssembly, for a web page. The exports take
//! and return plain pointers into this module memory, so a page loads it with
//! `WebAssembly.instantiate` and no bindings toolchain.
//!
//! `np_prove_example` proves the pinned statement of `spec/t1` (the example
//! transfer of `air8::shield::fixture`, entropy `t1 transfer`) exactly as
//! `t1lab/src/bin/emit_t1_transfer.rs` does natively, so its bytes must equal
//! `spec/t1/proof.bin`.

// The wait and notify instructions of wasm atomics are a nightly library
// feature; only the threaded build, which needs nightly for build-std, uses them.
#![cfg_attr(
    all(feature = "threads", target_arch = "wasm32"),
    feature(stdarch_wasm_atomic_wait)
)]

extern crate alloc;

#[cfg(all(feature = "threads", target_arch = "wasm32"))]
pub mod pool;
pub mod phase;
pub mod witness;

use air8::shield::{air::TransferAir, fixture::example, trace::trace};
use alloc::vec::Vec;
use stark8::hash::Keccak25;
use stark8::keccak::{permute, permute_many, WAYS};
use stark8::stark::{prove_with_progress, T1};
use stark8::wire::encode_compact;

/// The pinned T1 proof of `spec/t1`, in the compact wire, or None if the
/// prover or the encoder refuses.
pub fn prove_example() -> Option<Vec<u8>> {
    let w = example();
    let air = TransferAir::new(&w.words())?;
    let proof = prove_with_progress::<Keccak25, _>(&air, &trace(&w), &T1, b"t1 transfer", &mut phase::at).ok()?;
    encode_compact::<Keccak25, _>(&air, &T1, &proof)
}

fn layout(len: usize) -> Option<core::alloc::Layout> {
    core::alloc::Layout::from_size_align(len, 8).ok()
}

/// `len` bytes of this module memory, aligned to 8, or null.
#[no_mangle]
pub extern "C" fn np_alloc(len: usize) -> *mut u8 {
    match layout(len) {
        // SAFETY: a nonzero size and a valid layout.
        Some(l) if len != 0 => unsafe { alloc::alloc::alloc(l) },
        _ => core::ptr::null_mut(),
    }
}

/// Frees what `np_alloc(len)` returned.
///
/// # Safety
/// `ptr` is null or the result of `np_alloc(len)`, not freed before.
#[no_mangle]
pub unsafe extern "C" fn np_free(ptr: *mut u8, len: usize) {
    if let (false, Some(l)) = (ptr.is_null() || len == 0, layout(len)) {
        // SAFETY: the caller contract: `ptr` is `np_alloc(len)` with this layout.
        unsafe { alloc::alloc::dealloc(ptr, l) }
    }
}

/// Proves the pinned statement and writes the proof to `out` if it fits in
/// `cap` bytes. Returns the length of the proof (more than `cap` means
/// nothing was written), or 0 if the prover refused.
///
/// # Safety
/// `out` is null or points to `cap` writable bytes.
#[no_mangle]
pub unsafe extern "C" fn np_prove_example(out: *mut u8, cap: usize) -> usize {
    let Some(p) = prove_example() else { return 0 };
    if !out.is_null() && p.len() <= cap {
        // SAFETY: the caller contract gives `cap` writable bytes at `out`,
        // and `p.len()` is at most `cap`.
        unsafe { core::ptr::copy_nonoverlapping(p.as_ptr(), out, p.len()) };
    }
    p.len()
}

/// 1 if the batched keccak-f of this build (SIMD128 in a build with it)
/// equals the scalar one on `rounds` pseudo-random batches, lane for lane.
#[no_mangle]
pub extern "C" fn np_keccak_check(rounds: u32) -> u32 {
    let mut x = 0x9E37_79B9_7F4A_7C15u64;
    for _ in 0..rounds {
        let mut s: [[u64; WAYS]; 25] = core::array::from_fn(|_| {
            core::array::from_fn(|_| {
                x = x
                    .wrapping_mul(6364136223846793005)
                    .wrapping_add(1442695040888963407);
                x
            })
        });
        let want: [[u64; 25]; WAYS] = core::array::from_fn(|j| {
            let mut one: [u64; 25] = core::array::from_fn(|i| s[i][j]);
            permute(&mut one);
            one
        });
        permute_many(&mut s);
        if (0..WAYS).any(|j| (0..25).any(|i| s[i][j] != want[j][i])) {
            return 0;
        }
    }
    1
}
