// NONOS Operating System (AGPL-3.0-or-later)

//! A user transfer proved from its NPW1 bytes (`air8::shield::input`). The
//! transfer is checked before any proving (`air8::shield::check`); the
//! parsed witness is wiped and the caller buffers of NPW1 bytes and of
//! entropy are zeroed before the export returns, proved or refused: the
//! entropy with the public proof gives the masks, so it is as secret as the
//! witness. Nothing is logged.

use air8::shield::air::TransferAir;
use air8::shield::check::{check, wipe};
use air8::shield::input::parse;
use air8::shield::trace::trace;
use alloc::vec::Vec;
use stark8::hash::Keccak25;
use stark8::stark::{prove_with_progress, ProveError, T1};
use stark8::wire::encode_compact;

/// The prover refused a transfer the check passed.
pub const PROVER_REFUSED: u32 = 10;

/// The proof of the transfer in `npw` with the ZK salts drawn from
/// `entropy`, or the refusal code.
pub fn prove_npw(npw: &[u8], entropy: &[u8]) -> Result<Vec<u8>, u32> {
    let mut t = parse(npw).ok_or(1u32)?;
    let out = (|| {
        check(&t).map_err(|r| r.code())?;
        let air = TransferAir::new(&t.w.words()).ok_or(PROVER_REFUSED)?;
        let mut cols = trace(&t.w);
        let proof = prove_with_progress::<Keccak25, _>(&air, &cols, &T1, entropy, &mut crate::phase::at);
        air8::shield::wipe::wipe_trace(&mut cols);
        let proof = proof.map_err(|e| if e == ProveError::Cancelled { crate::phase::CANCELLED } else { PROVER_REFUSED });
        encode_compact::<Keccak25, _>(&air, &T1, &proof?)
            .ok_or(PROVER_REFUSED)
    })();
    wipe(&mut t.w);
    out
}

/// Whether the `len` bytes at `ptr` lie inside this module memory. Memory
/// only grows, so a range inside it at entry stays inside it for the call.
fn inside(ptr: *const u8, len: usize) -> bool {
    #[cfg(target_arch = "wasm32")]
    let end = core::arch::wasm32::memory_size(0).saturating_mul(65536);
    #[cfg(not(target_arch = "wasm32"))]
    let end = usize::MAX;
    (ptr as usize).checked_add(len).is_some_and(|e| e <= end)
}

/// Zeroes `b` with volatile writes, so the stores are kept.
fn zero(b: &mut [u8]) {
    for x in b.iter_mut() {
        // SAFETY: `x` is a valid, exclusive byte of the caller buffer; a
        // volatile write keeps the store from being dropped.
        unsafe { core::ptr::write_volatile(x, 0) };
    }
}

/// Proves the NPW1 transfer at `npw` (`npw_len` bytes) with the ZK salts
/// drawn from the `entropy_len` bytes at `entropy` (16 to 64). They must come
/// from `crypto.getRandomValues`, fresh for each proof: the proof hides the
/// witness only if they are secret and never reused. Returns the proof length, its
/// bytes written to `out` if it fits in `cap`; or minus the refusal code.
/// The `npw_len` bytes at `npw` and the `entropy_len` bytes at `entropy`
/// are zeroed in every case where they lie in memory; a range past memory,
/// for any argument, is refused before anything is proved, and a buffer past
/// memory is left alone.
///
/// # Safety
/// `npw` points to `npw_len` writable bytes, `entropy` to `entropy_len`
/// writable bytes, and `out` is null or points to `cap` writable bytes.
#[no_mangle]
pub unsafe extern "C" fn np_prove_witness(
    npw: *mut u8,
    npw_len: usize,
    entropy: *mut u8,
    entropy_len: usize,
    out: *mut u8,
    cap: usize,
) -> i32 {
    if npw.is_null() || !inside(npw, npw_len) {
        return -1;
    }
    // SAFETY: `npw_len` bytes at `npw` lie in memory (checked above), and
    // the caller contract gives them to this call alone.
    let input = unsafe { core::slice::from_raw_parts_mut(npw, npw_len) };
    let in_memory = !entropy.is_null() && inside(entropy, entropy_len);
    let seed: &mut [u8] = if in_memory {
        // SAFETY: `entropy_len` bytes at `entropy` lie in memory (checked by
        // `in_memory`), and the caller contract gives them to this call alone.
        unsafe { core::slice::from_raw_parts_mut(entropy, entropy_len) }
    } else {
        &mut []
    };
    if !in_memory || !(16..=64).contains(&entropy_len) || (!out.is_null() && !inside(out, cap)) {
        zero(input);
        zero(seed);
        return -1;
    }
    let got = prove_npw(input, seed);
    zero(input);
    zero(seed);
    match got {
        Ok(p) => {
            if !out.is_null() && p.len() <= cap {
                // SAFETY: `out` has `cap` writable bytes and `p.len() <= cap`.
                unsafe { core::ptr::copy_nonoverlapping(p.as_ptr(), out, p.len()) };
            }
            p.len() as i32
        }
        Err(code) => -(code as i32),
    }
}
