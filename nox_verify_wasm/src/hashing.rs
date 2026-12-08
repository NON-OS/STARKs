// NONOS Operating System (AGPL-3.0-or-later)

//! BLAKE3 over a page's bytes in pieces: `nv_b3_reset`, `nv_b3_update`,
//! `nv_b3_finish`.

use super::UNKNOWN;
use std::sync::Mutex;

/// The page's one BLAKE3 stream: reset, update chunk by chunk, finish.
static B3: Mutex<Option<blake3::Hasher>> = Mutex::new(None);

#[no_mangle]
pub extern "C" fn nv_b3_reset() {
    if let Ok(mut g) = B3.lock() {
        *g = Some(blake3::Hasher::new());
    }
}

/// # Safety
/// `ptr` points to `len` readable bytes, or is null with `len` 0.
#[no_mangle]
pub unsafe extern "C" fn nv_b3_update(ptr: *const u8, len: usize) -> u32 {
    if (ptr.is_null() && len != 0) || !crate::memory::inside(ptr, len) {
        return UNKNOWN;
    }
    let Ok(mut g) = B3.lock() else {
        return UNKNOWN;
    };
    let Some(h) = g.as_mut() else {
        return UNKNOWN;
    };
    if len != 0 {
        // SAFETY: `len` readable bytes by the caller's contract.
        h.update(unsafe { core::slice::from_raw_parts(ptr, len) });
    }
    0
}

/// # Safety
/// `out` points to 32 writable bytes. Ends the stream; 100 if none was begun.
#[no_mangle]
pub unsafe extern "C" fn nv_b3_finish(out: *mut u8) -> u32 {
    if out.is_null() || !crate::memory::inside(out, 32) {
        return UNKNOWN;
    }
    let Ok(mut g) = B3.lock() else {
        return UNKNOWN;
    };
    let Some(h) = g.take() else {
        return UNKNOWN;
    };
    // SAFETY: 32 writable bytes by the caller's contract.
    unsafe { core::ptr::copy_nonoverlapping(h.finalize().as_bytes().as_ptr(), out, 32) };
    0
}
