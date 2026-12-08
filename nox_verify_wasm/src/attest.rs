// NONOS Operating System (AGPL-3.0-or-later)

//! The attestation's public words, a slot's leaf and a complete tree's root,
//! from the bytes a page holds.

use super::UNKNOWN;
use crate::memory::{inside, inside_words};

/// # Safety
/// `root` points to 4 readable u64s, `ctx` to `ctx_len` readable bytes (or is
/// null with `ctx_len` 0), `out` to 9 writable u64s; the u64 buffers from
/// `nv_alloc`. Returns 0 and fills `out`, or 100 for a kind never proven, a
/// root word not below p, or a null or misaligned buffer.
#[no_mangle]
pub unsafe extern "C" fn nv_attest_words(
    root: *const u64,
    ctx: *const u8,
    ctx_len: usize,
    kind: u32,
    out: *mut u64,
) -> u32 {
    if root.is_null() || out.is_null() || (root as usize) % 8 != 0 || (out as usize) % 8 != 0 {
        return UNKNOWN;
    }
    if ctx.is_null() && ctx_len != 0 {
        return UNKNOWN;
    }
    let ranges = inside_words(root, 4) && inside_words(out, 9) && inside(ctx, ctx_len);
    if !ranges {
        return UNKNOWN;
    }
    // SAFETY: non-null and aligned, and the caller's contract gives the lengths.
    let (r, c) = unsafe {
        (
            core::slice::from_raw_parts(root, 4),
            if ctx_len == 0 {
                &[][..]
            } else {
                core::slice::from_raw_parts(ctx, ctx_len)
            },
        )
    };
    let Some(w) = nox_verify::attest::words([r[0], r[1], r[2], r[3]], c, kind as u64) else {
        return UNKNOWN;
    };
    // SAFETY: `out` holds 9 writable u64s by the caller's contract.
    unsafe { core::ptr::copy_nonoverlapping(w.as_ptr(), out, 9) };
    0
}

/// # Safety
/// `digest` points to 32 readable bytes, `out` to 4 writable, aligned u64s.
#[no_mangle]
pub unsafe extern "C" fn nv_leaf(kind: u32, digest: *const u8, out: *mut u64) -> u32 {
    if digest.is_null() || out.is_null() || (out as usize) % 8 != 0 {
        return UNKNOWN;
    }
    if !inside(digest, 32) || !inside_words(out, 4) {
        return UNKNOWN;
    }
    // SAFETY: 32 readable bytes by the caller's contract.
    let d: [u8; 32] = unsafe { core::ptr::read_unaligned(digest as *const [u8; 32]) };
    let l = nox_verify::attest::leaf(kind as u64, &d);
    // SAFETY: 4 writable u64s by the caller's contract.
    unsafe { core::ptr::copy_nonoverlapping(l.as_ptr(), out, 4) };
    0
}

/// # Safety
/// `leaves` points to `4 * n` readable, aligned u64s, `out` to 4 writable,
/// aligned u64s. Returns 0, or 100 for a count that is not a power of two up
/// to 2^16, a word not below p, or a bad buffer.
#[no_mangle]
pub unsafe extern "C" fn nv_fold_tree(leaves: *const u64, n: usize, out: *mut u64) -> u32 {
    if leaves.is_null() || out.is_null() || (leaves as usize) % 8 != 0 || (out as usize) % 8 != 0 {
        return UNKNOWN;
    }
    if n == 0 || n > 1 << 16 {
        return UNKNOWN;
    }
    if !inside_words(leaves, 4 * n) || !inside_words(out, 4) {
        return UNKNOWN;
    }
    // SAFETY: `4 * n` readable u64s by the caller's contract; n is bounded above.
    let flat = unsafe { core::slice::from_raw_parts(leaves, 4 * n) };
    let quads: Vec<[u64; 4]> = flat
        .chunks_exact(4)
        .map(|c| [c[0], c[1], c[2], c[3]])
        .collect();
    let Some(root) = nox_verify::attest::fold_tree(&quads) else {
        return UNKNOWN;
    };
    // SAFETY: 4 writable u64s by the caller's contract.
    unsafe { core::ptr::copy_nonoverlapping(root.as_ptr(), out, 4) };
    0
}
