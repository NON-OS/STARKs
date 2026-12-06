// NONOS Operating System (AGPL-3.0-or-later)

//! `nox_prove_ex`: `nox_prove` with progress reported to a callback and
//! cancellation read from a byte the caller owns, between the prover's phases.

use super::*;

/// A progress callback from C: the phase number (the order of `Phase`,
/// 0 to 10), the fraction of the proof done, and the caller's context.
pub type NoxProgress =
    Option<unsafe extern "C" fn(ctx: *mut core::ffi::c_void, phase: u32, fraction: f32)>;

struct Ctx(*mut core::ffi::c_void);
// SAFETY: the pointer is the caller's and only handed back to the caller's
// own callback; the caller's contract is that the callback may run on any
// thread.
unsafe impl Sync for Ctx {}

struct CancelByte(*const u8);
// SAFETY: the byte is only read, volatile, and the caller's contract keeps it
// alive for the call; a stale read only delays the stop by one phase.
unsafe impl Sync for CancelByte {}

/// Prove with the bundled cache, progress and cancellation.
///
/// Returns `NOX_OK` and sets `*out` to the proof JSON, or an error code and
/// sets `*out` to the reason. `cancel`, when not null, is polled between
/// phases: set the byte it points to nonzero to stop.
///
/// # Safety
/// Strings are NUL-terminated UTF-8; `entropy` and `cache` point to their
/// lengths in readable bytes; `cancel` is null or points to a byte that lives
/// for the call; `out` is writable; `progress`, when given, may be called
/// from any thread.
#[no_mangle]
#[allow(clippy::too_many_arguments)]
pub unsafe extern "C" fn nox_prove_ex(
    request: *const c_char,
    seed: *const c_char,
    entropy: *const u8,
    entropy_len: usize,
    cache: *const u8,
    cache_len: usize,
    progress: NoxProgress,
    ctx: *mut core::ffi::c_void,
    cancel: *const u8,
    out: *mut *mut c_char,
) -> i32 {
    if request.is_null() || seed.is_null() || entropy.is_null() || cache.is_null() || out.is_null()
    {
        return NOX_ERR_NULL;
    }
    // SAFETY: non-null, and the caller's contract gives the lengths.
    let (req, sd, ent, cch) = unsafe {
        (
            CStr::from_ptr(request).to_str(),
            CStr::from_ptr(seed).to_str(),
            core::slice::from_raw_parts(entropy, entropy_len),
            core::slice::from_raw_parts(cache, cache_len),
        )
    };
    let (Ok(req), Ok(sd)) = (req, sd) else {
        // SAFETY: `out` is non-null and writable.
        unsafe { *out = owned_c("the request or the seed is not UTF-8".to_string()) };
        return NOX_ERR_REQUEST;
    };
    let flag = core::sync::atomic::AtomicBool::new(false);
    let (ctx, cancel) = (&Ctx(ctx), &CancelByte(cancel));
    let report = |p: crate::Phase, f: f32| {
        let (ctx, cancel) = (ctx, cancel);
        if let Some(cb) = progress {
            // SAFETY: the caller's callback and context, per the contract.
            unsafe { cb(ctx.0, p as u32, f) };
        }
        // SAFETY: `cancel` is null or a live byte, per the contract.
        if !cancel.0.is_null() && unsafe { core::ptr::read_volatile(cancel.0) } != 0 {
            flag.store(true, core::sync::atomic::Ordering::Relaxed);
        }
    };
    let opts = crate::Options {
        cache: Some(cch),
        progress: Some(&report),
        cancel: Some(&flag),
    };
    let (rc, text) = match crate::prove_with(req, sd, ent, &opts) {
        Ok((proof, _)) => (NOX_OK, crate::to_json(&proof)),
        Err(e) => (code(&e), e.to_string()),
    };
    // SAFETY: `out` is non-null and writable.
    unsafe { *out = owned_c(text) };
    rc
}
