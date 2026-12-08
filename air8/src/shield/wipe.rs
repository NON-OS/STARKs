// NONOS Operating System (AGPL-3.0-or-later)

//! Clearing secrets once they are no longer needed, with volatile stores
//! the compiler keeps even when the memory is freed right after: the
//! secrets of a witness (`wipe`, also `check::wipe`) and the columns of a
//! trace filled from one (`wipe_trace`).

use super::witness::Witness;
use alloc::vec::Vec;
use stark8::Fp;

fn clear(d: &mut [Fp]) {
    for x in d.iter_mut() {
        // SAFETY: `x` is a valid, aligned, exclusive reference; a volatile
        // write keeps the compiler from dropping the store as dead.
        unsafe { core::ptr::write_volatile(x, Fp::ZERO) };
    }
}

fn fence() {
    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
}

/// Clears the spending key, each blinding and seed, and each value of `w`.
pub fn wipe(w: &mut Witness) {
    clear(&mut w.sk);
    for x in w.inputs.iter_mut() {
        clear(&mut x.r);
        clear(&mut x.seed);
        // SAFETY: as in `clear`, for one u64.
        unsafe { core::ptr::write_volatile(&mut x.v, 0) };
    }
    fence();
}

/// Clears every column of a trace (`trace::trace`): each holds values of
/// the witness, the key and the blindings among them.
pub fn wipe_trace(cols: &mut [Vec<Fp>]) {
    for c in cols.iter_mut() {
        clear(c);
    }
    fence();
}
