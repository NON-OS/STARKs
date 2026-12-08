// NONOS Operating System (AGPL-3.0-or-later)

//! The secret paths of the prover, exported with inlining stopped at their
//! edge so `ci/ct_check.py` finds each in the compiled code (x86-64 and
//! wasm32) and checks it has no branch on a value: the field operations,
//! the swap and the select by a secret bit and the walk up a spent path.
//! `stages` holds the prover up to the transcript, and `wasm` the exports
//! the wasm fuel check calls.

extern crate alloc;

pub mod stages;
#[cfg(target_arch = "wasm32")]
mod wasm;

use air8::shield::hash::Digest;
use air8::shield::tree::{cswap, pick_u64, walk};
use stark8::Fp;

fn digest(w: &[u64; 4]) -> Digest {
    w.map(Fp::new)
}

#[no_mangle]
#[inline(never)]
pub extern "C" fn ct_fp_mul(a: u64, b: u64) -> u64 {
    (Fp::new(a) * Fp::new(b)).value()
}

#[no_mangle]
#[inline(never)]
pub extern "C" fn ct_fp_add(a: u64, b: u64) -> u64 {
    (Fp::new(a) + Fp::new(b)).value()
}

#[no_mangle]
#[inline(never)]
pub extern "C" fn ct_fp_sub(a: u64, b: u64) -> u64 {
    (Fp::new(a) - Fp::new(b)).value()
}

#[no_mangle]
#[inline(never)]
pub extern "C" fn ct_cswap(a: &[u64; 4], b: &[u64; 4], bit: u64, out: &mut [u64; 8]) {
    let (l, r) = cswap(&digest(a), &digest(b), bit);
    for (o, x) in out.iter_mut().zip(l.iter().chain(&r)) {
        *o = x.value();
    }
}

#[no_mangle]
#[inline(never)]
pub extern "C" fn ct_pick_u64(bit: bool, yes: u64, no: u64) -> u64 {
    pick_u64(bit, yes, no)
}

#[no_mangle]
#[inline(never)]
pub extern "C" fn ct_walk(leaf: &[u64; 4], index: u64, sib: &[[u64; 4]; 26], out: &mut [u64; 4]) {
    let s: [Digest; 26] = core::array::from_fn(|k| digest(&sib[k]));
    for (o, x) in out.iter_mut().zip(walk(digest(leaf), index, &s)) {
        *o = x.value();
    }
}
