// NONOS Operating System (AGPL-3.0-or-later)

//! The trace fill (`air8::shield::trace::trace`) on a witness whose public
//! shape is the user transfer of `air8::shield::user` and whose secrets are
//! drawn from a seed: the key, each input blinding, seed, value, position,
//! path and dummy flag (seeds 1 to 4 give all four pairs), and each output
//! tag and value. `ci/ct_trace.py`
//! runs it under callgrind for several seeds and compares what ran.
//!
//!     trace_paths <seed>

use air8::shield::trace::trace;
use air8::shield::user::transfer;
use stark8::Fp;

/// The fill alone, the function callgrind collects in.
#[inline(never)]
fn fill(w: &air8::shield::witness::Witness) -> Vec<Vec<Fp>> {
    trace(w)
}

fn main() {
    let seed: u64 = std::env::args()
        .nth(1)
        .and_then(|s| s.parse().ok())
        .unwrap_or(1);
    let mut s = seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1;
    let mut next = || {
        s ^= s << 13;
        s ^= s >> 7;
        s ^= s << 17;
        s
    };
    let mut fp = || Fp::new(next() % stark8::fp::P);
    let mut w = transfer().w;
    w.sk = [fp(), fp(), fp(), fp()];
    for x in w.inputs.iter_mut() {
        x.r = [fp(), fp(), fp()];
        x.seed = [fp(), fp(), fp(), fp()];
        x.siblings.iter_mut().flatten().for_each(|v| *v = fp());
    }
    for o in w.outputs.iter_mut() {
        o.t = [fp(), fp(), fp(), fp()];
    }
    // Seeds 1, 2, 3 and 4 give the four dummy flag pairs.
    let mut bits = seed;
    for x in w.inputs.iter_mut() {
        x.v = next() >> 24;
        x.pos = next() % (1 << 26);
        x.dummy = bits & 1 == 1;
        bits >>= 1;
    }
    for o in w.outputs.iter_mut() {
        o.v = next() >> 24;
    }
    let cols = std::hint::black_box(fill(std::hint::black_box(&w)));
    println!("{} columns", cols.len());
}
