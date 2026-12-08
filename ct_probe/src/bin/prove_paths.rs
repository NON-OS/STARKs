// NONOS Operating System (AGPL-3.0-or-later)

//! The prover on secrets up to its first transcript draw: the trace of a
//! witness of the shape of the user transfer, its secrets and the
//! entropy from a seed (as `trace_paths` draws them), then in `measure`
//! the calls `stark8::stark::prove_with` makes first, in its order: the
//! zero-knowledge rows randomized, each column interpolated, the trace
//! extended over L and committed in a salted Merkle tree. What follows the
//! root depends on the transcript, which is public. `ci/ct_trace.py`
//! compares what ran in `measure` for several seeds.
//!
//!     prove_paths <seed>

use air8::shield::air::TransferAir;
use air8::shield::trace::trace;
use air8::shield::user::transfer;
use stark8::air::Air;
use stark8::hash::Keccak25;
use stark8::ntt::intt;
use stark8::stark::domain::Domains;
use stark8::stark::salt::{Salts, TRACE};
use stark8::stark::{rows, zk, T1};
use stark8::Fp;

/// The first stage of `prove_with`, to the trace root.
#[inline(never)]
fn measure(cols: &[Vec<Fp>], d: &Domains, entropy: &[u8]) -> [u8; 32] {
    let mut rng = zk::Rng::new(entropy);
    let salts = Salts::new(entropy);
    let mut coeffs = cols.to_vec();
    zk::randomize_rows(&mut coeffs, d.zk_rows, &mut rng);
    for c in coeffs.iter_mut() {
        intt(c);
    }
    let lde = rows::extend(&coeffs, d);
    rows::commit::<Keccak25>(&lde, d, T1.log_arity, &salts, TRACE).root()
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
    let air = TransferAir::new(&transfer().w.words()).expect("the public words");
    let d = Domains::new(air.log_rows(), air.max_degree(), T1.log_blowup, T1.queries).expect("T1");
    let cols = trace(&w);
    let entropy: Vec<u8> = (0..4).flat_map(|_| next().to_le_bytes()).collect();
    let root = measure(&cols, &d, &entropy);
    println!("root {:02x}{:02x}..", root[0], root[1]);
}
