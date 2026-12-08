// NONOS Operating System (AGPL-3.0-or-later)

//! The prover on secrets up to the transcript: an NPW1 transfer that passes
//! the checks (written by `ops_paths gen`, secrets from a seed), its trace,
//! and entropy from a digest of its bytes; then the calls
//! `stark8::stark::prove_with` makes before its first draw that depends on
//! a commitment, in its order. `trace_stage`: the zero-knowledge rows, the
//! interpolation of each column, the extension over L and the salted trace
//! tree. `comp_stage`, with alpha fixed (it is public): the quotient, its
//! masked chunks and mask, their extension and the salted composition
//! tree. What follows draws from the transcript, which is public.
//! `ci/ct_trace.py --gen-with ops_paths` compares what ran in each.
//!
//!     prove_paths <file>

use air8::shield::air::TransferAir;
use air8::shield::input::parse;
use air8::shield::trace::trace;
use stark8::air::Air;
use stark8::fp3::Fp3;
use stark8::hash::Keccak25;
use stark8::keccak::keccak256;
use stark8::ntt::intt;
use stark8::stark::domain::Domains;
use stark8::stark::rows::{self, Lde};
use stark8::stark::salt::{Salts, COMP, TRACE};
use stark8::stark::{compose, zk, T1};
use stark8::Fp;

/// To the trace root: the coefficients and their extension.
#[inline(never)]
fn trace_stage(
    cols: &[Vec<Fp>],
    d: &Domains,
    rng: &mut zk::Rng,
    salts: &Salts,
) -> (Vec<Vec<Fp>>, Lde) {
    let mut coeffs = cols.to_vec();
    zk::randomize_rows(&mut coeffs, d.zk_rows, rng);
    for c in coeffs.iter_mut() {
        intt(c);
    }
    let lde = rows::extend(&coeffs, d);
    std::hint::black_box(rows::commit::<Keccak25>(&lde, d, T1.log_arity, salts, TRACE).root());
    (coeffs, lde)
}

/// To the composition root.
#[inline(never)]
fn comp_stage(
    air: &TransferAir,
    coeffs: &[Vec<Fp>],
    lde: &Lde,
    d: &Domains,
    rng: &mut zk::Rng,
    salts: &Salts,
) -> [u8; 32] {
    let count = air.constraints() + air.row_constraints().len() + air.boundaries().len();
    let a = Fp3::from_base(Fp::new(0x1234_5678_9abc));
    let alpha: Vec<Fp3> = std::iter::successors(Some(Fp3::ONE), |x| Some(*x * a))
        .take(count)
        .collect();
    let h = compose::quotient(air, coeffs, lde, d, &alpha).expect("a trace that satisfies the AIR");
    let chunks = zk::masked_chunks(&h, d.chunks, d.stride, d.n() - d.stride, rng);
    let mask = rng.poly3(d.n());
    let mut comp = compose::as_base_columns(&chunks);
    comp.extend(compose::as_base_columns(core::slice::from_ref(&mask)));
    let comp_lde = rows::extend(&comp, d);
    rows::commit::<Keccak25>(&comp_lde, d, T1.log_arity, salts, COMP).root()
}

fn main() {
    let file = std::env::args().nth(1).expect("usage: prove_paths <file>");
    let npw = std::fs::read(file).expect("an NPW1 file");
    let t = parse(&npw).expect("NPW1");
    let air = TransferAir::new(&t.w.words()).expect("the public words");
    let d = Domains::new(air.log_rows(), air.max_degree(), T1.log_blowup, T1.queries).expect("T1");
    let cols = trace(&t.w);
    let entropy = keccak256(&npw);
    let (mut rng, salts) = (zk::Rng::new(&entropy), Salts::new(&entropy));
    let (coeffs, lde) = trace_stage(&cols, &d, &mut rng, &salts);
    let root = comp_stage(&air, &coeffs, &lde, &d, &mut rng, &salts);
    println!("composition root {:02x}{:02x}..", root[0], root[1]);
}
