// NONOS Operating System (AGPL-3.0-or-later)

//! The prover up to the transcript, as `stark8::stark::prove_with` makes
//! its calls, for the dynamic checks: the trace stage (zero-knowledge rows,
//! interpolation, extension over L, the salted trace tree) and the
//! composition stage (alpha fixed, as it is public: the quotient, its
//! masked chunks and mask, their extension, the salted composition tree).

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
pub fn trace_stage(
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
    // The CI check of the check: a branch on one secret bit, which
    // ci/ct_trace.py must report on the runner.
    #[cfg(feature = "plant")]
    if core::hint::black_box(coeffs[0][1].value() & 1) == 1 {
        core::hint::black_box(coeffs[0][2] * coeffs[0][3]);
    }
    let lde = rows::extend(&coeffs, d);
    core::hint::black_box(rows::commit::<Keccak25>(&lde, d, T1.log_arity, salts, TRACE).root());
    (coeffs, lde)
}

/// To the composition root.
#[inline(never)]
pub fn comp_stage(
    air: &TransferAir,
    coeffs: &[Vec<Fp>],
    lde: &Lde,
    d: &Domains,
    rng: &mut zk::Rng,
    salts: &Salts,
) -> stark8::merkle::Digest {
    let count = air.constraints() + air.row_constraints().len() + air.boundaries().len();
    let a = Fp3::from_base(Fp::new(0x1234_5678_9abc));
    let alpha: Vec<Fp3> = core::iter::successors(Some(Fp3::ONE), |x| Some(*x * a))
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

/// What the stages take: the AIR of the public words, the domains, the
/// trace and the entropy (a digest of the NPW1 bytes).
pub struct Prepared {
    pub air: TransferAir,
    pub d: Domains,
    pub cols: Vec<Vec<Fp>>,
    pub entropy: [u8; 32],
}

/// The NPW1 transfer `npw` made ready for the stages.
pub fn prepare(npw: &[u8]) -> Prepared {
    let t = parse(npw).expect("NPW1");
    let air = TransferAir::new(&t.w.words()).expect("the public words");
    let d = Domains::new(air.log_rows(), air.max_degree(), T1.log_blowup, T1.queries, T1.zk_margin).expect("T1");
    Prepared {
        air,
        d,
        cols: trace(&t.w),
        entropy: keccak256(npw),
    }
}

/// Both stages on a prepared transfer: the composition root.
pub fn run(p: &Prepared) -> stark8::merkle::Digest {
    let (mut rng, salts) = (zk::Rng::new(&p.entropy), Salts::new(&p.entropy));
    let (coeffs, lde) = trace_stage(&p.cols, &p.d, &mut rng, &salts);
    comp_stage(&p.air, &coeffs, &lde, &p.d, &mut rng, &salts)
}
