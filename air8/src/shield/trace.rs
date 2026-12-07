// NONOS Operating System (AGPL-3.0-or-later)

//! The v4 transfer's trace: both lanes spend their input block by block,
//! each block's input formed as its rule says, its witness lanes and bit set
//! on the load row before it; `fill` does the rest.

use super::hash::{Asset, CM, ETH, NF, NF_DUMMY, NK as TAG_NK, PK as TAG_PK, T as TAG_T};
use super::layout::*;
use super::witness::Witness;
use crate::shield::trace::{head, hi, level, lo, st, State, T};
use alloc::vec;
use alloc::vec::Vec;
use stark8::Fp;

/// A commitment's second absorption: the value and the asset's limbs.
pub(super) fn value_chunk(v: u64, a: &Asset) -> [Fp; 4] {
    [Fp::new(v), a[0], a[1], a[2]]
}

/// The trace for `w`; the registers, accumulators and range columns too.
pub fn trace(w: &Witness) -> Vec<Vec<Fp>> {
    let n = 1usize << LOG_ROWS;
    let mut t = T(vec![vec![Fp::ZERO; n]; COLUMNS]);
    let mut acc_rows: [Vec<(usize, Fp, Fp)>; 2] = [Vec::new(), Vec::new()];
    for (lane, rows) in acc_rows.iter_mut().enumerate() {
        let x = &w.inputs[lane];
        t.wit(lane, NK_BLOCK, &w.sk, None);
        let mut s = t.block(lane, NK_BLOCK, st(w.sk, head(TAG_NK, 4)));
        s = t.block(lane, PK_BLOCK, st(lo(&s), head(TAG_PK, 4)));
        s = t.block(lane, T_BLOCK, st(lo(&s), head(TAG_T, 8)));
        t.wit(lane, T_BLOCK + 1, &x.r, None);
        s = t.block(lane, T_BLOCK + 1, st(x.r, hi(&s)));
        s = t.block(lane, CM_BLOCK, st(lo(&s), head(CM, 8)));
        let asset = if lane == 0 { w.asset } else { ETH };
        let chunk = value_chunk(x.v, &asset);
        s = t.block(lane, CM_BLOCK + 1, st(chunk, hi(&s)));
        let pos = if x.dummy { 0 } else { x.pos };
        let (mut acc, mut wt) = (Fp::ZERO, Fp::ONE);
        for l in 0..DEPTH {
            let (c, b) = (PATH_BLOCK + l, x.pos >> l & 1 == 1);
            t.wit(lane, c, &x.siblings[l], Some(b));
            (acc, wt) = (acc + if b { wt } else { Fp::ZERO }, wt + wt);
            rows.push((input_row(c), acc, wt));
            s = t.block(lane, c, level(lo(&s), x.siblings[l], b));
        }
        let d = x.dummy;
        let first = if d { x.seed } else { w.nk() };
        t.wit(lane, NF_BLOCK, &x.seed, None);
        let tag = if d { NF_DUMMY } else { NF };
        s = t.block(lane, NF_BLOCK, st(first, head(tag, 9)));
        let cmi = if d { [Fp::ZERO; 4] } else { w.cm_in(lane) };
        s = t.block(lane, NF_BLOCK + 1, st(cmi, hi(&s)));
        let p: State = st([Fp::new(pos), Fp::ZERO, Fp::ZERO, Fp::ZERO], hi(&s));
        t.block(lane, NF_BLOCK + 2, p);
    }
    super::fill::rest(&mut t, w, &mut acc_rows);
    t.0
}
