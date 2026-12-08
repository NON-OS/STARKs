// NONOS Operating System (AGPL-3.0-or-later)

//! A random user transfer from a seed: its own key, asset (ETH or a token),
//! notes at random positions of a sparse tree with other notes, a dummy
//! input at times, values that balance, the insert at a random subtree,
//! queue leaves, bound words and nullifiers named spent. It passes the
//! checks a prover makes first.

use crate::rng::Rng;
use air8::shield::fixture::place;
use air8::shield::hash::Digest;
use air8::shield::input::Transfer;
use air8::shield::layout::{public, SUB_HEIGHT};
use air8::shield::tree::walk;
use air8::shield::witness::{Input, Output, Witness};
use stark8::Fp;

pub fn transfer(g: &mut Rng) -> Transfer {
    let token = g.below(2) == 1;
    let asset =
        public::ASSET_BITS.map(|b| Fp::new(if token { 1 + g.below((1 << b) - 1) } else { 0 }));
    let n = 1 + g.below(1 << 20);
    let mut taken = Vec::new();
    let mut fresh = |g: &mut Rng| loop {
        let p = g.below(8 * n);
        if !taken.contains(&p) {
            taken.push(p);
            return p;
        }
    };
    let mut input = |g: &mut Rng, dummy: bool| Input {
        dummy,
        v: if dummy { 0 } else { g.below(1 << 40) },
        r: [g.fp(), g.fp(), g.fp()],
        pos: if dummy { 0 } else { fresh(g) },
        siblings: Vec::new(),
        seed: g.digest(),
    };
    let both = g.below(5) != 0;
    let dummy = if both {
        None
    } else {
        Some(g.below(2) as usize)
    };
    let inputs = [input(g, dummy == Some(0)), input(g, dummy == Some(1))];
    let amount_in = if g.below(3) == 0 { g.below(1 << 40) } else { 0 };
    let first = inputs[0].v + amount_in;
    let amount_out = if g.below(3) == 0 {
        g.below(first + 1)
    } else {
        0
    };
    let vals = if token {
        let mut a = g.split(first - amount_out, 2);
        a.extend(g.split(inputs[1].v, 3));
        a
    } else {
        g.split(first - amount_out + inputs[1].v, 5)
    };
    let out = |g: &mut Rng, v| Output { t: g.digest(), v };
    let outputs = [out(g, vals[0]), out(g, vals[1]), out(g, vals[2])];
    let queued = g.below(5) as usize;
    let mut queue = [[Fp::ZERO; 4]; 4];
    queue.iter_mut().take(queued).for_each(|q| *q = g.digest());
    let free: Vec<usize> = (0..public::R_OLD)
        .chain(public::ASSET + 3..public::Q[0])
        .collect();
    let mut bound: Vec<(usize, u64)> = Vec::new();
    for _ in 0..g.below(4) {
        let at = free[g.below(free.len() as u64) as usize];
        if bound.iter().all(|b| b.0 != at) {
            bound.push((at, g.below(stark8::fp::P)));
        }
    }
    let mut w = Witness {
        sk: g.digest(),
        asset,
        inputs,
        outputs,
        n,
        insert_siblings: Vec::new(),
        queue,
        bound,
        fee: vals[3],
        tip: vals[4],
        amount_in,
        amount_out,
    };
    let mut leaves: Vec<(u64, Digest)> = (0..g.below(6)).map(|_| (fresh(g), g.digest())).collect();
    for i in 0..2 {
        if !w.inputs[i].dummy {
            leaves.push((w.inputs[i].pos, w.cm_in(i)));
        }
    }
    place(&mut w, &leaves, &[]);
    let real = usize::from(w.inputs[0].dummy);
    let root = walk(w.cm_in(real), w.inputs[real].pos, &w.inputs[real].siblings);
    let empty = stark8::poseidon2::zeros(SUB_HEIGHT)[SUB_HEIGHT];
    let root_old = walk(empty, w.n, &w.insert_siblings);
    let spent = (0..g.below(4)).map(|_| g.digest()).collect();
    Transfer {
        w,
        root,
        root_old,
        spent,
    }
}
