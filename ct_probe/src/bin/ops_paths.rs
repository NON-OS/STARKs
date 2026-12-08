// NONOS Operating System (AGPL-3.0-or-later)

//! The device API (`shield_kit::handle`) on secrets: ops 1 (check), 2
//! (words) and 3 (nullifiers) over NPW1 transfers with the public shape of
//! the user transfer of `air8::shield` and secrets from a seed: the key,
//! each input blinding, seed, value and position (so its path), and each
//! output tag and value, balanced. `ci/ct_trace.py --gen` writes each
//! seed's NPW1 with one process and runs `measure` on it in another, under
//! callgrind, so the heap is laid out alike for every seed.
//!
//!     ops_paths gen <seed> <file>
//!     ops_paths <file>

use air8::shield::check::check;
use air8::shield::encode::encode;
use air8::shield::fixture::place;
use air8::shield::input::Transfer;
use air8::shield::layout::SUB_HEIGHT;
use air8::shield::tree::walk;
use air8::shield::user::transfer;
use shield_kit::{handle, request};
use stark8::Fp;

/// The calls callgrind collects in.
#[inline(never)]
fn measure(npw: &[u8]) -> usize {
    (1..=3u16)
        .map(|op| handle(&mut request(op, npw)).len())
        .sum()
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if let [_, file] = &args[..] {
        let npw = std::fs::read(file).expect("an NPW1 file");
        println!("{} bytes of responses", measure(&std::hint::black_box(npw)));
        return;
    }
    let [_, _, seed, file] = &args[..] else {
        panic!("usage: ops_paths gen <seed> <file> | ops_paths <file>")
    };
    let seed: u64 = seed.parse().expect("a seed");
    let mut s = seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1;
    let mut next = || {
        s ^= s << 13;
        s ^= s >> 7;
        s ^= s << 17;
        s
    };
    let mut w = transfer().w;
    w.sk = core::array::from_fn(|_| Fp::new(next() % stark8::fp::P));
    let free: Vec<u64> = (0..72).filter(|p| ![3, 12, 50].contains(p)).collect();
    let a = free[(next() % free.len() as u64) as usize];
    let b = loop {
        let b = free[(next() % free.len() as u64) as usize];
        if b != a {
            break b;
        }
    };
    let (v0, v1) = (next() >> 24, (next() >> 24) + 10);
    let o0 = v0 >> 1;
    for (x, (pos, v)) in w.inputs.iter_mut().zip([(a, v0), (b, v1)]) {
        x.r = core::array::from_fn(|_| Fp::new(next() % stark8::fp::P));
        x.seed = core::array::from_fn(|_| Fp::new(next() % stark8::fp::P));
        (x.pos, x.v) = (pos, v);
    }
    for (o, v) in w.outputs.iter_mut().zip([o0, v0 - o0, v1 - 10]) {
        o.t = core::array::from_fn(|_| Fp::new(next() % stark8::fp::P));
        o.v = v;
    }
    let mut leaves: Vec<_> = [(3u64, 31u64), (12, 121), (50, 501)]
        .map(|(p, k)| (p, [k, k + 1, k + 2, k + 3].map(Fp::new)))
        .to_vec();
    leaves.push((w.inputs[0].pos, w.cm_in(0)));
    leaves.push((w.inputs[1].pos, w.cm_in(1)));
    place(&mut w, &leaves, &[]);
    let root = walk(w.cm_in(0), w.inputs[0].pos, &w.inputs[0].siblings);
    let empty = stark8::poseidon2::zeros(SUB_HEIGHT)[SUB_HEIGHT];
    let root_old = walk(empty, w.n, &w.insert_siblings);
    let t = Transfer {
        w,
        root,
        root_old,
        spent: transfer().spent,
    };
    assert_eq!(
        check(&t),
        Ok(()),
        "seed {seed}: a transfer that passes the checks"
    );
    std::fs::write(file, encode(&t)).expect("the NPW1 file");
}
