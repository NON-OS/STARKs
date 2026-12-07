// NONOS Operating System (AGPL-3.0-or-later)
//! The circuit every lever is measured on until the transfer AIR exists: the
//! format 8 attestation, one slot of a 256-slot tree (13 columns, 2^9 rows).

use air8::attest::{trace, AttestAir, Statement, Witness, DEPTH};
use air8::poseidon::{Params, RATE};
use stark8::Fp;

/// The AIR and its trace.
pub fn attestation() -> (AttestAir, Vec<Vec<Fp>>) {
    let p = Params::new();
    let st0 = Statement {
        root: [Fp::ZERO; RATE],
        digest: [Fp::new(11), Fp::new(12), Fp::new(13), Fp::new(14)],
        kind: 0,
    };
    let mut level: Vec<[Fp; RATE]> = (0..1u64 << DEPTH)
        .map(|i| match i {
            5 => st0.leaf(&p),
            _ => [Fp::new(i), Fp::new(i * 3), Fp::ONE, Fp::ZERO],
        })
        .collect();
    let (mut siblings, mut right, mut i) = (Vec::new(), Vec::new(), 5usize);
    while level.len() > 1 {
        siblings.push(level[i ^ 1]);
        right.push(i & 1 == 1);
        i >>= 1;
        level = level.chunks(2).map(|c| p.compress(&c[0], &c[1])).collect();
    }
    let st = Statement {
        root: level[0],
        ..st0
    };
    let air = AttestAir::new(st);
    let t = trace(&st, &Witness { siblings, right }, &air.p).expect("a slot");
    (air, t)
}

/// The transfer AIR and its trace: two notes of a sparse tree at positions
/// 5 and 9, three outputs, the insert at subtree 3.
pub fn transfer() -> (air8::shield::air::TransferAir, Vec<Vec<Fp>>) {
    use air8::shield::hash::{node, Digest};
    use air8::shield::witness::{sparse, Input, Output, Witness};
    let d = |a: [u64; 4]| -> Digest { a.map(Fp::new) };
    let out = |s: u64, v| Output {
        pk: d([s, s + 1, s + 2, s + 3]),
        v,
        rho: d([s + 9, 1, 2, 3]),
    };
    let mut w = Witness {
        sk: d([1, 2, 3, 4]),
        asset: [7u64, 8, 9, 10, 11].map(Fp::new),
        inputs: [(5u64, 500u64), (9, 300)].map(|(pos, v)| Input {
            dummy: false,
            v,
            rho: d([pos, 1, 2, 3]),
            pos,
            siblings: vec![],
            seed: d([0; 4]),
        }),
        outputs: [out(20, 200), out(40, 300), out(60, 285)],
        n: 3,
        insert_siblings: vec![],
        bound: vec![(0, 11_155_111)],
        fee: 10,
        tip: 5,
        amount_in: 0,
        amount_out: 0,
    };
    let leaves = [(5u64, w.cm_in(0)), (9, w.cm_in(1))];
    let (paths, _) = sparse(&leaves, 32, 0);
    w.inputs[0].siblings = paths[0].clone();
    w.inputs[1].siblings = paths[1].clone();
    let z = [Fp::ZERO; 4];
    let leaf = |i: u64| leaves.iter().find(|l| l.0 == i).map_or(z, |l| l.1);
    let sub = |g: u64| {
        node(
            &node(&leaf(4 * g), &leaf(4 * g + 1)),
            &node(&leaf(4 * g + 2), &leaf(4 * g + 3)),
        )
    };
    let (ins, _) = sparse(
        &[
            (1, sub(1)),
            (2, sub(2)),
            (3, stark8::poseidon2::zeros(2)[2]),
        ],
        30,
        2,
    );
    w.insert_siblings = ins[2].clone();
    let air = air8::shield::air::TransferAir::new(&w.words()).expect("words");
    (air, air8::shield::trace::trace(&w))
}

/// The v4 transfer AIR and its trace (`air8::shield4::fixture`): two
/// notes, three outputs, two queued leaves, the insert at subtree 2.
pub fn transfer4() -> (air8::shield4::air::TransferAir, Vec<Vec<Fp>>) {
    let w = air8::shield4::fixture::example();
    let air = air8::shield4::air::TransferAir::new(&w.words()).expect("words in range");
    (air, air8::shield4::trace::trace(&w))
}
