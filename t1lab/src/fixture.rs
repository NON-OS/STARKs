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

/// The transfer AIR and its trace (`air8::shield::fixture`): two notes,
/// three outputs, two queued leaves, the insert at subtree 2.
pub fn transfer() -> (air8::shield::air::TransferAir, Vec<Vec<Fp>>) {
    let w = air8::shield::fixture::example();
    let air = air8::shield::air::TransferAir::new(&w.words()).expect("words in range");
    (air, air8::shield::trace::trace(&w))
}
