// NONOS Operating System (AGPL-3.0-or-later)
//! One honest format 8 attestation proof, built once per process: a slot of a
//! 256-leaf tree of fixture leaves, proved at the format 8 set.

use air8::attest::{trace, AttestAir, Statement, Witness, DEPTH};
use air8::poseidon::{Params, RATE};
use stark8::stark::{prove, FORMAT8};
use stark8::hash::Keccak;
use stark8::wire::{encode, encode_compact, Shape};
use stark8::Fp;
use std::sync::OnceLock;

pub struct Pin {
    pub air: AttestAir,
    pub shape: Shape,
    pub bytes: Vec<u8>,
    /// The same proof in the compact encoding.
    #[allow(dead_code)] // read by decode8c alone
    pub compact: Vec<u8>,
}

pub fn pin() -> &'static Pin {
    static PIN: OnceLock<Pin> = OnceLock::new();
    PIN.get_or_init(|| {
        let p = Params::new();
        let leaf = Statement { root: [Fp::ZERO; RATE], digest: [Fp::new(1), Fp::new(2), Fp::new(3), Fp::new(4)], kind: 0 };
        let mut level: Vec<[Fp; RATE]> =
            (0..1u64 << DEPTH).map(|i| if i == 9 { leaf.leaf(&p) } else { [Fp::new(i), Fp::ONE, Fp::ZERO, Fp::ZERO] }).collect();
        let (mut siblings, mut right, mut i) = (Vec::new(), Vec::new(), 9usize);
        while level.len() > 1 {
            siblings.push(level[i ^ 1]);
            right.push(i & 1 == 1);
            i >>= 1;
            level = level.chunks(2).map(|c| p.compress(&c[0], &c[1])).collect();
        }
        let st = Statement { root: level[0], ..leaf };
        let air = AttestAir::new(st);
        let t = trace(&st, &Witness { siblings, right }, &air.p).expect("a slot");
        let proof = prove(&air, &t, &FORMAT8, b"fuzz pin").expect("proves");
        let bytes = encode(&proof);
        let compact = encode_compact::<Keccak, _>(&air, &FORMAT8, &proof).expect("binary");
        let shape = Shape::of(&air, &FORMAT8).expect("admitted");
        Pin { air, shape, bytes, compact }
    })
}
