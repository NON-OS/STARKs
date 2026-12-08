// NONOS Operating System (AGPL-3.0-or-later)
//! The proof cut and spliced: query openings swapped, out-of-domain
//! values moved, FRI from a second honest proof spliced in, and every
//! ground nonce replaced.

use super::{tally, Pin};
use air8::shield::trace::trace;
use stark8::hash::Keccak25;
use stark8::stark::{prove_with, verify_with, T1};
use stark8::wire::encode_compact;

pub fn run(pin: &Pin) -> usize {
    let proof = &pin.proof;
    let ok = |p: &stark8::stark::Proof| pin.ok(p);
    let mut bad = 0;

    // Two queries swap their trace, composition or FRI openings.
    let q = proof.trace_rows.len();
    let pairs: Vec<(usize, usize, usize)> = (0..3)
        .flat_map(|t| (0..q).flat_map(move |i| (i + 1..q).map(move |j| (t, i, j))))
        .collect();
    bad += tally("swapped query openings", pairs.len(), |k| {
        let (t, i, j) = pairs[k];
        let mut p = proof.clone();
        match t {
            0 => p.trace_rows.swap(i, j),
            1 => p.comp_rows.swap(i, j),
            _ => p.fri.openings.swap(i, j),
        }
        ok(&p)
    });

    // Out-of-domain claims: each coordinate of each claimed value moved.
    let ood = 3 * (proof.trace_z.len() + proof.trace_gz.len() + proof.comp_z.len());
    bad += tally("altered out-of-domain value", ood, |k| {
        let mut p = proof.clone();
        let (v, c) = (k / 3, k % 3);
        let (a, b) = (p.trace_z.len(), p.trace_gz.len());
        let x = if v < a {
            &mut p.trace_z[v]
        } else if v < a + b {
            &mut p.trace_gz[v - a]
        } else {
            &mut p.comp_z[v - a - b]
        };
        x.c[c] = x.c[c] + stark8::Fp::ONE;
        ok(&p)
    });

    // A second honest proof of the same statement, from other entropy: its
    // FRI roots, layers, last layer or openings spliced into the pinned one.
    let foreign =
        prove_with::<Keccak25, _>(&pin.air, &trace(&pin.witness), &T1, b"foreign").expect("proves");
    assert_ne!(&foreign, proof);
    let layers = proof.fri.roots.len();
    let splices = 2 * layers + 3 + q;
    bad += tally("foreign FRI layer spliced", splices, |k| {
        let mut p = proof.clone();
        if k < layers {
            p.fri.roots[k] = foreign.fri.roots[k];
        } else if k < 2 * layers {
            let l = k - layers;
            p.fri.roots[l] = foreign.fri.roots[l];
            for (o, f) in p.fri.openings.iter_mut().zip(&foreign.fri.openings) {
                o[l] = f[l].clone();
            }
        } else if k == 2 * layers {
            p.fri.last = foreign.fri.last.clone();
        } else if k == 2 * layers + 1 {
            p.fri = foreign.fri.clone();
        } else if k == 2 * layers + 2 {
            p.fri.openings = foreign.fri.openings.clone();
        } else {
            let i = k - 2 * layers - 3;
            p.fri.openings[i] = foreign.fri.openings[i].clone();
        }
        ok(&p)
    });

    // Grinding: every nonce replaced by other values.
    let per = 4000;
    let nonces = 2 + proof.fri.commit_nonces.len();
    bad += tally("ground nonce replaced", nonces * per, |k| {
        let mut p = proof.clone();
        let v = (k % per) as u64 + 1;
        match k / per {
            0 => p.deep_nonce = p.deep_nonce.wrapping_add(v),
            1 => p.fri.query_nonce = p.fri.query_nonce.wrapping_add(v),
            c => p.fri.commit_nonces[c - 2] = p.fri.commit_nonces[c - 2].wrapping_add(v),
        }
        ok(&p)
    });

    // The foreign proof on its own verifies: the splices above are refused
    // for mixing two proofs, not for a broken donor.
    assert!(encode_compact::<Keccak25, _>(&pin.air, &T1, &foreign).is_some());
    assert_eq!(verify_with::<Keccak25, _>(&pin.air, &foreign, &T1), Ok(()));
    bad
}
