// NONOS Operating System (AGPL-3.0-or-later)
//! Every leaf opens; any change to the leaf, the index, a sibling or the path
//! length is refused.

use stark8::merkle::{leaf, verify, Tree};
use stark8::Fp;

fn tree(d: u32) -> (Tree, Vec<[u8; 32]>) {
    let leaves: Vec<_> = (0..1u64 << d)
        .map(|i| leaf(&[Fp::new(i), Fp::new(i * i + 1)]))
        .collect();
    (Tree::new(leaves.clone()), leaves)
}

#[test]
fn every_leaf_opens_and_tampering_is_refused() {
    for d in 0..=6 {
        let (t, leaves) = tree(d);
        assert_eq!(t.depth(), d as usize);
        for (i, l) in leaves.iter().enumerate() {
            let p = t.path(i);
            assert!(verify(&t.root(), i, *l, &p));
            let mut bad = *l;
            bad[0] ^= 1;
            assert!(!verify(&t.root(), i, bad, &p));
            if d > 0 {
                assert!(!verify(&t.root(), i ^ 1, *l, &p));
                let mut q = p.clone();
                q[0][31] ^= 0x80;
                assert!(!verify(&t.root(), i, *l, &q));
                assert!(!verify(&t.root(), i, *l, &p[1..]));
            }
            assert!(!verify(&t.root(), i + (1 << d), *l, &p));
        }
    }
}
