// NONOS Operating System (AGPL-3.0-or-later)

//! A binary Keccak-256 Merkle tree over 2^d leaf digests.
//!
//! A leaf is the Keccak-256 of its row's bytes, each value a big-endian u64:
//! every committed column's value at one point, so one opening proves a whole
//! row. A node is the Keccak-256
//! of its two children's 64 bytes. The depth is fixed by the parameter set and
//! known to the verifier before it reads a path, so a node and a leaf are never
//! read at the same height.
//!
//! The prover pushes leaf digests one at a time, so a caller streaming rows
//! holds only the digests: 32 bytes a point, never the columns.

use crate::fp::Fp;
use crate::keccak::{keccak256, Keccak};
use alloc::vec::Vec;

pub type Digest = [u8; 32];

/// Hash a row of base-field values as the leaf of its point.
pub fn leaf(row: &[Fp]) -> Digest {
    let mut k = Keccak::default();
    for v in row {
        k.update(&v.value().to_be_bytes());
    }
    k.finalize()
}

/// Hash two children into their parent.
pub fn node(l: &Digest, r: &Digest) -> Digest {
    let mut b = [0u8; 64];
    b[..32].copy_from_slice(l);
    b[32..].copy_from_slice(r);
    keccak256(&b)
}

/// Every level from the leaves (level 0) to the root.
pub struct Tree {
    levels: Vec<Vec<Digest>>,
}

impl Tree {
    /// Build from the leaf digests; their count is a power of two.
    pub fn new(leaves: Vec<Digest>) -> Tree {
        assert!(leaves.len().is_power_of_two(), "a tree has 2^d leaves");
        let mut levels = alloc::vec![leaves];
        while let Some(top) = levels.last().filter(|l| l.len() > 1) {
            let up = top
                .as_chunks::<2>()
                .0
                .iter()
                .map(|[l, r]| node(l, r))
                .collect();
            levels.push(up);
        }
        Tree { levels }
    }

    pub fn root(&self) -> Digest {
        self.levels[self.levels.len() - 1][0]
    }

    pub fn depth(&self) -> usize {
        self.levels.len() - 1
    }

    /// The siblings from leaf `i` up to the root's children.
    pub fn path(&self, mut i: usize) -> Vec<Digest> {
        let mut p = Vec::with_capacity(self.depth());
        for level in &self.levels[..self.depth()] {
            p.push(level[i ^ 1]);
            i >>= 1;
        }
        p
    }
}

/// Whether `leaf` sits at index `i` under `root`, by `path`. A path of the
/// wrong length, or an index beyond the tree, is refused.
pub fn verify(root: &Digest, mut i: usize, leaf: Digest, path: &[Digest]) -> bool {
    if path.len() >= usize::BITS as usize || i >> path.len() != 0 {
        return false;
    }
    let mut h = leaf;
    for s in path {
        h = if i & 1 == 0 { node(&h, s) } else { node(s, &h) };
        i >>= 1;
    }
    h == *root
}
