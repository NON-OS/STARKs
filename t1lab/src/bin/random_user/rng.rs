// NONOS Operating System (AGPL-3.0-or-later)

//! The random source of `random_user`.

use air8::shield::hash::Digest;
use stark8::Fp;

/// splitmix64: the same transfer from the same seed everywhere.
pub struct Rng(pub u64);

impl Rng {
    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    pub fn below(&mut self, n: u64) -> u64 {
        self.next() % n.max(1)
    }
    pub fn fp(&mut self) -> Fp {
        Fp::new(self.below(stark8::fp::P))
    }
    pub fn digest(&mut self) -> Digest {
        [self.fp(), self.fp(), self.fp(), self.fp()]
    }
    /// `total` cut into `k` random parts.
    pub fn split(&mut self, total: u64, k: usize) -> Vec<u64> {
        let mut cuts: Vec<u64> = (1..k).map(|_| self.below(total + 1)).collect();
        cuts.extend([0, total]);
        cuts.sort();
        cuts.windows(2).map(|c| c[1] - c[0]).collect()
    }
}
