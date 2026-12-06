// NONOS Operating System (AGPL-3.0-or-later)

//! Poseidon over Goldilocks, width 8, x^7, every round full, as the engine
//! defines it (`nonos_stark::air::Poseidon`), read into format 8 types.
//!
//! The round constants are read by round. The MDS matrix is read off the
//! engine's own round function: a round on the unit vector e_i with zero
//! constants is M · sbox(e_i) = M e_i, column i, since 1^7 = 1. So no constant
//! is restated here, and the two engines cannot drift.

use nonos_stark::air::Poseidon as Engine;
use nonos_stark::field::Fp as Fp7;
use stark8::field::Field;
use stark8::Fp;

pub const WIDTH: usize = 8;
pub const RATE: usize = 4;
/// Rounds per compression, as log2: the note tree's 32.
pub const LOG_ROUNDS: u32 = 5;
pub const ROUNDS: usize = 1 << LOG_ROUNDS;

/// The matrix and the round constants.
pub struct Params {
    pub mds: [[Fp; WIDTH]; WIDTH],
    pub rc: [[Fp; WIDTH]; ROUNDS],
}

fn to8(x: Fp7) -> Fp {
    Fp::new(x.to_u64())
}

impl Params {
    pub fn new() -> Params {
        let e = Engine::new(LOG_ROUNDS, [Fp7::ZERO; RATE]);
        let mut mds = [[Fp::ZERO; WIDTH]; WIDTH];
        for i in 0..WIDTH {
            let mut unit = [Fp7::ZERO; WIDTH];
            unit[i] = Fp7::ONE;
            let col = e.round_with_rc(&unit, &[Fp7::ZERO; WIDTH]);
            for (j, v) in col.iter().enumerate() {
                mds[j][i] = to8(*v);
            }
        }
        let rc = core::array::from_fn(|r| e.round_constant(r).map(to8));
        Params { mds, rc }
    }

    /// One round: x^7 on every lane, the matrix, then `rc`.
    pub fn round<F: Field>(&self, s: &[F], rc: &[F]) -> [F; WIDTH] {
        let sb: [F; WIDTH] = core::array::from_fn(|i| {
            let x2 = s[i].square();
            x2 * x2 * x2 * s[i]
        });
        core::array::from_fn(|j| {
            (0..WIDTH).fold(rc[j], |acc, i| acc + F::from(self.mds[j][i]) * sb[i])
        })
    }

    /// Every constant as text, `mds` then `rc` lines (`emit_poseidon8`).
    pub fn as_text(&self) -> alloc::string::String {
        use core::fmt::Write;
        let mut s = alloc::string::String::new();
        for (j, row) in self.mds.iter().enumerate() {
            for (i, v) in row.iter().enumerate() {
                let _ = writeln!(s, "mds {j} {i} {}", v.value());
            }
        }
        for (r, row) in self.rc.iter().enumerate() {
            for (i, v) in row.iter().enumerate() {
                let _ = writeln!(s, "rc {r} {i} {}", v.value());
            }
        }
        s
    }

    /// The two-to-one compression: permute `[l | r]`, keep the rate lanes.
    pub fn compress(&self, l: &[Fp; RATE], r: &[Fp; RATE]) -> [Fp; RATE] {
        let mut s = [Fp::ZERO; WIDTH];
        s[..RATE].copy_from_slice(l);
        s[RATE..].copy_from_slice(r);
        for rc in &self.rc {
            s = self.round(&s, rc);
        }
        core::array::from_fn(|i| s[i])
    }
}

impl Default for Params {
    fn default() -> Self {
        Params::new()
    }
}
