// NONOS Operating System (AGPL-3.0-or-later)

//! A value with its gradient in the next row: evaluating a constraint on
//! these gives the constraint and its derivative in every next cell.

use core::ops::{Add, Mul, Neg, Sub};
use stark8::field::Field;
use stark8::Fp;

pub const W: usize = air8::shield::layout::COLUMNS;

#[derive(Clone, Copy, PartialEq)]
pub struct D {
    pub v: Fp,
    pub d: [Fp; W],
}

impl D {
    /// Next cell j: its value, with gradient the j-th unit vector.
    pub fn var(v: Fp, j: usize) -> D {
        let mut d = [Fp::ZERO; W];
        d[j] = Fp::ONE;
        D { v, d }
    }
}

impl From<Fp> for D {
    fn from(v: Fp) -> D {
        D {
            v,
            d: [Fp::ZERO; W],
        }
    }
}

impl Add for D {
    type Output = D;
    fn add(self, o: D) -> D {
        D {
            v: self.v + o.v,
            d: core::array::from_fn(|j| self.d[j] + o.d[j]),
        }
    }
}

impl Sub for D {
    type Output = D;
    fn sub(self, o: D) -> D {
        D {
            v: self.v - o.v,
            d: core::array::from_fn(|j| self.d[j] - o.d[j]),
        }
    }
}

impl Mul for D {
    type Output = D;
    fn mul(self, o: D) -> D {
        D {
            v: self.v * o.v,
            d: core::array::from_fn(|j| self.v * o.d[j] + o.v * self.d[j]),
        }
    }
}

impl Neg for D {
    type Output = D;
    fn neg(self) -> D {
        D::from(Fp::ZERO) - self
    }
}

impl Field for D {
    const ZERO: D = D {
        v: Fp::ZERO,
        d: [Fp::ZERO; W],
    };
    const ONE: D = D {
        v: Fp::ONE,
        d: [Fp::ZERO; W],
    };
}
