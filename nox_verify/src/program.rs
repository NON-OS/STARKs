// NONOS Operating System (AGPL-3.0-or-later)
//! A circuit read from its program image: the constraint tape and boundary
//! list `gen_program_air.py` encodes, the same bytes the on-chain evaluator is
//! compiled from.
//!
//! The image says what the constraints are. The few numbers it does not carry
//! (width, the region split, degree, mask pair) come from the pinned
//! statement, and the parameter identity computed from both has to equal the
//! proof's, so a statement whose numbers disagree with its image verifies
//! nothing.

use crate::crypto::stark::air::{Air, AirExt, Permuted};
use crate::crypto::stark::field::{Fp, Fp2};
use crate::crypto::stark::fri::root_of_unity;
use alloc::vec::Vec;

/// The numbers a program image does not carry.
#[derive(Clone, Copy)]
pub struct Shape {
    pub trace_width: usize,
    pub region_width: usize,
    pub window: usize,
    pub constraint_degree: usize,
    pub mask_pair: Option<(usize, usize)>,
    pub challenge_lanes: usize,
}

#[derive(Clone, Copy)]
enum Op {
    Const(Fp2),
    Input(u16),
    Add(u16, u16),
    Sub(u16, u16),
    Mul(u16, u16),
}

#[derive(Clone, Copy)]
enum Source {
    Value(Fp),
    Public(usize),
}

/// A parsed image, before any statement's public words are applied.
pub struct Program {
    log_t: u32,
    n_frame: usize,
    n_periodic: usize,
    ops: Vec<Op>,
    outputs: Vec<u16>,
    /// `(column, row, source)`, in the image's order, which is the order the
    /// composition coefficients are drawn for.
    boundaries: Vec<(usize, usize, Source)>,
}

mod air;
mod parse;

pub use air::ProgramAir;
