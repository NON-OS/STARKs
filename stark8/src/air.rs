// NONOS Operating System (AGPL-3.0-or-later)

//! An algebraic intermediate representation over a two-row window.
//!
//! Transition constraints hold on every pair of consecutive rows (the last row
//! has no successor and is exempt); boundary constraints pin one cell to a
//! value. The prover never sees the constraints' shape beyond `max_degree`:
//! it is the degree, in the trace columns, of the highest constraint, and it
//! sets how many chunks the composition is split into.

use crate::field::Field;
use crate::fp::Fp;
use alloc::vec::Vec;

/// A cell pinned to a value: column, row, value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Boundary {
    pub column: usize,
    pub row: usize,
    pub value: Fp,
}

pub trait Air {
    /// The number of trace columns.
    fn width(&self) -> usize;
    /// log2 of the number of rows.
    fn log_rows(&self) -> u32;
    /// The highest constraint degree, at least one.
    fn max_degree(&self) -> usize;
    /// The number of transition constraints `eval` writes.
    fn constraints(&self) -> usize;
    /// Write every transition constraint's value on the window (`cur`, `next`),
    /// with the periodic columns' values at `cur`'s row.
    fn eval<F: Field>(&self, cur: &[F], next: &[F], periodic: &[F], out: &mut [F]);
    /// Columns fixed by the AIR that repeat with a power-of-two period
    /// dividing the row count: round constants, selectors. None by default.
    fn periodic(&self) -> Vec<Vec<Fp>> {
        Vec::new()
    }
    /// The boundary constraints, which carry the statement's public inputs.
    fn boundaries(&self) -> Vec<Boundary>;
    /// The bytes that bind a proof to this statement: the AIR's identity and
    /// its public inputs, absorbed before anything else.
    fn statement(&self) -> Vec<u8>;
}
