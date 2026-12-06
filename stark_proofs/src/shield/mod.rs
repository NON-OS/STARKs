// NONOS Operating System (AGPL-3.0-or-later)

//! Shield: `agg`, `batch`, `imt`, `join`, `key`, `live`, `live_seed`, `live_test`, `live_transfer_test`, `value_overflow_test`, `shape_rows_test`, `member`, `note`, `witness_wire`, `witness_wire_test`, `perm`, `wide`, `wire`, `wire_class`, `wire_pack`, `test`.

pub mod agg;
pub mod batch;
pub mod imt;
pub mod join;
pub mod key;
pub mod live;
pub mod live_seed;
#[cfg(test)]
mod live_test;
#[cfg(test)]
mod live_transfer_test;
#[cfg(test)]
mod value_overflow_test;
#[cfg(test)]
mod shape_rows_test;
pub mod member;
pub mod note;
pub mod witness_wire;
#[cfg(test)]
mod witness_wire_test;
mod perm;
mod wide;
pub mod wire;
pub mod wire_class;
pub mod wire_pack;

// Not gated to test builds. The scenario builders are where a witness gets
// constructed, and emitting a reference proof needs one as much as a test does.
pub mod test;
