// NONOS Operating System (AGPL-3.0-or-later)

//! The shielded transfer (`docs/24-transfer-air.md`): its hashes, and the
//! AIR that proves one transfer.

pub mod air;
pub mod expr;
mod fill;
pub mod fixture;
pub mod hash;
pub mod layout;
pub mod nullify;
pub mod program;
pub mod spend;
pub mod trace;
pub mod tree;
pub mod witness;

use expr::Rules;

/// Every row rule of the transfer whose public words are `words`.
pub fn rules(words: &[u64]) -> Rules {
    let mut r = Rules::default();
    for lane in 0..2 {
        spend::spend(&mut r, lane, words);
    }
    nullify::commit(&mut r, 0, layout::OUT_BLOCKS[0], 0, words);
    nullify::commit(&mut r, 0, layout::OUT_BLOCKS[1], 1, words);
    nullify::commit(&mut r, 1, layout::OUT_BLOCKS[2], 2, words);
    nullify::insert(&mut r, words);
    nullify::values(&mut r, words);
    r
}
