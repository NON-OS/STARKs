// NONOS Operating System (AGPL-3.0-or-later)

//! The v4 transfer AIR's block schedule and public words. Its columns are
//! v3's (`shield::layout`): the same two Poseidon2 lanes, witness lanes,
//! bits, accumulators, registers and range check, 51 in all.
//!
//! Each lane spends one input: nk, pk, the owner tag t = H_T(pk, r), the
//! commitment H_CM(t, v, asset), a 32-level path, nf. Then A commits outputs
//! 0 and 1 and B output 2; the lanes build the 8-leaf subtree [q0, q1, q2,
//! q3, o0, o1, o2, 0] and walk the insert, A from the empty slot to R_old
//! and B from the subtree root to R′.

pub use crate::shield::layout::{
    input_row, output_row, ACC, BIT, BLOCK, CMI, COLUMNS, DUMMY, LANE, LOG_ROWS, NK, RACC, RBIT,
    REGISTERS, V, VALUES, VALUE_LIMIT, W, WT,
};

pub const NK_BLOCK: usize = 0;
pub const PK_BLOCK: usize = 1;
/// The owner tag's two absorptions: pk, then r.
pub const T_BLOCK: usize = 2;
/// The commitment's two absorptions: t, then (v, the asset's three limbs).
pub const CM_BLOCK: usize = 4;
pub const PATH_BLOCK: usize = 6;
pub const DEPTH: usize = 32;
pub const NF_BLOCK: usize = PATH_BLOCK + DEPTH;
pub const SPEND: usize = NF_BLOCK + 3;
/// Output commitments, two blocks each: A's outputs 0 and 1, B's output 2.
pub const OUT_BLOCKS: [usize; 3] = [SPEND, SPEND + 2, SPEND];
/// The subtree, five blocks from here (`insert`).
pub const SUB_BLOCK: usize = SPEND + 4;
pub const SUB_HEIGHT: usize = 3;
/// The insert: 29 levels above the subtree, A and B together.
pub const INSERT_BLOCK: usize = SUB_BLOCK + 5;
pub const INSERT_DEPTH: usize = DEPTH - SUB_HEIGHT;
pub const BLOCKS: usize = INSERT_BLOCK + INSERT_DEPTH;
/// Queue leaves a transfer inserts.
pub const QUEUE: usize = 4;
/// The four columns that carry the subtree's left half across two blocks:
/// the accumulators, which hold between load rows and are free here.
pub const CARRY: [usize; 4] = [ACC[0], WT[0], ACC[1], WT[1]];
/// The range-check segments that bound each input's position: 64 rows each,
/// inside the blocks where the input's accumulator holds its position.
pub const BOUND_SEGMENTS: [usize; 2] = [NF_BLOCK * BLOCK / 64, NF_BLOCK * BLOCK / 64 + 1];

/// The 80 public words' offsets: v3's order with the asset in three limbs,
/// then the four queue leaves.
pub mod public {
    pub const R_OLD: usize = 11;
    pub const R_MEM: usize = 15;
    pub const R_NEW: usize = 19;
    /// The index of the inserted 8-leaf subtree: its first leaf is 8n.
    pub const N: usize = 23;
    pub const NF: [usize; 2] = [24, 28];
    pub const CM: [usize; 3] = [32, 36, 40];
    pub const FEE: usize = 44;
    pub const TIP: usize = 45;
    pub const AMOUNT_IN: usize = 46;
    pub const AMOUNT_OUT: usize = 47;
    /// The transfer asset: 56, 56 and 48 bits of its address, low first;
    /// zero for ETH.
    pub const ASSET: usize = 48;
    pub const ASSET_BITS: [u32; 3] = [56, 56, 48];
    pub const Q: [usize; 4] = [64, 68, 72, 76];
    pub const WORDS: usize = 80;
}

const _: () = assert!((NF_BLOCK * BLOCK).is_multiple_of(64) && BLOCKS <= 1 << (LOG_ROWS - 5));
