// NONOS Operating System (AGPL-3.0-or-later)

//! The intent with a not-before block, and an L1 address as four field
//! limbs, as the circuit absorbs them. `spend.zig` re-exports both.

const std = @import("std");
const field = @import("field.zig");
const digest = @import("digest.zig");
const poseidon = @import("poseidon.zig");
const key = @import("key.zig");
const note = @import("note.zig");
const tree = @import("tree.zig");
const Fp = field.Fp;
const Digest = digest.Digest;
const Poseidon = poseidon.Poseidon;
const Note = note.Note;
const Witness = tree.Witness;
const spend = @import("spend.zig");
const WORDS = spend.WORDS;
const NOT_BEFORE = spend.NOT_BEFORE;
const WORDS_NOT_BEFORE = spend.WORDS_NOT_BEFORE;
const NOT_BEFORE_GRID_S = spend.NOT_BEFORE_GRID_S;
const Error = spend.Error;
const Spend = spend.Spend;

/// The 37-word intent: the 36 words, then `not_before`, which must be a positive
/// multiple of `NOT_BEFORE_GRID_S`.
pub fn intentNotBefore(sp: *const Spend, h: *const Poseidon, nk: *const Digest, not_before: u64) Error![WORDS_NOT_BEFORE]Fp {
    if (not_before == 0 or not_before % NOT_BEFORE_GRID_S != 0) return error.NotBeforeOffGrid;
    const w36 = try sp.intent(h, nk);
    var w: [WORDS_NOT_BEFORE]Fp = undefined;
    w[0..WORDS].* = w36;
    w[NOT_BEFORE] = field.reduce(not_before);
    return w;
}

/// A 160 bit address as a digest: limb i is bits 48i..48i+48 of the address
/// read big-endian, so three 48 bit limbs and a 16 bit fourth. A 64 bit limb
/// can be p or more and has no canonical encoding; a 48 bit one never does.
/// One word would bind 64 bits of it.
pub fn addressLimbs(a: *const [20]u8) Digest {
    return .{
        std.mem.readInt(u48, a[14..20], .big),
        std.mem.readInt(u48, a[8..14], .big),
        std.mem.readInt(u48, a[2..8], .big),
        std.mem.readInt(u16, a[0..2], .big),
    };
}
