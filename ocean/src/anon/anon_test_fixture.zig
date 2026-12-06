// NONOS Operating System (AGPL-3.0-or-later)

//! What `anon_test.zig` and `anon_defaults_test.zig` share: fixtures and helpers.

const std = @import("std");
const poseidon = @import("../poseidon.zig");
const note = @import("../note.zig");
const tree = @import("../tree.zig");
const memo = @import("../memo.zig");
const spend = @import("../spend.zig");
const field = @import("../field.zig");
const wallet = @import("../wallet.zig");
const anon = @import("mod.zig");
const Poseidon = poseidon.Poseidon;
const Note = note.Note;
const Wallet = wallet.Wallet;
const expect = std.testing.expect;
const expectEqual = std.testing.expectEqual;
const expectError = std.testing.expectError;
const U = anon.policy.UNIT;

pub const LANDED: u64 = 100;

pub const NOW: u64 = LANDED + wallet.MIN_AGE + 68;

pub const SUBMITTER: [20]u8 = [_]u8{0x5B} ** 20;

/// A default-policy wallet holding one attested note of `value`.
pub const Funded = struct {
    w: Wallet,
    assoc: tree.Tree,

    pub fn init(h: *const Poseidon, rng: std.Random, value: u64) !Funded {
        const alloc = std.testing.allocator;
        var w = try Wallet.init(alloc, h, &([_]u8{7} ** 32));
        errdefer w.deinit();
        var assoc = tree.Tree.init(alloc, h);
        errdefer assoc.deinit();
        const n = Note.fresh(rng, value, 0, w.keys.spend_pk);
        const cm = n.cm(h);
        const at = try w.absorb(cm);
        _ = try assoc.insert(cm);
        const m = try memo.seal(rng, &w.address(), &n, &cm);
        try expect(try w.receive(&m, at, LANDED));
        try w.attest(at, try assoc.witness(at));
        return .{ .w = w, .assoc = assoc };
    }

    pub fn deinit(f: *Funded) void {
        f.w.deinit();
        f.assoc.deinit();
    }
};
