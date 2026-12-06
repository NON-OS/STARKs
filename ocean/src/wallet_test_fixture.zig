// NONOS Operating System (AGPL-3.0-or-later)

//! What `wallet_test.zig` and `wallet_memo_test.zig` share: fixtures and helpers.

const std = @import("std");
const digest = @import("digest.zig");
const poseidon = @import("poseidon.zig");
const note = @import("note.zig");
const tree = @import("tree.zig");
const memo = @import("memo.zig");
const wallet = @import("wallet.zig");
const anon = @import("anon/mod.zig");
const Poseidon = poseidon.Poseidon;
const Note = note.Note;
const Wallet = wallet.Wallet;
const expect = std.testing.expect;
const expectEqual = std.testing.expectEqual;
const expectError = std.testing.expectError;

pub const SEED_A = [_]u8{1} ** 32;

pub const SEED_B = [_]u8{2} ** 32;

/// Every note in these tests lands at block 100 and is spent at block 200.
pub const LANDED: u64 = 100;

pub const NOW: u64 = LANDED + wallet.MIN_AGE + 68;

pub const Pair = struct {
    a: Wallet,
    b: Wallet,
    assoc: tree.Tree,

    pub fn init(h: *const Poseidon) !Pair {
        const alloc = std.testing.allocator;
        var a = try Wallet.init(alloc, h, &SEED_A);
        errdefer a.deinit();
        var b = try Wallet.init(alloc, h, &SEED_B);
        errdefer b.deinit();
        // These tests drive the protocol itself: amounts, change and
        // settlement. The anonymity defaults are anon_test.zig's.
        a.policy = anon.Policy.unprotected();
        b.policy = anon.Policy.unprotected();
        return .{ .a = a, .b = b, .assoc = tree.Tree.init(alloc, h) };
    }

    pub fn deinit(p: *Pair) void {
        p.a.deinit();
        p.b.deinit();
        p.assoc.deinit();
    }

    /// One funded note for a, absorbed by both wallets and the registry.
    pub fn fund(p: *Pair, h: *const Poseidon, rng: std.Random, value: u64, block: u64) !usize {
        const n = Note.fresh(rng, value, 0, p.a.keys.spend_pk);
        const cm = n.cm(h);
        const ia = try p.a.absorb(cm);
        _ = try p.b.absorb(cm);
        _ = try p.assoc.insert(cm);
        const m = try memo.seal(rng, &p.a.address(), &n, &cm);
        try expect(try p.a.receive(&m, ia, block));
        try expect(!(try p.b.receive(&m, ia, block)));
        try p.reattest();
        return ia;
    }

    /// Settlement as both wallets see it: the two outputs land as leaves at
    /// `block`, and the registry lists them.
    pub fn settle(p: *Pair, h: *const Poseidon, pay: *const wallet.Payment, block: u64) !void {
        const cms = pay.spend.outCm(h);
        for (0..2) |i| {
            const ia = try p.a.absorb(cms[i]);
            const ib = try p.b.absorb(cms[i]);
            _ = try p.assoc.insert(cms[i]);
            _ = try p.a.receive(&pay.memos[i], ia, block);
            _ = try p.b.receive(&pay.memos[i], ib, block);
        }
        try p.reattest();
    }

    /// An association opening is only valid against the root it was taken at,
    /// so every witness is retaken whenever the registry grows. A wallet that
    /// keeps the one it was given is a wallet whose next payment is refused
    /// with NotInAssoc for a note it genuinely owns.
    ///
    /// These tests insert into the pool and the registry in one order, so a
    /// note's leaf index is its registry index too.
    pub fn reattest(p: *Pair) !void {
        for ([_]*Wallet{ &p.a, &p.b }) |w| {
            for (w.owned.items) |*o| {
                try w.attest(o.leaf_index, try p.assoc.witness(o.leaf_index));
            }
        }
    }
};
