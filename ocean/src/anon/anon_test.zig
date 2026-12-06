// NONOS Operating System (AGPL-3.0-or-later)

//! Each anonymity default, and that the wallet applies it without being
//! asked.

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
const fx = @import("anon_test_fixture.zig");
const LANDED = fx.LANDED;
const NOW = fx.NOW;
const SUBMITTER = fx.SUBMITTER;
const Funded = fx.Funded;

test "the_default_policy_weakens_nothing_and_the_unprotected_one_says_so" {
    var buf: [5]anon.Policy.Warning = undefined;
    const d: anon.Policy = .{};
    try expectEqual(0, d.warnings(&buf).len);
    const u = anon.Policy.unprotected();
    try expectEqual(5, u.warnings(&buf).len);
}

test "standard_sizes_are_the_one_two_five_series_of_the_unit" {
    for ([_]u64{ 1, 2, 5, 10, 20, 50, 100, 1000, 5000 }) |m| try expect(anon.denom.isStandard(m * U, U));
    for ([_]u64{ 3, 4, 6, 7, 9, 11, 15, 25, 150 }) |m| try expect(!anon.denom.isStandard(m * U, U));
    try expect(!anon.denom.isStandard(0, U));
    try expect(!anon.denom.isStandard(U + 1, U));
    try expectEqual(@as(u64, 5 * U), anon.denom.largestAtMost(9 * U, U));
    try expectEqual(@as(u64, 0), anon.denom.largestAtMost(U - 1, U));
    // The top of the range: no overflow walking the decades.
    try expect(anon.denom.largestAtMost(std.math.maxInt(u64), 1) > 0);
}

test "the_standard_unit_follows_the_asset" {
    try expectEqual(@as(?u64, 1_000_000_000_000_000), anon.denom.unitFor(0));
    try expectEqual(@as(?u64, 1_000_000), anon.denom.unitFor(1));
    try expectEqual(@as(?u64, null), anon.denom.unitFor(9));
    // 0.005 NOX in note units is standard for NOX and not a multiple of the ETH unit.
    try expect(anon.denom.isStandard(5_000_000, anon.denom.unitFor(1).?));
    try expect(!anon.denom.isStandard(5_000_000, anon.denom.unitFor(0).?));
}

test "an_amount_splits_into_the_fewest_standard_pieces" {
    // 1.370 in units of 0.001: 1 + 0.2 + 0.1 + 0.05 + 0.02.
    const p = anon.denom.split(1370 * U + 7, U);
    try expectEqual(@as(u64, 7), p.rest);
    const want = [_]u64{ 1000 * U, 200 * U, 100 * U, 50 * U, 20 * U };
    try std.testing.expectEqualSlices(u64, &want, p.slice());
    var sum: u64 = p.rest;
    for (p.slice()) |x| {
        try expect(anon.denom.isStandard(x, U));
        sum += x;
    }
    try expectEqual(1370 * U + 7, sum);
}

test "a_payment_waits_a_draw_from_the_window_and_never_less_than_the_minimum" {
    var prng = std.Random.DefaultPrng.init(3);
    const p: anon.Policy = .{};
    var saw_spread = false;
    var first: ?u64 = null;
    for (0..200) |_| {
        const w = anon.timing.draw(prng.random(), 1000, &p);
        try expect(w.not_before >= 1000 + p.delay_min and w.not_before <= 1000 + p.delay_max);
        try expect(!w.ready(w.not_before - 1) and w.ready(w.not_before));
        if (first) |f| {
            if (f != w.not_before) saw_spread = true;
        } else first = w.not_before;
    }
    try expect(saw_spread);
    const reversed: anon.Policy = .{ .delay_min = 50, .delay_max = 10 };
    try expectEqual(@as(u64, 1050), anon.timing.draw(prng.random(), 1000, &reversed).not_before);
}
