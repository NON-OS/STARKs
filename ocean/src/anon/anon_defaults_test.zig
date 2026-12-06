// NONOS Operating System (AGPL-3.0-or-later)

//! The wallet applies each anonymity default without being asked: submitter,
//! standard sizes, fresh withdrawal addresses, scanning.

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

test "a_fresh_address_is_the_ethereum_address_of_its_key" {
    // Private key 1: the generator's address, the published vector.
    var one = [_]u8{0} ** 32;
    one[31] = 1;
    const a = try anon.fresh.addressOf(&one);
    var want: [20]u8 = undefined;
    _ = try std.fmt.hexToBytes(&want, "7e5f4552091a69125d5dfcb7b8c2659029395bdf");
    try expectEqual(want, a);

    const secret = [_]u8{9} ** 32;
    var f0 = try anon.fresh.derive(&secret, 0);
    defer f0.wipe();
    var f0b = try anon.fresh.derive(&secret, 0);
    defer f0b.wipe();
    var f1 = try anon.fresh.derive(&secret, 1);
    defer f1.wipe();
    try expectEqual(f0.address, f0b.address);
    try expect(!std.mem.eql(u8, &f0.address, &f1.address));
    try expectEqual(f0.address, try anon.fresh.addressOf(&f0.sk));
    var other = try anon.fresh.derive(&([_]u8{8} ** 32), 0);
    defer other.wipe();
    try expect(!std.mem.eql(u8, &f0.address, &other.address));
}

test "the_anonymity_set_counts_what_landed_since_and_warns_when_small" {
    const s = anon.set.measure(250, 100, 100);
    try expectEqual(@as(usize, 250), s.total);
    try expectEqual(@as(usize, 149), s.since);
    try expect(!s.small);
    try expect(anon.set.measure(150, 100, 100).small);
    try expectEqual(@as(usize, 0), anon.set.measure(10, 20, 100).since);
}

test "by_default_a_payment_goes_through_a_submitter_or_not_at_all" {
    const h = Poseidon.init();
    var prng = std.Random.DefaultPrng.init(41);
    const rng = prng.random();
    var f = try Funded.init(&h, rng, 10 * U);
    defer f.deinit();
    var payee = try Wallet.init(std.testing.allocator, &h, &([_]u8{6} ** 32));
    defer payee.deinit();

    try expectError(error.NoSubmitter, f.w.pay(rng, &payee.address(), 5 * U, 0, f.assoc.root(), NOW));

    f.w.policy.submitter = SUBMITTER;
    f.w.policy.relay_fee = U;
    const p = try f.w.pay(rng, &payee.address(), 5 * U, 0, f.assoc.root(), NOW);
    try expectEqual(field.reduce(U), p.intent[spend.FEE]);
    try expectEqual(spend.addressLimbs(&SUBMITTER), p.intent[spend.FEE_RECIPIENT..][0..4].*);
    try expect(p.window.not_before >= NOW + anon.policy.DELAY_MIN);
}

test "by_default_a_payee_amount_is_a_standard_size" {
    const h = Poseidon.init();
    var prng = std.Random.DefaultPrng.init(42);
    const rng = prng.random();
    var f = try Funded.init(&h, rng, 10 * U);
    defer f.deinit();
    f.w.policy.submitter = SUBMITTER;
    var payee = try Wallet.init(std.testing.allocator, &h, &([_]u8{6} ** 32));
    defer payee.deinit();
    try expectError(error.NonStandardAmount, f.w.pay(rng, &payee.address(), 3 * U, 0, f.assoc.root(), NOW));
}

test "by_default_a_withdrawal_goes_to_a_fresh_address_used_once" {
    const h = Poseidon.init();
    var prng = std.Random.DefaultPrng.init(43);
    const rng = prng.random();
    var f = try Funded.init(&h, rng, 10 * U);
    defer f.deinit();
    f.w.policy.submitter = SUBMITTER;
    f.w.policy.relay_fee = U;

    const foreign: [20]u8 = [_]u8{0xAA} ** 20;
    try expectError(error.RecipientNotFresh, f.w.unshield(rng, foreign, 5 * U, U, SUBMITTER, 0, 1, f.assoc.root(), NOW));

    var wd = try f.w.withdraw(rng, 5 * U, 0, 1, f.assoc.root(), NOW);
    defer wd.fresh.wipe();
    try expectEqual(spend.addressLimbs(&wd.fresh.address), wd.payment.intent[spend.RECIPIENT..][0..4].*);
    try expectEqual(wd.fresh.address, try anon.fresh.addressOf(&wd.fresh.sk));

    // The address is spent: a second withdrawal to it is refused.
    f.w.release(&wd.payment);
    try expectError(error.RecipientNotFresh, f.w.unshield(rng, wd.fresh.address, 5 * U, U, SUBMITTER, 0, 1, f.assoc.root(), NOW));
}

test "scanning_absorbs_every_leaf_keeps_ours_and_refuses_a_gap" {
    const h = Poseidon.init();
    var prng = std.Random.DefaultPrng.init(44);
    const rng = prng.random();
    var w = try Wallet.init(std.testing.allocator, &h, &([_]u8{7} ** 32));
    defer w.deinit();
    var other = try Wallet.init(std.testing.allocator, &h, &([_]u8{5} ** 32));
    defer other.deinit();

    var events: [4]anon.scan.Event = undefined;
    for (0..4) |i| {
        const mine = i % 2 == 0;
        const who = if (mine) &w else &other;
        const n = Note.fresh(rng, (i + 1) * U, 0, who.keys.spend_pk);
        const cm = n.cm(&h);
        events[i] = .{ .leaf_index = i, .cm = cm, .memo = try memo.seal(rng, &who.address(), &n, &cm), .block = LANDED };
    }
    const r = try anon.scan.scan(&w, &events);
    try expectEqual(@as(usize, 4), r.absorbed);
    try expectEqual(@as(usize, 2), r.ours);
    try expectEqual(@as(u64, 4 * U), w.balance(0));

    var skip = events[0];
    skip.leaf_index = 9;
    try expectError(error.Gap, anon.scan.scan(&w, &[_]anon.scan.Event{skip}));
}
