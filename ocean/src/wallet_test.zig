// NONOS Operating System (AGPL-3.0-or-later)

//! The wallet's payments: one lands with its change, a note waits until old
//! enough, a failed settlement returns its inputs, an unattested note is not
//! spent, and notes merge.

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
const fx = @import("wallet_test_fixture.zig");
const SEED_A = fx.SEED_A;
const SEED_B = fx.SEED_B;
const LANDED = fx.LANDED;
const NOW = fx.NOW;
const Pair = fx.Pair;

test "a_payment_lands_in_the_payee_and_change_returns_to_the_payer" {
    const h = Poseidon.init();
    var p = try Pair.init(&h);
    defer p.deinit();
    var prng = std.Random.DefaultPrng.init(31);
    const rng = prng.random();
    _ = try p.fund(&h, rng, 1000, LANDED);
    try expectEqual(1000, p.a.balance(0));
    try expectEqual(0, p.b.balance(0));

    const pay = try p.a.pay(rng, &p.b.address(), 300, 0, p.assoc.root(), NOW);
    try expectEqual(0, pay.intent[24]);
    try expectEqual(0, p.a.balance(0));

    try p.settle(&h, &pay, NOW + 1);
    try expectEqual(300, p.b.balance(0));
    try expectEqual(700, p.a.balance(0));
}

test "a_note_is_not_spent_before_it_is_old_enough" {
    const h = Poseidon.init();
    var p = try Pair.init(&h);
    defer p.deinit();
    var prng = std.Random.DefaultPrng.init(32);
    const rng = prng.random();
    _ = try p.fund(&h, rng, 1000, LANDED);
    try expectError(error.Immature, p.a.pay(rng, &p.b.address(), 300, 0, p.assoc.root(), LANDED));
    try expectError(error.Immature, p.a.pay(rng, &p.b.address(), 300, 0, p.assoc.root(), LANDED + wallet.MIN_AGE - 1));
    try expectEqual(0, p.a.spendable(0, LANDED));
    try expectEqual(1000, p.a.spendable(0, LANDED + wallet.MIN_AGE));
    _ = try p.a.pay(rng, &p.b.address(), 300, 0, p.assoc.root(), LANDED + wallet.MIN_AGE);
}

test "a_payment_that_did_not_settle_gives_its_inputs_back" {
    const h = Poseidon.init();
    var p = try Pair.init(&h);
    defer p.deinit();
    var prng = std.Random.DefaultPrng.init(33);
    const rng = prng.random();
    _ = try p.fund(&h, rng, 1000, LANDED);
    const pay = try p.a.pay(rng, &p.b.address(), 300, 0, p.assoc.root(), NOW);
    try expectEqual(0, p.a.balance(0));
    p.a.release(&pay);
    try expectEqual(1000, p.a.balance(0));
}

test "an_unattested_note_cannot_be_spent" {
    const h = Poseidon.init();
    var p = try Pair.init(&h);
    defer p.deinit();
    var prng = std.Random.DefaultPrng.init(34);
    const rng = prng.random();
    const n = Note.fresh(rng, 50, 0, p.a.keys.spend_pk);
    const cm = n.cm(&h);
    const ia = try p.a.absorb(cm);
    const m = try memo.seal(rng, &p.a.address(), &n, &cm);
    try expect(try p.a.receive(&m, ia, LANDED));
    try expectError(error.NotAttested, p.a.pay(rng, &p.b.address(), 10, 0, p.assoc.root(), NOW));
}
