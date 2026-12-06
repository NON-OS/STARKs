// NONOS Operating System (AGPL-3.0-or-later)

//! Memos the wallet opens or names, and what it exposes: only its address.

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

test "two_notes_merge_and_a_payment_above_them_needs_a_chain" {
    const h = Poseidon.init();
    var p = try Pair.init(&h);
    defer p.deinit();
    var prng = std.Random.DefaultPrng.init(35);
    const rng = prng.random();
    _ = try p.fund(&h, rng, 600, LANDED);
    _ = try p.fund(&h, rng, 500, LANDED);
    _ = try p.fund(&h, rng, 400, LANDED);
    try expectError(error.Insufficient, p.a.pay(rng, &p.b.address(), 1501, 0, p.assoc.root(), NOW));
    try expectError(error.NeedsChain, p.a.pay(rng, &p.b.address(), 1200, 0, p.assoc.root(), NOW));

    const merged = try p.a.merge(rng, 0, p.assoc.root(), NOW);
    try expectEqual(0, merged.intent[24]);
    try p.settle(&h, &merged, NOW + 1);
    try expectEqual(1500, p.a.balance(0));
    try expectEqual(0, p.b.balance(0));

    const later = NOW + 1 + wallet.MIN_AGE;
    const pay = try p.a.pay(rng, &p.b.address(), 1200, 0, p.assoc.root(), later);
    try p.settle(&h, &pay, later + 1);
    try expectEqual(1200, p.b.balance(0));
    try expectEqual(300, p.a.balance(0));
}

test "a_memo_under_our_view_key_but_a_foreign_spend_key_does_not_commit" {
    const h = Poseidon.init();
    var p = try Pair.init(&h);
    defer p.deinit();
    var prng = std.Random.DefaultPrng.init(36);
    const rng = prng.random();
    const n = Note.fresh(rng, 5, 0, p.b.keys.spend_pk);
    const cm = n.cm(&h);
    const ia = try p.a.absorb(cm);
    const to = p.a.view.address(p.b.keys.spend_pk);
    try expect(!digest.eql(&to.spend_pk, &p.a.keys.spend_pk));
    const m = try memo.seal(rng, &to, &n, &cm);
    try expectError(error.MemoLeafMismatch, p.a.receive(&m, ia, LANDED));
}

test "a_memo_whose_note_does_not_commit_to_its_leaf_is_named" {
    const h = Poseidon.init();
    var p = try Pair.init(&h);
    defer p.deinit();
    var prng = std.Random.DefaultPrng.init(37);
    const rng = prng.random();
    const n = Note.fresh(rng, 5, 0, p.a.keys.spend_pk);
    const other = digest.tag(9);
    const ia = try p.a.absorb(other);
    const m = try memo.seal(rng, &p.a.address(), &n, &other);
    try expectError(error.MemoLeafMismatch, p.a.receive(&m, ia, LANDED));
}

test "the_wallet_never_exposes_more_than_its_address" {
    const h = Poseidon.init();
    var p = try Pair.init(&h);
    defer p.deinit();
    const addr = p.a.address();
    try expectEqual(p.a.keys.spend_pk, addr.spend_pk);
    try expectEqual(p.a.view.ek, addr.ek);
    try expect(!digest.eql(&p.a.secret.sk, &addr.spend_pk));
    try expect(!digest.eql(&p.a.keys.nk, &addr.spend_pk));
}
