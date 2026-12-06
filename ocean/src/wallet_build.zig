// NONOS Operating System (AGPL-3.0-or-later)

//! How the wallet funds and builds a payment: the notes it selects (largest
//! first, one when it covers the amount, else the two largest), the two inputs
//! and two outputs it shapes with change to itself in a random order, and the
//! intent and memos it seals.

const std = @import("std");
const digest = @import("digest.zig");
const note = @import("note.zig");
const spend = @import("spend.zig");
const memo = @import("memo.zig");
const anon = @import("anon/mod.zig");
const wallet = @import("wallet.zig");
const Digest = digest.Digest;
const Note = note.Note;
const Wallet = wallet.Wallet;
const Owned = wallet.Owned;
const Payment = wallet.Payment;
const Settle = wallet.Settle;
const Error = wallet.Error;

pub fn build(self: *Wallet, rng: std.Random, to: *const memo.Address, value: u64, asset_id: u64, assoc_root: Digest, st: Settle, now: u64) Error!Payment {
    const need: u128 = @as(u128, value) + st.public_amount + st.fee;
    const picked = try select(self, asset_id, need, now);
    var inputs: [2]spend.Input = undefined;
    var have: u128 = 0;
    for (0..2) |i| {
        if (picked[i]) |o| {
            inputs[i] = .{ .real = .{
                .note = o.note,
                .pool = try self.tree.witness(o.leaf_index),
                .assoc = o.assoc orelse return error.NotAttested,
            } };
            have += o.note.value;
        } else {
            inputs[i] = .{ .dummy = Note.fresh(rng, 0, asset_id, self.keys.spend_pk) };
        }
    }
    const change: u64 = @intCast(have - need);
    var outputs: [2]Note = .{
        Note.fresh(rng, value, asset_id, to.spend_pk),
        Note.fresh(rng, change, asset_id, self.keys.spend_pk),
    };
    var addrs: [2]memo.Address = .{ to.*, self.address() };
    if (rng.boolean()) {
        std.mem.swap(Note, &outputs[0], &outputs[1]);
        std.mem.swap(memo.Address, &addrs[0], &addrs[1]);
    }
    if (rng.boolean()) std.mem.swap(spend.Input, &inputs[0], &inputs[1]);
    const s: spend.Spend = .{
        .note_root = self.tree.root(),
        .assoc_root = assoc_root,
        .inputs = inputs,
        .outputs = outputs,
        .public_amount = st.public_amount,
        .fee = st.fee,
        .asset_id = asset_id,
        .clearing_price = st.clearing_price,
        .recipient = st.recipient,
        .fee_recipient = st.fee_recipient,
    };
    const intent = try s.intent(self.h, &self.keys.nk);
    var memos: [2]memo.Memo = undefined;
    for (0..2) |i| {
        const cm = outputs[i].cm(self.h);
        memos[i] = try memo.seal(rng, &addrs[i], &outputs[i], &cm);
    }
    for (picked) |p| {
        if (p) |o| o.spent = true;
    }
    return .{ .spend = s, .intent = intent, .memos = memos, .window = anon.timing.draw(rng, now, &self.policy) };
}

pub fn largestTwo(self: *Wallet, asset_id: u64, now: u64) Error![2]?*Owned {
    var best: ?*Owned = null;
    var second: ?*Owned = null;
    for (self.owned.items) |*o| {
        if (!Wallet.usable(o, asset_id) or !self.mature(o, now)) continue;
        if (best == null or o.note.value > best.?.note.value) {
            second = best;
            best = o;
        } else if (second == null or o.note.value > second.?.note.value) {
            second = o;
        }
    }
    if (best == null) {
        return if (self.balance(asset_id) > 0) error.Immature else error.Insufficient;
    }
    return .{ best, second };
}

/// Largest first: one note when it covers the amount, else the two
/// largest, else `merge` first. Immature when the balance would cover it
/// but the mature part does not.
pub fn select(self: *Wallet, asset_id: u64, need: u128, now: u64) Error![2]?*Owned {
    const two = try largestTwo(self, asset_id, now);
    const b = two[0].?;
    if (b.note.value >= need) return .{ b, null };
    const s = two[1] orelse return short(self, asset_id, need, now);
    if (@as(u128, b.note.value) + s.note.value >= need) return .{ b, s };
    return short(self, asset_id, need, now);
}

pub fn short(self: *Wallet, asset_id: u64, need: u128, now: u64) Error {
    if (self.spendable(asset_id, now) >= need) return error.NeedsChain;
    if (self.balance(asset_id) >= need) return error.Immature;
    return error.Insufficient;
}

/// A private transfer someone else submits (`Wallet.payVia`).
pub fn payVia(self: *Wallet, rng: std.Random, to: *const memo.Address, value: u64, asset_id: u64, assoc_root: Digest, fee: u64, submitter: [20]u8, now: u64) Error!Payment {
    try self.standard(value, asset_id);
    const st: Settle = .{ .public_amount = 0, .fee = fee, .clearing_price = 0, .recipient = [_]u8{0} ** 20, .fee_recipient = submitter };
    return self.build(rng, to, value, asset_id, assoc_root, st, now);
}
