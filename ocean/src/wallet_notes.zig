// NONOS Operating System (AGPL-3.0-or-later)

//! The notes a wallet holds through their life: a memo received and checked
//! against its leaf, an attestation recorded, a failed payment's inputs given
//! back, and the balances held and spendable. `Wallet`'s methods of the same
//! names document each.

const std = @import("std");
const digest = @import("digest.zig");
const tree = @import("tree.zig");
const memo = @import("memo.zig");
const wallet = @import("wallet.zig");
const Digest = digest.Digest;
const Wallet = wallet.Wallet;
const Owned = wallet.Owned;
const Payment = wallet.Payment;
const Error = wallet.Error;

pub fn receive(self: *Wallet, m: *const memo.Memo, leaf_index: usize, block: u64) Error!bool {
    const cm = try self.tree.leaf(leaf_index);
    var n = memo.open(&self.view, m, &cm, self.keys.spend_pk) catch |e| {
        if (e == error.NotForUs) return false;
        return e;
    };
    defer n.wipe();
    if (!digest.eql(&n.cm(self.h), &cm)) return error.MemoLeafMismatch;
    try self.owned.append(self.alloc, .{
        .note = n,
        .leaf_index = leaf_index,
        .block = block,
        .assoc = null,
        .spent = false,
    });
    return true;
}

pub fn attest(self: *Wallet, leaf_index: usize, w: tree.Witness) Error!void {
    for (self.owned.items) |*o| {
        if (o.leaf_index == leaf_index) {
            o.assoc = w;
            return;
        }
    }
    return error.UnknownNote;
}

pub fn release(self: *Wallet, p: *const Payment) void {
    for (&p.spend.inputs) |*in| {
        switch (in.*) {
            .real => |*r| mark(self, r.pool.leaf_index, false),
            .dummy => {},
        }
    }
}

pub fn mark(self: *Wallet, leaf_index: u64, spent: bool) void {
    for (self.owned.items) |*o| {
        if (o.leaf_index == leaf_index) o.spent = spent;
    }
}

pub fn balance(self: *const Wallet, asset_id: u64) u64 {
    var sum: u64 = 0;
    for (self.owned.items) |*o| {
        if (Wallet.usable(o, asset_id)) sum +|= o.note.value;
    }
    return sum;
}

pub fn spendable(self: *const Wallet, asset_id: u64, now: u64) u64 {
    var sum: u64 = 0;
    for (self.owned.items) |*o| {
        if (Wallet.usable(o, asset_id) and self.mature(o, now)) sum +|= o.note.value;
    }
    return sum;
}
