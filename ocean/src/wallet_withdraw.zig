// NONOS Operating System (AGPL-3.0-or-later)

//! Value out of the pool: fresh withdrawal addresses derived one a
//! withdrawal and recorded as issued, a withdrawal through the policy's
//! submitter, and an unshield that refuses a recipient this wallet did not
//! issue or a withdrawal already used. `Wallet`'s methods of the same names
//! document each.

const std = @import("std");
const digest = @import("digest.zig");
const anon = @import("anon/mod.zig");
const wallet = @import("wallet.zig");
const types = @import("wallet_types.zig");
const Digest = digest.Digest;
const Wallet = wallet.Wallet;
const Payment = wallet.Payment;
const Withdrawal = wallet.Withdrawal;
const Settle = wallet.Settle;
const Error = wallet.Error;
const Issued = types.Issued;

pub fn freshAddress(self: *Wallet) Error!anon.fresh.Fresh {
    var sb = self.secret.bytes();
    defer std.crypto.secureZero(u8, &sb);
    const f = try anon.fresh.derive(&sb, self.fresh_next);
    try self.issued.append(self.alloc, .{ .address = f.address, .used = false });
    self.fresh_next += 1;
    return f;
}

pub fn withdraw(self: *Wallet, rng: std.Random, value: u64, asset_id: u64, clearing_price: u64, assoc_root: Digest, now: u64) Error!Withdrawal {
    if (self.policy.submitter == null and !self.policy.self_submit) return error.NoSubmitter;
    try self.standard(value, asset_id);
    var f = try freshAddress(self);
    errdefer f.wipe();
    const sub = self.policy.submitter orelse [_]u8{0} ** 20;
    const fee = if (self.policy.submitter != null) self.policy.relay_fee else 0;
    const p = try unshield(self, rng, f.address, value, fee, if (fee != 0) sub else [_]u8{0} ** 20, asset_id, clearing_price, assoc_root, now);
    return .{ .payment = p, .fresh = f };
}

pub fn unshield(self: *Wallet, rng: std.Random, recipient: [20]u8, value: u64, fee: u64, fee_recipient: [20]u8, asset_id: u64, clearing_price: u64, assoc_root: Digest, now: u64) Error!Payment {
    try self.standard(value, asset_id);
    const slot = issuedSlot(self, recipient);
    if (self.policy.fresh_withdrawals) {
        const s = slot orelse return error.RecipientNotFresh;
        if (s.used) return error.RecipientNotFresh;
    }
    const me = self.address();
    const st: Settle = .{ .public_amount = value, .fee = fee, .clearing_price = clearing_price, .recipient = recipient, .fee_recipient = fee_recipient };
    const p = try self.build(rng, &me, 0, asset_id, assoc_root, st, now);
    if (slot) |s| s.used = true;
    return p;
}

pub fn issuedSlot(self: *Wallet, a: [20]u8) ?*Issued {
    for (self.issued.items) |*i| {
        if (std.mem.eql(u8, &i.address, &a)) return i;
    }
    return null;
}
