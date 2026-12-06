// NONOS Operating System (AGPL-3.0-or-later)
//! Notes are the money. The wallet keeps sk in RAM, mirrors the pool tree
//! from L1 leaves, opens memos by trial, and shapes every payment as two
//! inputs and two outputs with the second output always to itself. A note
//! is spent only once it is old enough that its absorb and its spend do not
//! sit next to each other on chain.
//!
//! Anonymity is the default (`anon.Policy`): every spend goes out through a
//! submitter the relay fee pays, payee notes and public amounts come in
//! standard sizes, a payment carries the earliest block it may be submitted,
//! and withdrawals go to a fresh address derived for that withdrawal alone.
//! Turning any of it off is a named policy field, listed by
//! `Policy.warnings`.

const std = @import("std");
const field = @import("field.zig");
const digest = @import("digest.zig");
const poseidon = @import("poseidon.zig");
const key = @import("key.zig");
const note = @import("note.zig");
const tree = @import("tree.zig");
const spend = @import("spend.zig");
const memo = @import("memo.zig");
const anon = @import("anon/mod.zig");
const builder = @import("wallet_build.zig");
const withdrawal = @import("wallet_withdraw.zig");
const notes = @import("wallet_notes.zig");
const Digest = digest.Digest;
const Poseidon = poseidon.Poseidon;
const Note = note.Note;
const Allocator = std.mem.Allocator;
const types = @import("wallet_types.zig");
pub const MIN_AGE = types.MIN_AGE;
pub const Error = types.Error;
pub const Owned = types.Owned;
const Issued = types.Issued;
pub const Payment = types.Payment;
pub const Withdrawal = types.Withdrawal;
pub const Settle = types.Settle;

pub const Wallet = struct {
    alloc: Allocator,
    h: *const Poseidon,
    secret: key.Secret,
    keys: key.Keys,
    view: memo.ViewKey,
    tree: tree.Tree,
    owned: std.ArrayListUnmanaged(Owned),
    min_age: u64,
    policy: anon.Policy,
    /// The next fresh withdrawal index, and every address issued so far with
    /// whether a withdrawal used it.
    fresh_next: u64,
    issued: std.ArrayListUnmanaged(Issued),

    pub fn init(alloc: Allocator, h: *const Poseidon, seed: *const [32]u8) memo.Error!Wallet {
        var secret = key.Secret.fromSeed(seed);
        errdefer secret.wipe();
        const view = try memo.ViewKey.fromSecret(&secret);
        return .{
            .alloc = alloc,
            .h = h,
            .secret = secret,
            .keys = secret.derive(h),
            .view = view,
            .tree = tree.Tree.init(alloc, h),
            .owned = .{},
            .min_age = MIN_AGE,
            .policy = .{},
            .fresh_next = 0,
            .issued = .{},
        };
    }

    pub fn deinit(self: *Wallet) void {
        for (self.owned.items) |*o| o.note.wipe();
        self.owned.deinit(self.alloc);
        self.issued.deinit(self.alloc);
        self.tree.deinit();
        self.view.wipe();
        self.secret.wipe();
    }

    pub fn address(self: *const Wallet) memo.Address {
        return self.view.address(self.keys.spend_pk);
    }

    /// Every leaf the pool commits, in order, ours or not.
    pub fn absorb(self: *Wallet, cm: Digest) tree.Error!usize {
        return self.tree.insert(cm);
    }

    /// Ours when the memo opens and its note, under our spend key, commits to
    /// the leaf. The opening carries no key, so a note sealed to our view key
    /// but committed under a foreign spend key fails that check and is named.
    pub fn receive(self: *Wallet, m: *const memo.Memo, leaf_index: usize, block: u64) Error!bool {
        return notes.receive(self, m, leaf_index, block);
    }

    pub fn attest(self: *Wallet, leaf_index: usize, w: tree.Witness) Error!void {
        return notes.attest(self, leaf_index, w);
    }

    /// A payment that did not settle gives its inputs back.
    pub fn release(self: *Wallet, p: *const Payment) void {
        return notes.release(self, p);
    }

    /// Whether `o` can fund a payment in `asset_id` (`wallet_build.zig`).
    pub fn usable(o: *const Owned, asset_id: u64) bool {
        return !o.spent and o.note.asset_id == asset_id;
    }

    /// Whether `o` is old enough to spend at `now` (`wallet_build.zig`).
    pub fn mature(self: *const Wallet, o: *const Owned, now: u64) bool {
        return now >= o.block and now - o.block >= self.min_age;
    }

    pub fn balance(self: *const Wallet, asset_id: u64) u64 {
        return notes.balance(self, asset_id);
    }

    /// What can be spent at block `now`.
    pub fn spendable(self: *const Wallet, asset_id: u64, now: u64) u64 {
        return notes.spendable(self, asset_id, now);
    }

    /// A private transfer, sent the way the policy says: through its
    /// submitter for its relay fee, or refused when there is none and
    /// self-submission is not opted into. The amount is a standard size.
    pub fn pay(self: *Wallet, rng: std.Random, to: *const memo.Address, value: u64, asset_id: u64, assoc_root: Digest, now: u64) Error!Payment {
        try self.standard(value, asset_id);
        return self.build(rng, to, value, asset_id, assoc_root, try self.transferSettle(), now);
    }

    /// The settle fields a transfer carries under the policy.
    fn transferSettle(self: *const Wallet) Error!Settle {
        if (self.policy.submitter) |sub| {
            return .{ .public_amount = 0, .fee = self.policy.relay_fee, .clearing_price = 0, .recipient = [_]u8{0} ** 20, .fee_recipient = if (self.policy.relay_fee != 0) sub else [_]u8{0} ** 20 };
        }
        if (!self.policy.self_submit) return error.NoSubmitter;
        return types.TRANSFER;
    }

    /// Refuses a value outside the policy's standard sizes (`wallet_withdraw.zig`).
    pub fn standard(self: *const Wallet, value: u64, asset_id: u64) Error!void {
        if (!self.policy.standard_notes) return;
        const unit = self.policy.unit orelse anon.denom.unitFor(asset_id) orelse return error.UnknownAsset;
        if (!anon.denom.isStandard(value, unit)) return error.NonStandardAmount;
    }

    /// How many notes a spend of our note at `leaf_index` hides among.
    pub fn anonymitySet(self: *const Wallet, leaf_index: usize) anon.set.Set {
        return anon.set.measure(self.tree.len(), leaf_index, self.policy.min_set);
    }

    /// The next fresh withdrawal address, recorded as issued.
    pub fn freshAddress(self: *Wallet) Error!anon.fresh.Fresh {
        return withdrawal.freshAddress(self);
    }

    /// Value out of the pool to a fresh address derived for it alone, through
    /// the policy's submitter; the relay fee pays the gas, so the address
    /// needs no funding. `value` is a standard size.
    pub fn withdraw(self: *Wallet, rng: std.Random, value: u64, asset_id: u64, clearing_price: u64, assoc_root: Digest, now: u64) Error!Withdrawal {
        return withdrawal.withdraw(self, rng, value, asset_id, clearing_price, assoc_root, now);
    }

    /// A private transfer someone else submits: `fee` pays `submitter`, and
    /// the proof binds both, so the transaction carries nothing of the
    /// sender's and a copier cannot take the fee.
    pub fn payVia(self: *Wallet, rng: std.Random, to: *const memo.Address, value: u64, asset_id: u64, assoc_root: Digest, fee: u64, submitter: [20]u8, now: u64) Error!Payment {
        return builder.payVia(self, rng, to, value, asset_id, assoc_root, fee, submitter, now);
    }

    /// Value leaves the pool to an L1 address; both note outputs stay ours.
    /// `fee_recipient` is the submitter a nonzero fee pays, zero when fee is.
    /// Under the default policy the recipient must be a fresh address this
    /// wallet issued and no withdrawal used, and `value` a standard size.
    pub fn unshield(self: *Wallet, rng: std.Random, recipient: [20]u8, value: u64, fee: u64, fee_recipient: [20]u8, asset_id: u64, clearing_price: u64, assoc_root: Digest, now: u64) Error!Payment {
        return withdrawal.unshield(self, rng, recipient, value, fee, fee_recipient, asset_id, clearing_price, assoc_root, now);
    }

    /// The two largest mature notes into one note to self: the step a
    /// payment above any two notes runs first. On chain it is a transfer.
    pub fn merge(self: *Wallet, rng: std.Random, asset_id: u64, assoc_root: Digest, now: u64) Error!Payment {
        const two = try builder.largestTwo(self, asset_id, now);
        const s = two[1] orelse return error.NeedsChain;
        const me = self.address();
        const total = @as(u128, two[0].?.note.value) + s.note.value;
        if (total > std.math.maxInt(u64)) return error.ValueOverflow;
        return self.build(rng, &me, @intCast(total), asset_id, assoc_root, try self.transferSettle(), now);
    }

    /// Funds and builds a payment (`wallet_build.zig`).
    pub fn build(self: *Wallet, rng: std.Random, to: *const memo.Address, value: u64, asset_id: u64, assoc_root: Digest, st: Settle, now: u64) Error!Payment {
        return builder.build(self, rng, to, value, asset_id, assoc_root, st, now);
    }
};
