// NONOS Operating System (AGPL-3.0-or-later)

//! The wallet's types: why it refuses, the notes it holds, a payment it
//! builds, a withdrawal and its fresh address, and a settlement's public part.

const std = @import("std");
const field = @import("field.zig");
const note = @import("note.zig");
const tree = @import("tree.zig");
const spend = @import("spend.zig");
const memo = @import("memo.zig");
const anon = @import("anon/mod.zig");
const Note = note.Note;
const Allocator = std.mem.Allocator;

/// Blocks a note waits after its leaf lands before the wallet will spend it.
pub const MIN_AGE: u64 = 32;

/// Why the wallet refused.
pub const Error = error{
    MemoLeafMismatch,
    NotAttested,
    Insufficient,
    Immature,
    NeedsChain,
    UnknownNote,
    /// No submitter is configured and self-submission is not opted into.
    NoSubmitter,
    /// A payee amount or a public amount outside the standard sizes.
    NonStandardAmount,
    /// An asset with no standard unit in the table, and none in the policy.
    UnknownAsset,
    /// A withdrawal to an address this wallet did not derive for it, or to
    /// one a withdrawal already used.
    RecipientNotFresh,
} || tree.Error || spend.Error || memo.Error || anon.fresh.Error || Allocator.Error;

/// A note the wallet holds, where it landed and whether it is spent.
pub const Owned = struct {
    note: Note,
    leaf_index: usize,
    /// The block the leaf landed in.
    block: u64,
    /// The registry's opening under the association set; none until attested.
    assoc: ?tree.Witness,
    spent: bool,
};

/// A fresh withdrawal address and whether a withdrawal used it.
pub const Issued = struct {
    address: [20]u8,
    used: bool,
};

/// A built payment: the spend, its intent, its sealed memos and its window.
pub const Payment = struct {
    spend: spend.Spend,
    intent: [spend.WORDS]field.Fp,
    /// memos[i] opens outputs[i]; one is the payee's, one is the payer's own.
    memos: [2]memo.Memo,
    /// The earliest block the payment may be submitted in.
    window: anon.timing.Window,
};

/// A withdrawal and the fresh address it pays. The address's key is the
/// caller's to keep; `fresh.wipe()` clears this copy.
pub const Withdrawal = struct {
    payment: Payment,
    fresh: anon.fresh.Fresh,
};

/// A settlement's public part: zero for a transfer (`wallet_build.zig` reads it).
pub const Settle = struct {
    public_amount: u64,
    fee: u64,
    clearing_price: u64,
    recipient: [20]u8,
    fee_recipient: [20]u8 = [_]u8{0} ** 20,
};

/// A transfer's public part: nothing leaves the pool and no fee is paid.
pub const TRANSFER: Settle = .{ .public_amount = 0, .fee = 0, .clearing_price = 0, .recipient = [_]u8{0} ** 20 };
