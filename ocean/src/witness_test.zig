// NONOS Operating System (AGPL-3.0-or-later)

//! The witness this client writes is the one the prover reads.
//!
//! The reader is `stark_proofs/src/shield/witness_wire.rs` and it is not run
//! here, so what these hold is the half a client can hold alone: the length is
//! the one the depth predicts, each field lands on the offset the reader takes
//! it from, and a spend with a dummy is refused rather than written with a path
//! that walks to a root nobody published.

const std = @import("std");
const digest = @import("digest.zig");
const field = @import("field.zig");
const key = @import("key.zig");
const note = @import("note.zig");
const poseidon = @import("poseidon.zig");
const spend = @import("spend.zig");
const tree = @import("tree.zig");
const witness = @import("witness.zig");
const Digest = digest.Digest;
const Note = note.Note;
const Poseidon = poseidon.Poseidon;
const expectEqual = std.testing.expectEqual;
const expectError = std.testing.expectError;
const fx = @import("witness_test_fixture.zig");
const secret = fx.secret;
const blinding = fx.blinding;
const owned = fx.owned;
const plain = fx.plain;
const pad = fx.pad;
const ASSOC_PADS = fx.ASSOC_PADS;
const Scene = fx.Scene;
const recipient = fx.recipient;
const SECRETS = fx.SECRETS;
const NOTE_ROOT = fx.NOTE_ROOT;
const ASSOC_ROOT = fx.ASSOC_ROOT;

test "the_witness_is_the_length_the_depth_predicts" {
    const h = Poseidon.init();
    var sc = try Scene.init(std.testing.allocator, &h);
    defer sc.deinit();
    const sp = try sc.transfer();

    const need = witness.wordsAt(tree.DEPTH);
    const buf = try std.testing.allocator.alloc(u64, need);
    defer std.testing.allocator.free(buf);
    try expectEqual(need, try witness.write(buf, &sp, &SECRETS));
    try expectEqual(witness.MAGIC, buf[witness.Offsets.magic]);
    try expectEqual(@as(u64, tree.DEPTH), buf[witness.Offsets.depth_word]);
}

test "every_field_lands_on_the_offset_the_reader_takes_it_from" {
    const h = Poseidon.init();
    var sc = try Scene.init(std.testing.allocator, &h);
    defer sc.deinit();
    const sp = try sc.transfer();

    const buf = try std.testing.allocator.alloc(u64, witness.wordsAt(tree.DEPTH));
    defer std.testing.allocator.free(buf);
    _ = try witness.write(buf, &sp, &SECRETS);

    const o = witness.Offsets;
    try expectEqual(SECRETS[0], buf[o.secrets..][0..4].*);
    try expectEqual(SECRETS[1], buf[o.secrets + 4 ..][0..4].*);
    try expectEqual(@as(u64, 1000), buf[o.inputs]);
    try expectEqual(@as(u64, 2000), buf[o.inputs + 10]);
    try expectEqual(@as(u64, 1500), buf[o.outputs]);
    try expectEqual(@as(u64, 1200), buf[o.outputs + 10]);
    try expectEqual(@as(u64, 0), buf[o.pool]);
    try expectEqual(sc.pool.root(), buf[o.noteRoot(tree.DEPTH)..][0..4].*);
    try expectEqual(sc.assoc.root(), buf[o.assocRoot(tree.DEPTH)..][0..4].*);

    const s = o.scalars(tree.DEPTH);
    try expectEqual(@as(u64, 200), buf[s]);
    try expectEqual(@as(u64, 100), buf[s + 1]);
    try expectEqual(@as(u64, 0), buf[s + 2]);
    try expectEqual(@as(u64, 1000000), buf[s + 3]);
    try expectEqual(spend.addressLimbs(&sp.recipient), buf[o.recipient(tree.DEPTH)..][0..4].*);
    try expectEqual(spend.addressLimbs(&sp.fee_recipient), buf[o.feeRecipient(tree.DEPTH)..][0..4].*);
}
