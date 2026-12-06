// NONOS Operating System (AGPL-3.0-or-later)

//! Writing the witness: a short buffer is refused, a one-note wallet writes, and
//! the client's words are the published vector's.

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

test "a_short_buffer_is_refused" {
    const h = Poseidon.init();
    var sc = try Scene.init(std.testing.allocator, &h);
    defer sc.deinit();
    const sp = try sc.transfer();
    var small: [16]u64 = undefined;
    try expectError(error.Overflow, witness.write(&small, &sp, &SECRETS));
}

test "a_wallet_with_one_note_can_write_its_witness" {
    const h = Poseidon.init();
    var sc = try Scene.init(std.testing.allocator, &h);
    defer sc.deinit();
    var sp = try sc.transfer();
    sp.inputs[1] = .{ .dummy = .{
        .value = 0,
        .asset_id = 0,
        .spend_pk = sc.notes[0].spend_pk,
        .blinding = .{ 1, 2, 3, 4 },
    } };
    sp.outputs[0].value = 700;
    sp.outputs[1].value = 0;
    sp.public_amount = 200;
    sp.fee = 100;

    const need = witness.wordsAt(tree.DEPTH);
    const buf = try std.testing.allocator.alloc(u64, need);
    defer std.testing.allocator.free(buf);
    try expectEqual(need, try witness.write(buf, &sp, &SECRETS));

    const o = witness.Offsets;
    // The real input keeps its own opening, at the offset the reader takes it
    // from, and the dummy's is zero throughout.
    try expectEqual(@as(u64, 0), buf[o.pool]);
    const one = o.pool + 1 + tree.DEPTH * 4;
    try expectEqual(@as(u64, 0), buf[one]);
    for (buf[one + 1 ..][0 .. tree.DEPTH * 4]) |v| try expectEqual(@as(u64, 0), v);
    // And the fields after the openings have not moved.
    try expectEqual(sc.pool.root(), buf[o.noteRoot(tree.DEPTH)..][0..4].*);
    try expectEqual(@as(u64, 700), buf[o.outputs]);
}

test "the_client_writes_the_words_the_vector_publishes" {
    const h = Poseidon.init();
    var sc = try Scene.init(std.testing.allocator, &h);
    defer sc.deinit();
    const sp = try sc.transfer();

    const buf = try std.testing.allocator.alloc(u64, witness.wordsAt(tree.DEPTH));
    defer std.testing.allocator.free(buf);
    try expectEqual(@as(usize, 586), try witness.write(buf, &sp, &SECRETS));

    const o = witness.Offsets;
    try expectEqual(@as(u64, 5642825990034174002), buf[o.magic]);
    try expectEqual(@as(u64, 32), buf[o.depth_word]);
    try expectEqual(NOTE_ROOT, buf[o.noteRoot(tree.DEPTH)..][0..4].*);
    try expectEqual(ASSOC_ROOT, buf[o.assocRoot(tree.DEPTH)..][0..4].*);

    const s = o.scalars(tree.DEPTH);
    try expectEqual(@as(u64, 200), buf[s]);
    try expectEqual(@as(u64, 100), buf[s + 1]);
    try expectEqual(@as(u64, 0), buf[s + 2]);
    try expectEqual(@as(u64, 1000000), buf[s + 3]);
}
