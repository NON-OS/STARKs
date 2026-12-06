// NONOS Operating System (AGPL-3.0-or-later)

//! What `witness_test.zig` and `witness_layout_test.zig` share: fixtures and helpers.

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

/// spec/shield-witness.json's spend, rebuilt from its own seeds.
///
/// The same seeds the circuit's fixture uses: secrets are `seed*16 + i + 1`,
/// blindings `seed + 5 .. seed + 8`, and an output's spend key `seed + 1 .. 4`.
/// Both notes take blinding seed zero, and the two inputs are owned by two
/// different secrets, which is the shape the vector was written from.
pub fn secret(seed: u64) Digest {
    var sk: Digest = undefined;
    for (0..4) |i| sk[i] = field.reduce(seed * 16 + @as(u64, @intCast(i)) + 1);
    return sk;
}

pub fn blinding(seed: u64) Digest {
    var b: Digest = undefined;
    for (0..4) |i| b[i] = field.reduce(seed + 5 + @as(u64, @intCast(i)));
    return b;
}

pub fn owned(h: *const Poseidon, sk: Digest, seed: u64, value: u64) !Note {
    const s = try key.Secret.fromLimbs(&sk);
    return .{
        .value = value,
        .asset_id = 0,
        .spend_pk = s.derive(h).spend_pk,
        .blinding = blinding(seed),
    };
}

pub fn plain(seed: u64, value: u64) Note {
    var pk: Digest = undefined;
    for (0..4) |i| pk[i] = field.reduce(seed + 1 + @as(u64, @intCast(i)));
    return .{ .value = value, .asset_id = 0, .spend_pk = pk, .blinding = blinding(seed) };
}

pub fn pad(v: u64) Digest {
    return .{ field.reduce(v), 0, 0, 0 };
}

pub const ASSOC_PADS = [_]u64{ 900, 901, 902 };

pub const Scene = struct {
    pool: tree.Tree,
    assoc: tree.Tree,
    notes: [2]Note,

    pub fn init(alloc: std.mem.Allocator, h: *const Poseidon) !Scene {
        var sc: Scene = .{
            .pool = tree.Tree.init(alloc, h),
            .assoc = tree.Tree.init(alloc, h),
            .notes = .{
                try owned(h, secret(1), 0, 1000),
                try owned(h, secret(2), 0, 2000),
            },
        };
        for (&sc.notes) |*n| _ = try sc.pool.insert(n.cm(h));
        for (ASSOC_PADS) |p| _ = try sc.assoc.insert(pad(p));
        for (&sc.notes) |*n| _ = try sc.assoc.insert(n.cm(h));
        return sc;
    }

    pub fn deinit(self: *Scene) void {
        self.pool.deinit();
        self.assoc.deinit();
    }

    pub fn real(self: *const Scene, i: usize) !spend.Input {
        return .{ .real = .{
            .note = self.notes[i],
            .pool = try self.pool.witness(i),
            .assoc = try self.assoc.witness(i + ASSOC_PADS.len),
        } };
    }

    pub fn transfer(self: *const Scene) !spend.Spend {
        return .{
            .note_root = self.pool.root(),
            .assoc_root = self.assoc.root(),
            .inputs = .{ try self.real(0), try self.real(1) },
            .outputs = .{ plain(20, 1500), plain(30, 1200) },
            .public_amount = 200,
            .fee = 100,
            .asset_id = 0,
            .clearing_price = 1000000,
            .recipient = recipient(0xBEEF),
            .fee_recipient = recipient(0xFEE),
        };
    }
};

/// The vector's recipient, twenty bytes big endian in the low eight.
pub fn recipient(a: u64) [20]u8 {
    var out = [_]u8{0} ** 20;
    std.mem.writeInt(u64, out[12..20], a, .big);
    return out;
}

pub const SECRETS: [2]Digest = .{ secret(1), secret(2) };

/// The vector's two roots, which this client builds leaf by leaf.
pub const NOTE_ROOT: Digest = .{ 14642651294145191397, 3749887710612721201, 17897719159298268359, 12296343470192110035 };

pub const ASSOC_ROOT: Digest = .{ 18379151337909585371, 14195779821289367974, 2789637164666902265, 9661791652754313075 };
