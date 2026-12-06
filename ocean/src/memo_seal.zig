// NONOS Operating System (AGPL-3.0-or-later)

//! Sealing a note's opening to its payee and opening it again: the X-Wing
//! shared secret, the view tag, the ChaCha20-Poly1305 seal bound to the leaf.
//! `memo.zig` re-exports each function and holds the format's constants.

const std = @import("std");
const field = @import("field.zig");
const digest = @import("digest.zig");
const key = @import("key.zig");
const note = @import("note.zig");
const Digest = digest.Digest;
const Note = note.Note;
const MlKem = @import("vendor/ml_kem_fips.zig").nist.MLKem768;
const X25519 = std.crypto.dh.X25519;
const Sha3 = std.crypto.hash.sha3.Sha3_256;
const Shake = std.crypto.hash.sha3.Shake256;
const Aead = std.crypto.aead.chacha_poly.ChaCha20Poly1305;
const Blake3 = std.crypto.hash.Blake3;
const PK_M = MlKem.PublicKey.bytes_length;
const CT_M = MlKem.ciphertext_length;
const memo = @import("memo.zig");
const VERSION = memo.VERSION;
const EK_BYTES = memo.EK_BYTES;
const CT_BYTES = memo.CT_BYTES;
const OPENING_BYTES = memo.OPENING_BYTES;
const Memo = memo.Memo;
const Error = memo.Error;
const Address = memo.Address;
const ViewKey = memo.ViewKey;
const Opening = memo.Opening;
const TAG_DOMAIN = memo.TAG_DOMAIN;
const KEY_DOMAIN = memo.KEY_DOMAIN;
const XWING_LABEL = memo.XWING_LABEL;

/// SHA3-256(ss_M || ss_X || ct_X || pk_X || label), the X-Wing combiner.
fn combine(ss_m: *const [32]u8, ss_x: *const [32]u8, ct_x: *const [32]u8, pk_x: *const [32]u8) [32]u8 {
    var h = Sha3.init(.{});
    h.update(ss_m);
    h.update(ss_x);
    h.update(ct_x);
    h.update(pk_x);
    h.update(&XWING_LABEL);
    var ss: [32]u8 = undefined;
    h.final(&ss);
    return ss;
}

fn derive(domain: []const u8, ss: *const [32]u8) [32]u8 {
    var h = Sha3.init(.{});
    h.update(domain);
    h.update(ss);
    var out: [32]u8 = undefined;
    h.final(&out);
    return out;
}

fn aad(tag: u8, leaf: *const [32]u8) [34]u8 {
    var a: [34]u8 = undefined;
    a[0] = VERSION;
    a[1] = tag;
    a[2..].* = leaf.*;
    return a;
}

const NONCE = [_]u8{0} ** Aead.nonce_length;

/// Seal `o` to `ek` for the output whose leaf commitment is `leaf`, with the 64
/// bytes of encapsulation randomness given: ML-KEM's message, then X25519's
/// ephemeral secret.
pub fn sealWith(ek: *const [EK_BYTES]u8, o: *const Opening, leaf: *const [32]u8, eseed: *const [64]u8) Error!Memo {
    const pk_m = MlKem.PublicKey.fromBytes(ek[0..PK_M]) catch return error.MalformedAddress;
    const pk_x = ek[PK_M..][0..32];
    const ct_x = X25519.recoverPublicKey(eseed[32..64].*) catch return error.MalformedAddress;
    var ss_x = X25519.scalarmult(eseed[32..64].*, pk_x.*) catch return error.MalformedAddress;
    defer field.wipe(u8, &ss_x);
    var enc = pk_m.encaps(eseed[0..32].*);
    defer field.wipe(u8, &enc.shared_secret);
    var ss = combine(&enc.shared_secret, &ss_x, &ct_x, pk_x);
    defer field.wipe(u8, &ss);

    const tag = derive(TAG_DOMAIN, &ss)[0];
    var k = derive(KEY_DOMAIN, &ss);
    defer field.wipe(u8, &k);
    var plain = o.bytes();
    defer field.wipe(u8, &plain);
    var m: Memo = undefined;
    m[0] = VERSION;
    m[1] = tag;
    m[2..][0..CT_M].* = enc.ciphertext;
    m[2 + CT_M ..][0..32].* = ct_x;
    const body = 2 + CT_BYTES;
    Aead.encrypt(m[body..][0..OPENING_BYTES], m[body + OPENING_BYTES ..][0..Aead.tag_length], &plain, &aad(tag, leaf), NONCE, k);
    return m;
}

/// Seal note `n`, whose commitment is `cm`, to `to` with fresh randomness.
pub fn seal(rng: std.Random, to: *const Address, n: *const Note, cm: *const Digest) Error!Memo {
    var eseed: [64]u8 = undefined;
    rng.bytes(&eseed);
    defer field.wipe(u8, &eseed);
    const o = Opening{ .value = n.value, .asset_id = n.asset_id, .blinding = n.blinding };
    return sealWith(&to.ek, &o, &digest.toBytes(cm), &eseed);
}

/// The opening in `m` if it is a version 0x01 note for `view` bound to `leaf`.
/// Every failure is NotForUs: a memo is opened by trial, and a failing trial
/// says nothing about who it was for. ML-KEM returns an implicit secret on a
/// bent ciphertext, so the view tag or the AEAD tag is what rejects it.
pub fn openOpening(view: *const ViewKey, m: *const Memo, leaf: *const [32]u8) Error!Opening {
    if (m[0] != VERSION) return error.NotForUs;
    var ss_m = view.pair.secret_key.decaps(m[2..][0..CT_M]) catch return error.NotForUs;
    defer field.wipe(u8, &ss_m);
    const ct_x = m[2 + CT_M ..][0..32];
    var ss_x = X25519.scalarmult(view.sk_x, ct_x.*) catch return error.NotForUs;
    defer field.wipe(u8, &ss_x);
    var ss = combine(&ss_m, &ss_x, ct_x, view.ek[PK_M..][0..32]);
    defer field.wipe(u8, &ss);

    const tag = derive(TAG_DOMAIN, &ss)[0];
    if (m[1] != tag) return error.NotForUs;
    var k = derive(KEY_DOMAIN, &ss);
    defer field.wipe(u8, &k);
    var plain: [OPENING_BYTES]u8 = undefined;
    defer field.wipe(u8, &plain);
    const body = 2 + CT_BYTES;
    Aead.decrypt(&plain, m[body..][0..OPENING_BYTES], m[body + OPENING_BYTES ..][0..Aead.tag_length].*, &aad(tag, leaf), NONCE, k) catch return error.NotForUs;
    return Opening.fromBytes(&plain) catch error.NotForUs;
}

/// The note in `m` for `view`, owned by `owner`: the opening carries no key,
/// so the payee supplies its own spend key and the caller checks that the note
/// commits to the leaf.
pub fn open(view: *const ViewKey, m: *const Memo, cm: *const Digest, owner: Digest) Error!Note {
    const o = try openOpening(view, m, &digest.toBytes(cm));
    return .{ .value = o.value, .asset_id = o.asset_id, .spend_pk = owner, .blinding = o.blinding };
}
