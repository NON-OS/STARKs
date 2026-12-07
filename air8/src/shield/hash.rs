// NONOS Operating System (AGPL-3.0-or-later)

//! The v4 note scheme's hashes: v3's sponge, node, keys and nullifiers, an
//! owner tag, and a commitment over the tag, the value and the asset.

pub use crate::shield::hash::{
    nf, nf_dummy, nk, node, pk, sponge, Digest, CM, NF, NF_DUMMY, NK, PK,
};
use stark8::Fp;

/// The owner tag's sponge tag.
pub const T: u64 = 6;

/// An asset: three limbs of its address (56, 56, 48 bits, low first), all
/// zero for ETH.
pub type Asset = [Fp; 3];

pub const ETH: Asset = [Fp::ZERO; 3];

/// A note's owner tag, H_T(pk, r): four lanes, so a collision opening one
/// note under two keys costs 2^128.
pub fn tag(pk: &Digest, r: &Digest) -> Digest {
    let mut x = pk.to_vec();
    x.extend_from_slice(r);
    sponge(T, &x)
}

/// A note's commitment, H_CM(t, v, asset): eight inputs, two permutations.
pub fn cm(t: &Digest, v: u64, asset: &Asset) -> Digest {
    let mut x = t.to_vec();
    x.push(Fp::new(v));
    x.extend_from_slice(asset);
    sponge(CM, &x)
}

/// Whether an asset is a token rather than ETH.
pub fn is_token(asset: &Asset) -> bool {
    asset.iter().any(|&a| a != Fp::ZERO)
}
