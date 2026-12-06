// NONOS Operating System (AGPL-3.0-or-later)

//! The attestation's context: its digest is the kernel's, the pinned slots
//! carry their digests' words, and the published tree refolds to the root.

mod common;

#[allow(unused_imports)]
use common::*;
#[allow(unused_imports)]
use nox_verify::statements::{ACTIVITY, ATTEST, CLAIM, NOT_BEFORE, TRANSFER};
#[allow(unused_imports)]
use nox_verify::{verify, Refusal, Statement};

/// The context digest is the kernel's: BLAKE3 over the domain tag, the
/// length and the context. The answer was computed by `b3sum` over those
/// exact bytes, on two machines.
#[test]
fn the_context_digest_is_the_kernels() {
    use nox_verify::attest::{context_digest, digest_words, words, KIND_CAPSULE};
    let d = context_digest(b"nonos capsule context, fixture").expect("a short context");
    let hex: String = d.iter().map(|b| format!("{b:02x}")).collect();
    assert_eq!(
        hex,
        "6fc7bcf4f4b46314afe0d2e71f58776d0dfdcdf9fc4c96dad1a91a8ba23b61c6"
    );

    let w = words(
        [1, 2, 3, 4],
        b"nonos capsule context, fixture",
        KIND_CAPSULE,
    )
    .expect("words");
    assert_eq!(&w[4..8], &digest_words(&d));
    assert_eq!(w[8], KIND_CAPSULE);
    assert!(
        words([1, 2, 3, 4], b"x", 2).is_none(),
        "padding is never proven"
    );
    assert!(
        words([P, 2, 3, 4], b"x", KIND_CAPSULE).is_none(),
        "a root word not below p"
    );
    let high = [0xffu8; 32];
    assert!(digest_words(&high).iter().all(|&v| v < P));
}

/// The pinned slots' digest words are their statements' digests, read the
/// gate's way.
#[test]
fn the_pinned_slots_carry_their_digests_words() {
    use nox_verify::attest::digest_words;
    for (name, _, words) in pinned("attest", "proof.bin") {
        let st = std::fs::read_to_string(format!("{name}/statement.json")).expect("statement");
        let at = st.find("\"digest\": \"").expect("digest") + 11;
        let hex = &st[at..at + 64];
        let d: [u8; 32] =
            core::array::from_fn(|i| u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).expect("hex"));
        assert_eq!(&words[4..8], &digest_words(&d), "{name}");
    }
}


/// The published leaf set refolds to the root every attestation proof was
/// made under, and each pinned slot's leaf is its kind and digest's.
#[test]
fn the_published_tree_refolds_to_the_proofs_root() {
    use nox_verify::attest::{fold_path, fold_tree, leaf};
    let tree = std::fs::read_to_string(format!("{SPEC}/attest/tree.json")).expect("tree.json");
    let w = quoted_words(&tree);
    assert_eq!(w.len(), 4 + 256 * 4);
    let root = [w[0], w[1], w[2], w[3]];
    let leaves: Vec<[u64; 4]> = w[4..]
        .chunks_exact(4)
        .map(|c| [c[0], c[1], c[2], c[3]])
        .collect();
    assert_eq!(fold_tree(&leaves), Some(root));
    assert_eq!(fold_tree(&leaves[..255]), None, "not a complete tree");

    for (name, _, words) in pinned("attest", "proof.bin") {
        assert_eq!(&words[..4], &root, "{name}");
        let st = std::fs::read_to_string(format!("{name}/statement.json")).expect("statement");
        let field = |k: &str| {
            let at = st.find(&format!("\"{k}\": ")).expect("field") + k.len() + 4;
            st[at..]
                .split(|c: char| c == ',' || c == '\n')
                .next()
                .expect("value")
                .trim()
                .trim_matches('"')
                .to_string()
        };
        let hex = field("digest");
        let d: [u8; 32] =
            core::array::from_fn(|i| u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).expect("hex"));
        let kind: u64 = field("kind").parse().expect("kind");
        let slot: usize = field("slot").parse().expect("slot");
        let l = leaf(kind, &d);
        assert_eq!(l, leaves[slot], "{name}");

        let (mut sibs, mut right, mut level, mut i) =
            (Vec::new(), Vec::new(), leaves.clone(), slot);
        while level.len() > 1 {
            sibs.push(level[i ^ 1]);
            right.push(i & 1 == 1);
            let up: Vec<[u64; 4]> = level
                .chunks_exact(2)
                .map(|p| fold_tree(p).expect("a pair"))
                .collect();
            level = up;
            i >>= 1;
        }
        assert_eq!(fold_path(l, &sibs, &right), Some(root), "{name}");
    }
}
