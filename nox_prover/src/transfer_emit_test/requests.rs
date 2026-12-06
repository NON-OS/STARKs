// NONOS Operating System (AGPL-3.0-or-later)
//! The requests the transfer pinned proofs are made from, as this build
//! proves them, and where its set is written.

use super::*;
pub(super) const SPEC: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../spec");

/// Where this build's pinned set goes.
pub(super) const OUT: &str = if cfg!(feature = "not_before") {
    "not-before"
} else if cfg!(feature = "claim") {
    "claim"
} else {
    "transfer"
};

/// The builds whose withdrawal pays the flat fee and whose set carries the
/// live-sized withdrawal.
pub(super) const FLAT: bool = cfg!(any(feature = "not_before", feature = "claim"));

/// The earliest settlement time the `not_before` set proves at: on the grid.
pub(super) const NB_T: u64 = 1_790_000_400;

/// The ETH flat fee of the pool's amount policy, `rules(0).fee`, in wei.
pub(super) const FLAT_FEE: u64 = 50_000_000_000_000;

/// A request as this build proves it: word 36 set in the `not_before` build.
pub(super) fn this_build(request: String) -> String {
    if cfg!(feature = "not_before") {
        request.replacen('{', &format!("{{\"not_before\": {NB_T}, "), 1)
    } else {
        request
    }
}

pub(super) fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

pub(super) fn read(dir: &str, name: &str) -> String {
    std::fs::read_to_string(format!("{dir}/{name}")).expect("a pinned vector file")
}

/// The withdrawal vector's request with its fee at 0.5% of the public amount,
/// the pool's cap, and the change output raised by the difference.
pub(super) fn withdraw_capped_request() -> String {
    let r = read(
        &format!("{SPEC}/wallet-vectors/withdraw-eth"),
        "request.json",
    );
    if FLAT {
        return withdraw_flat_request(r);
    }
    let r = r.replace("\"fee\": 100000000000000,", "\"fee\": 10000000000000,");
    r.replace(
        "\"output_values\": [1900000000000000, 0],",
        "\"output_values\": [1990000000000000, 0],",
    )
}

/// The withdrawal at the flat fee, the change output raised by the difference
/// from the vector's fee.
pub(super) fn withdraw_flat_request(r: String) -> String {
    let change = 1_900_000_000_000_000 + (100_000_000_000_000 - FLAT_FEE);
    let r = r.replace(
        "\"fee\": 100000000000000,",
        &format!("\"fee\": {FLAT_FEE},"),
    );
    r.replace(
        "\"output_values\": [1900000000000000, 0],",
        &format!("\"output_values\": [{change}, 0],"),
    )
}

/// A fixture pool of two 1e16 notes under one fixture secret, spent as a
/// 1e16 withdrawal at the flat fee with the change back to the spender. The
/// secrets are `fixture::secret(101)`: test value, they spend nothing.
pub(super) fn withdraw_live() -> (String, String) {
    use stark_proofs::crypto::stark::air::{Poseidon, RATE};
    use stark_proofs::host::pack_u256;
    use stark_proofs::shield::member::PoolTree;
    use stark_proofs::shield::note::{note_parts, POOL_LOG_ROUNDS};
    use stark_proofs::shield::test::fixture::{owned, secret};

    const NOTE: u64 = 10_000_000_000_000_000;
    let h = Poseidon::new(POOL_LOG_ROUNDS, [Fp::ZERO; RATE]);
    let sk = secret(101);
    let notes = [owned(sk, 11, NOTE), owned(sk, 12, NOTE)];
    let cms: Vec<String> = notes.iter().map(|n| pack_u256(&note_parts(n).cm)).collect();
    let mut tree = PoolTree::with_depth(h, TREE_DEPTH);
    for n in &notes {
        tree.insert(note_parts(n).cm);
    }
    let root = pack_u256(&tree.root());
    let change = NOTE - FLAT_FEE;
    let request = format!(
        "{{\n  \"asset_id\": 0,\n  \"pool_leaves\": [\"{a}\", \"{b}\"],\n  \"assoc_leaves\": [\"{a}\", \"{b}\"],\n  \
         \"input_pool_index\": [0, 1],\n  \"input_assoc_index\": [0, 1],\n  \"note_root\": \"{root}\",\n  \
         \"assoc_root\": \"{root}\",\n  \"recipient\": \"0x8ba1f109551bd432803012645ac136ddd64dba72\",\n  \
         \"fee_recipient\": \"0x5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b\",\n  \"clearing_price\": 1000000,\n  \
         \"public_amount\": {NOTE},\n  \"fee\": {FLAT_FEE},\n  \"output_values\": [{change}, 0],\n  \
         \"output_spend_pk\": [\"self\", \"self\"]\n}}\n",
        a = cms[0],
        b = cms[1],
    );
    let limbs = sk
        .iter()
        .map(|v| v.to_u64().to_string())
        .collect::<Vec<_>>()
        .join(", ");
    let note = |n: &stark_proofs::shield::note::Note| {
        format!(
            "{{\"value\": {}, \"asset_id\": {}, \"spend_pk\": {:?}, \"blinding\": {:?}}}",
            n.value, n.asset_id, n.spend_pk, n.blinding
        )
    };
    let seed = format!(
        "{{\n  \"artifact\": \"live-seed\",\n  \"warning\": \"fixture secrets for a test vector; they spend nothing\",\n  \
         \"secrets\": [[{limbs}], [{limbs}]],\n  \"notes\": [{}, {}]\n}}\n",
        note(&notes[0]),
        note(&notes[1])
    );
    (request, seed)
}
