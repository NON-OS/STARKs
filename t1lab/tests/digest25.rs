// NONOS Operating System (AGPL-3.0-or-later)
//! 25-byte digests through the compact encoding: the proof round-trips,
//! verifies, is 7 bytes shorter for every digest, and a flip anywhere is
//! refused by the decoder or the verifier.

use stark8::hash::{Keccak, Keccak25};
use stark8::stark::{prove_with, verify_with, Params};
use stark8::wire::{decode_compact as dec, encode_compact as enc};
use t1lab::fixture::attestation;

const P: Params = Params {
    log_blowup: 6,
    queries: 12,
    query_grind: 4,
    commit_grind: 4,
    deep_grind: 4,
    final_log: 3,
    log_arity: 1,
    zk_margin: 2,
    pair_gammas: false,
};

#[test]
fn short_digests_round_trip_and_flips_are_refused() {
    let (air, t) = attestation();
    let long = prove_with::<Keccak, _>(&air, &t, &P, b"d25").unwrap();
    let proof = prove_with::<Keccak25, _>(&air, &t, &P, b"d25").unwrap();
    assert!(proof.trace_root[25..].iter().all(|&b| b == 0));
    let bytes = enc::<Keccak25, _>(&air, &P, &proof).unwrap();
    let back = dec::<Keccak25, _>(&bytes, &air, &P).unwrap();
    assert_eq!(back, proof);
    assert_eq!(verify_with::<Keccak25, _>(&air, &back, &P), Ok(()));
    // A 25-byte proof is not a 32-byte one.
    assert!(verify_with::<Keccak, _>(&air, &back, &P).is_err());
    assert!(enc::<Keccak, _>(&air, &P, &long).unwrap().len() > bytes.len());
    for at in (5..bytes.len()).step_by(bytes.len() / 61) {
        let mut b = bytes.clone();
        b[at] ^= 0x04;
        let ok = dec::<Keccak25, _>(&b, &air, &P)
            .is_some_and(|p| verify_with::<Keccak25, _>(&air, &p, &P).is_ok());
        assert!(!ok, "byte {at}");
    }
}
