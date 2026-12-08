// NONOS Operating System (AGPL-3.0-or-later)
//! The pinned T1 transfer proof (spec/t1) with up to eight byte changes the
//! fuzzer chooses, each at an offset and with a value it picks. Anything
//! that differs from the honest bytes is refused, by the decoder or the
//! verifier, and nothing panics.
#![no_main]

use air8::shield::air::TransferAir;
use libfuzzer_sys::fuzz_target;
use stark8::hash::Keccak25;
use stark8::stark::{verify_with, Params};
use stark8::wire::decode_compact;
use std::sync::OnceLock;

const T1: Params = Params {
    log_blowup: 7,
    queries: 23,
    query_grind: 20,
    commit_grind: 20,
    deep_grind: 20,
    final_log: 6,
    log_arity: 1,
    zk_margin: 7,
};

fn pin() -> &'static (TransferAir, Vec<u8>) {
    static PIN: OnceLock<(TransferAir, Vec<u8>)> = OnceLock::new();
    PIN.get_or_init(|| {
        let spec = concat!(env!("CARGO_MANIFEST_DIR"), "/../spec/t1");
        let text = std::fs::read_to_string(format!("{spec}/words.json")).expect("the words");
        let inner = text.split('[').nth(1).and_then(|s| s.split(']').next()).expect("a list");
        let words: Vec<u64> = inner.split(',').map(|w| w.trim().parse().expect("a word")).collect();
        let air = TransferAir::new(&words).expect("the public words");
        (air, std::fs::read(format!("{spec}/proof.bin")).expect("the pinned proof"))
    })
}

fuzz_target!(|data: &[u8]| {
    let (air, honest) = pin();
    let mut bytes = honest.clone();
    for op in data.chunks_exact(5).take(8) {
        let at = u32::from_le_bytes([op[0], op[1], op[2], op[3]]) as usize % bytes.len();
        bytes[at] = op[4];
    }
    let ok = decode_compact::<Keccak25, _>(&bytes, air, &T1)
        .is_some_and(|p| verify_with::<Keccak25, _>(air, &p, &T1).is_ok());
    assert_eq!(ok, bytes == *honest, "a changed proof is refused, the honest one accepted");
});
