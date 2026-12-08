// NONOS Operating System (AGPL-3.0-or-later)
//! Arbitrary bytes, or bytes written over the pinned T1 transfer proof
//! (spec/t1), into the compact wire decoder at the transfer statement, as
//! the device API, the browser and the chain entry take it. It never
//! panics; whatever it accepts re-encodes to the same bytes; it verifies
//! only if it is the pinned proof.
#![no_main]

use air8::shield::air::TransferAir;
use libfuzzer_sys::fuzz_target;
use stark8::hash::Keccak25;
use stark8::stark::{verify_with, T1};
use stark8::wire::{decode_compact, encode_compact};
use std::sync::OnceLock;

mod splice;

fn pin() -> &'static (TransferAir, Vec<u8>) {
    static PIN: OnceLock<(TransferAir, Vec<u8>)> = OnceLock::new();
    PIN.get_or_init(|| {
        let air = TransferAir::new(&splice::words("t1")).expect("the public words");
        (air, splice::spec("t1/proof.bin"))
    })
}

fuzz_target!(|data: &[u8]| {
    let (air, honest) = pin();
    let bytes = splice::splice(data, honest);
    if let Some(p) = decode_compact::<Keccak25, _>(&bytes, air, &T1) {
        let again = encode_compact::<Keccak25, _>(air, &T1, &p);
        assert_eq!(again.as_deref(), Some(&bytes[..]), "one encoding per proof");
        let ok = verify_with::<Keccak25, _>(air, &p, &T1).is_ok();
        assert_eq!(ok, bytes == *honest, "only the pinned proof verifies");
    }
});
