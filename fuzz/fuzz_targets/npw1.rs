// NONOS Operating System (AGPL-3.0-or-later)
//! Arbitrary bytes, or bytes written over the user transfer of
//! spec/t1-user, into the NPW1 parser. It never panics; whatever it
//! accepts writes back to the same bytes and goes through the checks a
//! prover makes first without a panic (the golden one with its words); whatever it refuses leaves the
//! witness it was filling wiped (key, blindings, seeds and values zero).
#![no_main]

use air8::shield::check::check;
use air8::shield::encode::encode;
use air8::shield::input::{blank, parse, parse_into};
use libfuzzer_sys::fuzz_target;
use stark8::Fp;
use std::sync::OnceLock;

mod splice;

fn base() -> &'static [u8] {
    static B: OnceLock<Vec<u8>> = OnceLock::new();
    B.get_or_init(|| splice::spec("t1-user/witness.npw"))
}

fn gold_words() -> &'static Vec<u64> {
    static W: OnceLock<Vec<u64>> = OnceLock::new();
    W.get_or_init(|| splice::words("t1-user"))
}

fuzz_target!(|data: &[u8]| {
    let bytes = splice::splice(data, base());
    match parse(&bytes) {
        Some(t) => {
            assert_eq!(encode(&t), bytes, "one encoding per transfer");
            let _ = check(&t);
            if bytes == base() {
                assert_eq!(
                    t.w.words(),
                    *gold_words(),
                    "the golden transfer has the golden words"
                );
            }
        }
        None => {
            let mut w = blank();
            w.sk = [Fp::new(7); 4];
            w.inputs
                .iter_mut()
                .for_each(|x| (x.v, x.r, x.seed) = (7, [Fp::new(7); 3], [Fp::new(7); 4]));
            assert!(
                parse_into(&bytes, &mut w).is_none(),
                "parse and parse_into agree"
            );
            let zero =
                w.sk.iter()
                    .chain(w.inputs.iter().flat_map(|x| x.r.iter().chain(&x.seed)));
            assert!(
                zero.into_iter().all(|x| *x == Fp::ZERO),
                "the secrets are wiped"
            );
            assert!(
                w.inputs.iter().all(|x| x.v == 0),
                "the input values are wiped"
            );
        }
    }
});
