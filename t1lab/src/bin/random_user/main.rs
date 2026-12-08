// NONOS Operating System (AGPL-3.0-or-later)

//! Random user transfers, each proved at the T1 set and verified here, for
//! the differential run across the verifiers (`ci/diff_fuzz.py`): transfer
//! i of seed s goes to `<out>/<i>/` as `witness.npw`, `words.json` and
//! `proof.bin`, the layout of `spec/t1-user`.
//!
//!     random_user <seed> <count> <out-dir>

mod gen;
mod rng;

use air8::shield::air::TransferAir;
use air8::shield::check::check;
use air8::shield::encode::encode;
use air8::shield::trace::trace;
use stark8::hash::Keccak25;
use stark8::stark::{prove_with, verify_with, T1};
use stark8::wire::{decode_compact, encode_compact};

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let [_, seed, count, out] = &args[..] else {
        eprintln!("usage: random_user <seed> <count> <out-dir>");
        std::process::exit(2)
    };
    let seed: u64 = seed.parse().expect("a seed");
    let count: u64 = count.parse().expect("a count");
    for i in 0..count {
        let mut g = rng::Rng(seed.wrapping_mul(0x1_0000_0001).wrapping_add(i));
        let t = gen::transfer(&mut g);
        assert_eq!(check(&t), Ok(()), "transfer {i} of seed {seed}");
        let words = t.w.words();
        let air = TransferAir::new(&words).expect("the public words");
        let entropy = g.next().to_le_bytes();
        let proof = prove_with::<Keccak25, _>(&air, &trace(&t.w), &T1, &entropy).expect("proves");
        let bytes = encode_compact::<Keccak25, _>(&air, &T1, &proof).expect("binary trees");
        let back = decode_compact::<Keccak25, _>(&bytes, &air, &T1).expect("decodes");
        assert_eq!(verify_with::<Keccak25, _>(&air, &back, &T1), Ok(()));
        let dir = format!("{out}/{i}");
        std::fs::create_dir_all(&dir).unwrap_or_else(|e| panic!("{dir}: {e}"));
        let ws: Vec<String> = words.iter().map(u64::to_string).collect();
        let files = [
            ("witness.npw", encode(&t)),
            ("proof.bin", bytes),
            (
                "words.json",
                format!("{{\"words\": [{}]}}\n", ws.join(", ")).into_bytes(),
            ),
        ];
        for (name, data) in files {
            std::fs::write(format!("{dir}/{name}"), data).unwrap_or_else(|e| panic!("{dir}: {e}"));
        }
        let kind = if words[48..51].iter().any(|&x| x != 0) {
            "token"
        } else {
            "ETH"
        };
        let dummy =
            t.w.inputs
                .iter()
                .position(|x| x.dummy)
                .map_or("none".into(), |d| d.to_string());
        println!(
            "{i}: {kind}, dummy input {dummy}, n {}, {} bound, {} spent",
            t.w.n,
            t.w.bound.len(),
            t.spent.len()
        );
    }
}
