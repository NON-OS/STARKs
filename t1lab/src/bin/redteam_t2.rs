// NONOS Operating System (AGPL-3.0-or-later)

//! Forgery attempts against the pinned T2 transfer proof (`spec/t2`): every
//! bit of the proof flipped, one at a time, each forgery decoded and
//! verified in full at the T2 set with Keccak35, on every core.
//!
//!     redteam_t2 [STRIDE]
//!
//! STRIDE (default 1) flips every STRIDE-th bit, for a quicker slice. Exits 1
//! unless the honest proof is accepted and every forgery refused.

use air8::shield::air::TransferAir;
use stark8::hash::Keccak35;
use stark8::stark::{verify_with, T2};
use stark8::wire::decode_compact;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;
use t1lab::redteam::words;

fn accepts(air: &TransferAir, bytes: &[u8]) -> bool {
    match decode_compact::<Keccak35, _>(bytes, air, &T2) {
        Some(p) => verify_with::<Keccak35, _>(air, &p, &T2).is_ok(),
        None => false,
    }
}

fn main() {
    let stride: usize = std::env::args()
        .nth(1)
        .map_or(1, |s| s.parse().expect("a stride"));
    let root = concat!(env!("CARGO_MANIFEST_DIR"), "/../spec/t2");
    let air = TransferAir::new(&words(&format!("{root}/words.json"))).expect("the public words");
    let proof = std::fs::read(format!("{root}/proof.bin")).expect("spec/t2/proof.bin");
    let honest = accepts(&air, &proof);
    println!(
        "honest proof, {} bytes: {}",
        proof.len(),
        if honest { "accepted" } else { "REFUSED" }
    );
    let bits: Vec<usize> = (0..8 * proof.len()).step_by(stride.max(1)).collect();
    let threads = std::thread::available_parallelism().map_or(1, |n| n.get());
    let (next, accepted, done) = (
        AtomicUsize::new(0),
        AtomicUsize::new(0),
        AtomicUsize::new(0),
    );
    let start = Instant::now();
    std::thread::scope(|s| {
        for _ in 0..threads {
            s.spawn(|| {
                let mut b = proof.clone();
                loop {
                    let i = next.fetch_add(1, Ordering::Relaxed);
                    let Some(&bit) = bits.get(i) else { break };
                    b[bit / 8] ^= 1 << (bit % 8);
                    if accepts(&air, &b) {
                        accepted.fetch_add(1, Ordering::Relaxed);
                        eprintln!("ACCEPTED: bit {bit}");
                    }
                    b[bit / 8] ^= 1 << (bit % 8);
                    let n = done.fetch_add(1, Ordering::Relaxed) + 1;
                    if n % 20000 == 0 {
                        eprintln!("{n} / {} forgeries", bits.len());
                    }
                }
            });
        }
    });
    let (n, a) = (
        done.load(Ordering::Relaxed),
        accepted.load(Ordering::Relaxed),
    );
    println!(
        "{n} bit flips on {threads} threads in {:.0} s: {} refused, {a} accepted",
        start.elapsed().as_secs_f64(),
        n - a
    );
    std::process::exit(if honest && a == 0 { 0 } else { 1 });
}
