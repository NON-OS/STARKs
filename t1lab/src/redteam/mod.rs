// NONOS Operating System (AGPL-3.0-or-later)
//! Forgery families against a pinned T1 transfer proof, each forgery
//! checked by the full verifier and counted: the statement bound
//! (`binding`), the proof cut and spliced (`surgery`), and false
//! statements proved anyway (`statement`).

mod binding;
pub mod statement;
mod surgery;

use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

use air8::shield::air::TransferAir;
use air8::shield::witness::Witness;
use stark8::hash::Keccak25;
use stark8::stark::{verify_with, Proof, T1};
use stark8::wire::decode_compact;

/// A pinned proof with its words, and the witness a second honest proof
/// of its statement is made from.
pub struct Pin {
    pub dir: String,
    pub bytes: Vec<u8>,
    pub words: Vec<u64>,
    pub air: TransferAir,
    pub proof: Proof,
    pub witness: Witness,
}

impl Pin {
    /// The proof of `dir` (`proof.bin`, `words.json`), checked valid.
    pub fn load(dir: &str, witness: Witness) -> Pin {
        let bytes = std::fs::read(format!("{dir}/proof.bin")).expect("the pinned proof");
        let words = words(&format!("{dir}/words.json"));
        let air = TransferAir::new(&words).expect("the public words");
        let proof = decode_compact::<Keccak25, _>(&bytes, &air, &T1).expect("decodes");
        honest(verify_with::<Keccak25, _>(&air, &proof, &T1).is_ok());
        Pin {
            dir: dir.to_string(),
            bytes,
            words,
            air,
            proof,
            witness,
        }
    }

    /// Whether `p` verifies against the pinned statement.
    pub fn ok(&self, p: &Proof) -> bool {
        verify_with::<Keccak25, _>(&self.air, p, &T1).is_ok()
    }
}

/// The first line of every forge run: the honest proof is accepted, or the
/// run stops with exit 1, since forgeries refused against it prove nothing.
pub fn honest(ok: bool) {
    println!("honest: {}", if ok { "accepted" } else { "refused" });
    if !ok {
        std::process::exit(1);
    }
}

/// Every family over `pin`; the number of forgeries accepted.
pub fn families(pin: &Pin) -> usize {
    let shown = pin.dir.rsplit("/spec/").next().unwrap_or(&pin.dir);
    println!("spec/{shown}/proof.bin: {} bytes, valid", pin.bytes.len());
    binding::run(pin) + surgery::run(pin)
}

/// The words of a `words.json`.
pub fn words(path: &str) -> Vec<u64> {
    let text = std::fs::read_to_string(path).unwrap_or_else(|e| panic!("{path}: {e}"));
    let inner = text
        .split('[')
        .nth(1)
        .and_then(|s| s.split(']').next())
        .expect("a list");
    inner
        .split(',')
        .map(|w| w.trim().parse().expect("a word"))
        .collect()
}

/// A xorshift stream, the same on every run.
pub fn stream(mut s: u64) -> impl FnMut() -> u64 {
    move || {
        s ^= s << 13;
        s ^= s >> 7;
        s ^= s << 17;
        s
    }
}

/// Runs `n` forgeries on every core; `forge(i)` is true when forgery i is
/// accepted. Returns the number accepted.
pub fn tally(name: &str, n: usize, forge: impl Fn(usize) -> bool + Sync) -> usize {
    let cores = std::thread::available_parallelism().map_or(1, |n| n.get());
    let (next, bad) = (AtomicUsize::new(0), AtomicUsize::new(0));
    let start = Instant::now();
    std::thread::scope(|s| {
        for _ in 0..cores {
            s.spawn(|| loop {
                let i = next.fetch_add(1, Ordering::Relaxed);
                if i >= n {
                    break;
                }
                if forge(i) {
                    bad.fetch_add(1, Ordering::Relaxed);
                    println!("ACCEPTED: {name} #{i}");
                }
            });
        }
    });
    let bad = bad.load(Ordering::Relaxed);
    println!(
        "{name:<28} forged {n:>7} / accepted {bad} / rejected {:>7} / {:.1} s",
        n - bad,
        start.elapsed().as_secs_f64()
    );
    bad
}
