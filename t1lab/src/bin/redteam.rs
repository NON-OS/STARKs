// NONOS Operating System (AGPL-3.0-or-later)
//! Forgery attempts against the pinned T1 transfer proof, each one checked by
//! the full verifier (decode, then verify) and counted.
//!
//!     redteam bitflip [proof.bin] [words.json]
//!     redteam families
//!     redteam odds
//!
//! `bitflip` flips every bit of the proof, one at a time, and verifies each
//! forgery on every core, with a live tally. `families` runs each forgery
//! family over the pinned proof, one line per family. A forgery the verifier
//! accepts is printed and makes the run exit 1.

use std::io::Write;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

use air8::shield::air::TransferAir;
use air8::shield::{fixture::example, trace::trace};
use stark8::hash::Keccak25;
use stark8::stark::{prove_with, verify_with, Params, Proof};
use stark8::wire::{decode_compact, encode_compact};

const T1: Params = Params {
    log_blowup: 7,
    queries: 23,
    query_grind: 20,
    commit_grind: 20,
    deep_grind: 20,
    final_log: 6,
    log_arity: 1,
};

fn accepts(air: &TransferAir, bytes: &[u8]) -> bool {
    decode_compact::<Keccak25, _>(bytes, air, &T1)
        .is_some_and(|p| verify_with::<Keccak25, _>(air, &p, &T1).is_ok())
}

fn words(path: &str) -> Vec<u64> {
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

fn line(done: usize, bad: usize, start: Instant) -> String {
    let secs = start.elapsed().as_secs_f64();
    format!(
        "forged {done} / accepted {bad} / rejected {} / {:.0} per s / {secs:.1} s",
        done - bad,
        done as f64 / secs.max(1e-9)
    )
}

fn bitflip(proof: &str, words_path: &str) -> bool {
    let bytes = std::fs::read(proof).unwrap_or_else(|e| panic!("{proof}: {e}"));
    let air = TransferAir::new(&words(words_path)).expect("the public words");
    assert!(accepts(&air, &bytes), "the unmodified proof verifies");
    let bits = bytes.len() * 8;
    let cores = std::thread::available_parallelism().map_or(1, |n| n.get());
    println!(
        "proof {proof}: {} bytes, {bits} bits, valid; {cores} cores",
        bytes.len()
    );
    let (next, done, bad) = (
        AtomicUsize::new(0),
        AtomicUsize::new(0),
        AtomicUsize::new(0),
    );
    let start = Instant::now();
    std::thread::scope(|s| {
        for _ in 0..cores {
            s.spawn(|| {
                let mut forged = bytes.clone();
                loop {
                    let i = next.fetch_add(1, Ordering::Relaxed);
                    if i >= bits {
                        break;
                    }
                    forged[i / 8] ^= 1 << (i % 8);
                    if accepts(&air, &forged) {
                        bad.fetch_add(1, Ordering::Relaxed);
                        println!("\nACCEPTED: bit {i} (byte {}, bit {})", i / 8, i % 8);
                    }
                    forged[i / 8] ^= 1 << (i % 8);
                    done.fetch_add(1, Ordering::Relaxed);
                }
            });
        }
        while done.load(Ordering::Relaxed) < bits {
            std::thread::sleep(Duration::from_millis(250));
            print!(
                "\r{}   ",
                line(
                    done.load(Ordering::Relaxed),
                    bad.load(Ordering::Relaxed),
                    start
                )
            );
            let _ = std::io::stdout().flush();
        }
    });
    let bad = bad.load(Ordering::Relaxed);
    println!("\r{}   ", line(bits, bad, start));
    println!("total: {bits} single-bit forgeries, {bad} accepted");
    bad == 0
}

/// Runs `n` forgeries on every core; `forge(i)` is true when forgery i is
/// accepted. Returns the number accepted.
fn tally(name: &str, n: usize, forge: impl Fn(usize) -> bool + Sync) -> usize {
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

fn families() -> bool {
    let root = concat!(env!("CARGO_MANIFEST_DIR"), "/../spec/t1");
    let bytes = std::fs::read(format!("{root}/proof.bin")).expect("the pinned proof");
    let words = words(&format!("{root}/words.json"));
    let air = TransferAir::new(&words).expect("the public words");
    let proof = decode_compact::<Keccak25, _>(&bytes, &air, &T1).expect("decodes");
    assert_eq!(verify_with::<Keccak25, _>(&air, &proof, &T1), Ok(()));
    println!("proof spec/t1/proof.bin: {} bytes, valid", bytes.len());
    let ok = |p: &Proof| verify_with::<Keccak25, _>(&air, p, &T1).is_ok();
    let mut rng = 0x9e37_79b9_7f4a_7c15u64;
    let mut rand = move || {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        rng
    };
    let mut bad = 0;

    // Each public word changed, the proof unchanged: the statement is bound.
    let edits: Vec<(usize, u64)> = (0..words.len())
        .flat_map(|i| [1u64, 2, 1 << 20, 1 << 40].map(|d| (i, words[i] ^ d)))
        .filter(|&(i, v)| {
            let mut w = words.clone();
            w[i] = v;
            TransferAir::new(&w).is_some()
        })
        .collect();
    bad += tally("tampered public input", edits.len(), |k| {
        let mut w = words.clone();
        w[edits[k].0] = edits[k].1;
        let other = TransferAir::new(&w).expect("in range");
        verify_with::<Keccak25, _>(&other, &proof, &T1).is_ok()
    });

    // The valid proof replayed for other statements.
    let others: Vec<Vec<u64>> = (0..2000)
        .map(|_| words.iter().map(|_| rand() >> 16).collect::<Vec<u64>>())
        .filter(|w| TransferAir::new(w).is_some())
        .collect();
    bad += tally("replayed, other statement", others.len(), |k| {
        let other = TransferAir::new(&others[k]).expect("in range");
        verify_with::<Keccak25, _>(&other, &proof, &T1).is_ok()
    });

    // Every proper prefix, and every length past the end.
    bad += tally("truncated or extended", bytes.len() + 64, |k| {
        let mut b = bytes.clone();
        if k < bytes.len() {
            b.truncate(k)
        } else {
            b.resize(k + 1, 0)
        }
        accepts(&air, &b)
    });

    // Two queries swap their trace, composition or FRI openings.
    let q = proof.trace_rows.len();
    let pairs: Vec<(usize, usize, usize)> = (0..3)
        .flat_map(|t| (0..q).flat_map(move |i| (i + 1..q).map(move |j| (t, i, j))))
        .collect();
    bad += tally("swapped query openings", pairs.len(), |k| {
        let (t, i, j) = pairs[k];
        let mut p = proof.clone();
        match t {
            0 => p.trace_rows.swap(i, j),
            1 => p.comp_rows.swap(i, j),
            _ => p.fri.openings.swap(i, j),
        }
        ok(&p)
    });

    // Out-of-domain claims: each coordinate of each claimed value moved.
    let ood = 3 * (proof.trace_z.len() + proof.trace_gz.len() + proof.comp_z.len());
    bad += tally("altered out-of-domain value", ood, |k| {
        let mut p = proof.clone();
        let (v, c) = (k / 3, k % 3);
        let (a, b) = (p.trace_z.len(), p.trace_gz.len());
        let x = if v < a {
            &mut p.trace_z[v]
        } else if v < a + b {
            &mut p.trace_gz[v - a]
        } else {
            &mut p.comp_z[v - a - b]
        };
        x.c[c] = x.c[c] + stark8::Fp::ONE;
        ok(&p)
    });

    // A second honest proof of the same statement, from other entropy: its
    // FRI roots, layers, last layer or openings spliced into the pinned one.
    let w = example();
    let foreign = prove_with::<Keccak25, _>(&air, &trace(&w), &T1, b"foreign").expect("proves");
    assert_ne!(foreign, proof);
    let layers = proof.fri.roots.len();
    let splices = 2 * layers + 3 + q;
    bad += tally("foreign FRI layer spliced", splices, |k| {
        let mut p = proof.clone();
        if k < layers {
            p.fri.roots[k] = foreign.fri.roots[k];
        } else if k < 2 * layers {
            let l = k - layers;
            p.fri.roots[l] = foreign.fri.roots[l];
            for (o, f) in p.fri.openings.iter_mut().zip(&foreign.fri.openings) {
                o[l] = f[l].clone();
            }
        } else if k == 2 * layers {
            p.fri.last = foreign.fri.last.clone();
        } else if k == 2 * layers + 1 {
            p.fri = foreign.fri.clone();
        } else if k == 2 * layers + 2 {
            p.fri.openings = foreign.fri.openings.clone();
        } else {
            let i = k - 2 * layers - 3;
            p.fri.openings[i] = foreign.fri.openings[i].clone();
        }
        ok(&p)
    });

    // Grinding: every nonce replaced by other values.
    let per = 4000;
    let nonces = 2 + proof.fri.commit_nonces.len();
    bad += tally("ground nonce replaced", nonces * per, |k| {
        let mut p = proof.clone();
        let v = (k % per) as u64 + 1;
        match k / per {
            0 => p.deep_nonce = p.deep_nonce.wrapping_add(v),
            1 => p.fri.query_nonce = p.fri.query_nonce.wrapping_add(v),
            c => p.fri.commit_nonces[c - 2] = p.fri.commit_nonces[c - 2].wrapping_add(v),
        }
        ok(&p)
    });

    // The foreign proof on its own verifies: the splices above are refused
    // for mixing two proofs, not for a broken donor.
    assert!(encode_compact::<Keccak25, _>(&air, &T1, &foreign).is_some());
    assert_eq!(verify_with::<Keccak25, _>(&air, &foreign, &T1), Ok(()));
    println!("total accepted: {bad}");
    bad == 0
}

/// The proven bound in plain terms: 100.24 bits (`Shield.T1.t1_summed_bits`).
fn odds() {
    let bits = 100.24f64;
    let per_s = 1e9 * 1e9;
    let years = 2f64.powf(bits) / per_s / (365.25 * 86400.0);
    println!(
        "Each forgery is accepted with probability at most 2^-{bits} (proved in Lean), about 1 in {:.1e}: \
         a billion machines each trying a billion forgeries a second would expect one success in about {:.0} years.",
        2f64.powf(bits),
        (years / 1000.0).round() * 1000.0
    );
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let root = concat!(env!("CARGO_MANIFEST_DIR"), "/../spec/t1");
    let arg = |i: usize, d: &str| {
        args.get(i)
            .cloned()
            .unwrap_or_else(|| format!("{root}/{d}"))
    };
    let ok = match args.first().map(String::as_str) {
        Some("bitflip") => bitflip(&arg(1, "proof.bin"), &arg(2, "words.json")),
        Some("families") => families(),
        Some("odds") => {
            odds();
            true
        }
        _ => {
            eprintln!("usage: redteam bitflip [proof.bin] [words.json] | families | odds");
            std::process::exit(2)
        }
    };
    std::process::exit(if ok { 0 } else { 1 })
}
