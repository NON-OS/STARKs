// NONOS Operating System (AGPL-3.0-or-later)
//! Forgery attempts against the pinned T1 transfer proof, each one checked by
//! the full verifier (decode, then verify) and counted.
//!
//!     redteam prove [out.bin]
//!     redteam verify [proof.bin]
//!     redteam dump [proof.bin]
//!     redteam bitflip [proof.bin] [words.json] [--log FILE]
//!     redteam families
//!     redteam odds
//!     redteam chain [N]
//!     redteam fuzz [SECONDS]
//!
//! `prove` proves the example transfer at the T1 set and writes the proof;
//! `verify` checks a proof file against the pinned public words; `dump`
//! prints a proof as JSON: roots, FRI layers, the last polynomial and every
//! query with its leaf indices and authentication paths.
//! `bitflip` flips every bit of the proof, one at a time, and verifies each
//! forgery on every core, with a live tally. `families` runs each forgery
//! family over the pinned proof, one line per family. A forgery the verifier
//! accepts is printed and makes the run exit 1.

use std::io::Write;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

use air8::shield::air::TransferAir;
use air8::shield::{fixture::example, trace::trace};
use stark8::air::Air;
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

/// A path as shown: the pinned files relative to the clone.
fn shown(path: &str) -> &str {
    path.strip_prefix(concat!(env!("CARGO_MANIFEST_DIR"), "/../"))
        .unwrap_or(path)
}

fn accepts(air: &TransferAir, bytes: &[u8]) -> bool {
    check(air, bytes).is_ok()
}

/// The verifier on a file: `Err` names the first check that refused it.
fn check(air: &TransferAir, bytes: &[u8]) -> Result<(), String> {
    let p = decode_compact::<Keccak25, _>(bytes, air, &T1).ok_or("Decode")?;
    verify_with::<Keccak25, _>(air, &p, &T1).map_err(|r| format!("{r:?}"))
}

const BITS: f64 = 100.24;

fn pinned() -> (String, TransferAir) {
    let root = concat!(env!("CARGO_MANIFEST_DIR"), "/../spec/t1");
    let air = TransferAir::new(&words(&format!("{root}/words.json"))).expect("the public words");
    (root.to_string(), air)
}

fn prove(out: &str) -> bool {
    let (_, air) = pinned();
    let w = example();
    let threads = if cfg!(feature = "parallel") {
        std::env::var("NONOS_PROVER_THREADS")
            .ok()
            .and_then(|t| t.parse().ok())
            .unwrap_or_else(|| std::thread::available_parallelism().map_or(1, |n| n.get()))
    } else {
        1
    };
    let start = Instant::now();
    let t = trace(&w);
    let proof = prove_with::<Keccak25, _>(&air, &t, &T1, b"t1 transfer").expect("proves");
    let bytes = encode_compact::<Keccak25, _>(&air, &T1, &proof).expect("binary trees");
    let secs = start.elapsed().as_secs_f64();
    std::fs::write(out, &bytes).unwrap_or_else(|e| panic!("{out}: {e}"));
    println!(
        "statement   shielded transfer, 2 in / 3 out, {} public words",
        w.words().len()
    );
    println!(
        "trace       2^{} rows x {} columns",
        air.log_rows(),
        air.width()
    );
    println!(
        "parameters  rate 2^-{}, {} queries, grinds {}/{}/{}",
        T1.log_blowup, T1.queries, T1.query_grind, T1.commit_grind, T1.deep_grind
    );
    println!(
        "proved      {secs:.2} s on {threads} thread{}",
        if threads == 1 { "" } else { "s" }
    );
    println!("proof       {} bytes -> {out}", bytes.len());
    println!("soundness   {BITS} proven bits (2^-{BITS}), Lean: Shield.T1.t1_summed_bits");
    true
}

fn verify(path: &str) -> bool {
    let (_, air) = pinned();
    let bytes = std::fs::read(path).unwrap_or_else(|e| panic!("{path}: {e}"));
    let start = Instant::now();
    let r = check(&air, &bytes);
    let ms = start.elapsed().as_secs_f64() * 1e3;
    match &r {
        Ok(()) => println!(
            "VALID       {}: {} bytes, verified in {ms:.1} ms",
            shown(path),
            bytes.len()
        ),
        Err(why) => println!(
            "REJECTED    {}: {} bytes, refused at {why} in {ms:.1} ms",
            shown(path),
            bytes.len()
        ),
    }
    r.is_ok()
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

/// A 25-byte Keccak digest (`Keccak25`), without the zero tail of its container.
fn dig(d: &stark8::merkle::Digest) -> String {
    hex(&d.as_ref()[..25])
}

fn dump(path: &str) -> bool {
    let (_, air) = pinned();
    let bytes = std::fs::read(path).unwrap_or_else(|e| panic!("{path}: {e}"));
    let p = decode_compact::<Keccak25, _>(&bytes, &air, &T1).expect("decodes");
    let kat = stark8::stark::replay::checkpoints::<Keccak25, _>(&air, &p, &T1).expect("a shape");
    let pos: Vec<usize> = kat
        .lines()
        .filter_map(|l| l.strip_prefix("position "))
        .map(|v| v.trim().parse().expect("a position"))
        .collect();
    let log_l = air.log_rows() + T1.log_blowup;
    let paths = |v: &[stark8::merkle::Digest]| {
        v.iter()
            .map(|d| format!("\"{}\"", dig(d)))
            .collect::<Vec<_>>()
            .join(",")
    };
    let mut layers = Vec::new();
    for (l, root) in p.fri.roots.iter().enumerate() {
        let log = log_l - 3 * l as u32;
        layers.push(format!(
            "{{\"layer\":{l},\"domain\":{},\"leaves\":{},\"fold\":8,\"root\":\"{}\"}}",
            1u64 << log,
            1u64 << (log - 3),
            dig(root)
        ));
    }
    let mut queries = Vec::new();
    for (q, &x) in pos.iter().enumerate() {
        let mut fri = Vec::new();
        let (mut idx, mut log) = (x, log_l);
        for (l, o) in p.fri.openings[q].iter().enumerate() {
            let m = 1usize << (log - 3);
            fri.push(format!(
                "{{\"layer\":{l},\"leaf\":{},\"slot\":{},\"path\":[{}]}}",
                idx % m,
                idx / m,
                paths(&o.path)
            ));
            (idx, log) = (idx % m, log - 3);
        }
        queries.push(format!(
            "{{\"query\":{q},\"position\":{x},\"trace\":{{\"leaf\":{x},\"path\":[{}]}},\"composition\":{{\"leaf\":{x},\"path\":[{}]}},\"fri\":[{}]}}",
            paths(&p.trace_rows[q].path),
            paths(&p.comp_rows[q].path),
            fri.join(",")
        ));
    }
    let last: Vec<String> = p
        .fri
        .last
        .iter()
        .map(|c| format!("[{},{},{}]", c.c[0].value(), c.c[1].value(), c.c[2].value()))
        .collect();
    println!(
        "{{\"bytes\":{},\"keccak256\":\"{}\",\"rows\":{},\"domain\":{},\"trace_root\":\"{}\",\"composition_root\":\"{}\",\"fri_layers\":[{}],\"last_polynomial\":[{}],\"queries\":[{}]}}",
        bytes.len(),
        hex(&stark8::keccak::keccak256(&bytes)),
        1u64 << air.log_rows(),
        1u64 << log_l,
        dig(&p.trace_root),
        dig(&p.comp_root),
        layers.join(","),
        last.join(","),
        queries.join(",")
    );
    true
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

fn bitflip(proof: &str, words_path: &str, log: Option<&str>) -> bool {
    let bytes = std::fs::read(proof).unwrap_or_else(|e| panic!("{proof}: {e}"));
    let air = TransferAir::new(&words(words_path)).expect("the public words");
    assert!(accepts(&air, &bytes), "the unmodified proof verifies");
    let bits = bytes.len() * 8;
    let cores = std::thread::available_parallelism().map_or(1, |n| n.get());
    println!(
        "proof {}: {} bytes, {bits} bits, valid; {cores} cores",
        shown(proof),
        bytes.len()
    );
    let (next, done, bad) = (
        AtomicUsize::new(0),
        AtomicUsize::new(0),
        AtomicUsize::new(0),
    );
    let reasons: Vec<std::sync::Mutex<String>> = if log.is_some() {
        (0..bits).map(|_| Default::default()).collect()
    } else {
        Vec::new()
    };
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
                    let r = check(&air, &forged);
                    if let Some(slot) = reasons.get(i) {
                        *slot.lock().expect("a log slot") =
                            r.clone().err().unwrap_or("ACCEPTED".into());
                    }
                    if r.is_ok() {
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
    if let Some(path) = log {
        let mut out = String::from("bit,byte,outcome\n");
        for (i, r) in reasons.iter().enumerate() {
            out += &format!("{i},{},{}\n", i / 8, r.lock().expect("a log slot"));
        }
        std::fs::write(path, out).unwrap_or_else(|e| panic!("{path}: {e}"));
        println!("log: {path}");
    }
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

/// Runs a command from the repository root and passes its exit status on.
fn run(dir: &str, cmd: &str, args: &[&str]) -> bool {
    let root = concat!(env!("CARGO_MANIFEST_DIR"), "/..");
    std::process::Command::new(cmd)
        .args(args)
        .current_dir(format!("{root}/{dir}"))
        .status()
        .unwrap_or_else(|e| panic!("{cmd}: {e}"))
        .success()
}

/// The proven bound in plain terms: 100.24 bits (`Shield.T1.t1_summed_bits`).
fn odds() {
    let bits = 100.24f64;
    let per_s = 1e9 * 1e9;
    let years = 2f64.powf(bits) / per_s / (365.25 * 86400.0);
    println!(
        "Each forgery is accepted with probability at most 2^-{bits} (Johnson-radius bound, BCIKS20; its arithmetic checked in Lean), about 1 in {:.1e}: \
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
        Some("prove") => prove(&args.get(1).cloned().unwrap_or("proof.bin".into())),
        Some("verify") => verify(&arg(1, "proof.bin")),
        Some("dump") => dump(&arg(1, "proof.bin")),
        Some("bitflip") => {
            let log = args
                .iter()
                .position(|a| a == "--log")
                .and_then(|i| args.get(i + 1))
                .cloned();
            let rest: Vec<String> = args
                .iter()
                .filter(|a| !a.starts_with("--") && Some(*a) != log.as_ref())
                .cloned()
                .collect();
            let arg = |i: usize, d: &str| {
                rest.get(i)
                    .cloned()
                    .unwrap_or_else(|| format!("{root}/{d}"))
            };
            bitflip(&arg(1, "proof.bin"), &arg(2, "words.json"), log.as_deref())
        }
        Some("families") => families(),
        Some("chain") => {
            let n = args.get(1).cloned().unwrap_or("200".into());
            let anvil = std::env::var("ANVIL").unwrap_or("anvil".into());
            run(
                ".",
                "python3",
                &["evm/redteam_chain.py", "--anvil", &anvil, "--forged", &n],
            )
        }
        Some("fuzz") => {
            let t = format!(
                "-max_total_time={}",
                args.get(1).map_or("60", String::as_str)
            );
            run(
                "fuzz",
                "cargo",
                &[
                    "+nightly",
                    "fuzz",
                    "run",
                    "mutate_t1",
                    "--",
                    &t,
                    "-print_final_stats=1",
                ],
            )
        }
        Some("odds") => {
            odds();
            true
        }
        _ => {
            eprintln!("usage: redteam prove [out] | verify [proof] | dump [proof] | bitflip [proof] [words] [--log FILE] | families | odds | chain [N] | fuzz [SECONDS]");
            std::process::exit(2)
        }
    };
    std::process::exit(if ok { 0 } else { 1 })
}
