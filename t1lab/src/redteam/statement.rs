// NONOS Operating System (AGPL-3.0-or-later)
//! False statements proved anyway: a prover that does not stop at its own
//! checks. Each NPW1 witness under `invalid/` is traced and proved against
//! the statement a pool would take (its words with the true roots), and
//! single cells of the honest trace that a transition reads are moved.
//! The verifier must refuse every one; an amount at 2^61 must already be
//! refused when the AIR is built from the words.

use super::{stream, tally, Pin};
use air8::shield::air::TransferAir;
use air8::shield::input::parse;
use air8::shield::layout::public::{R_MEM, R_OLD};
use air8::shield::layout::{BLOCK, BLOCKS, LANE, REGISTERS};
use air8::shield::trace::trace;
use stark8::hash::Keccak25;
use stark8::stark::{prove_with, verify_with, T1};
use stark8::Fp;

/// Whether a proof of `cols` under `words` from `seed` verifies.
fn proved(words: &[u64], cols: &[Vec<Fp>], seed: &[u8]) -> bool {
    let Some(air) = TransferAir::new(words) else {
        return false;
    };
    prove_with::<Keccak25, _>(&air, cols, &T1, seed)
        .is_ok_and(|p| verify_with::<Keccak25, _>(&air, &p, &T1).is_ok())
}

/// Every refusal class under `dir/invalid`, four entropies each, and moved
/// cells of the honest trace of `pin`; the number accepted.
pub fn run(dir: &str, pin: &Pin) -> usize {
    let mut files: Vec<_> = std::fs::read_dir(format!("{dir}/invalid"))
        .expect("invalid/")
        .map(|e| e.expect("an entry").path())
        .collect();
    files.sort();
    println!("false statements of spec/t1-user, proved anyway:");
    let mut bad = 0;
    for f in files {
        let name = f
            .file_stem()
            .and_then(|s| s.to_str())
            .expect("a name")
            .to_string();
        if name.starts_with("6-") {
            // A spent note is the pool refusing a recorded nullifier; the
            // statement itself is true, so its proof verifies by design.
            println!("{name:<28} a pool check, outside the statement");
            continue;
        }
        let t = parse(&std::fs::read(&f).expect("a witness")).expect("NPW1");
        let mut words = t.w.words();
        for (at, d) in [(R_MEM, t.root), (R_OLD, t.root_old)] {
            for (k, x) in d.iter().enumerate() {
                words[at + k] = x.value();
            }
        }
        let refused_at_words = TransferAir::new(&words).is_none();
        let cols = trace(&t.w);
        bad += tally(&name, 4, |k| {
            proved(&words, &cols, format!("false {k}").as_bytes())
        });
        if refused_at_words {
            println!("{:<28} refused when the AIR is built from its words", "");
        }
    }

    // One cell moved: a Poseidon2 lane inside a round (row 1 to 29 of a
    // used block), or a register held from row to row.
    let honest = trace(&pin.witness);
    // The harness proves a true statement: refusals below are of the edits.
    assert!(
        proved(&pin.words, &honest, b"honest"),
        "the honest trace proves"
    );
    let mut rand = stream(0x5eed_ce11);
    let lanes: Vec<(usize, usize)> = (0..32)
        .map(|_| {
            let col = LANE[(rand() % 2) as usize] + (rand() % 8) as usize;
            let row = (rand() as usize % BLOCKS) * BLOCK + 1 + (rand() % 29) as usize;
            (col, row)
        })
        .collect();
    let held: Vec<(usize, usize)> = REGISTERS
        .iter()
        .map(|&c| (c, 1 + rand() as usize % (BLOCKS * BLOCK - 2)))
        .collect();
    for (label, cells) in [
        ("lane cell moved, proved", lanes),
        ("held register moved, proved", held),
    ] {
        bad += tally(label, cells.len(), |k| {
            let mut cols = honest.clone();
            let (c, r) = cells[k];
            cols[c][r] = cols[c][r] + Fp::ONE;
            proved(&pin.words, &cols, b"moved cell")
        });
    }
    bad
}
