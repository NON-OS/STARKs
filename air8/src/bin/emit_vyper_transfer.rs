// NONOS Operating System (AGPL-3.0-or-later)
//! The transfer AIR's row rules and periodic columns as a Vyper module, for
//! the on-chain verifier: every rule a short program for a stack machine,
//! every row set its points g^r, every periodic column its coefficients.
//!
//!     emit_vyper_transfer > evm/vyper/transfer_rules.vy
//!
//! Rules are built with stand-ins for the 66 words and the asset id, so a
//! constant that comes from a word, or the id, stays a reference the
//! verifier fills from the statement. Ops are 16 bits, sixteen to a word:
//! the high four bits the op, the low twelve its operand.
//!
//! | op | operand | effect |
//! |---|---|---|
//! | 0 | i | push cur[i] |
//! | 1 | i | push next[i] |
//! | 2 | k | push CONSTS[k] |
//! | 3 | w | push the statement's word w |
//! | 4 | | push the asset id |
//! | 5, 6, 7 | | add, subtract, multiply the top two |
//! | 8 | s | pop a rule's value, over row set s |

use air8::shield::expr::E;
use air8::shield::{layout::public::WORDS, rules_with_id};
use stark8::air::Air;
use stark8::fp::Fp;

use air8::shield::{stand_in as sentinel, ID_STAND_IN as ID};

fn emit(e: &E, ops: &mut Vec<u16>, consts: &mut Vec<u64>) {
    let op = |o: u16, x: usize| (o << 12) | x as u16;
    match e {
        E::Cur(i) => ops.push(op(0, *i)),
        E::Next(i) => ops.push(op(1, *i)),
        E::C(v) => {
            if *v == ID {
                ops.push(op(4, 0));
            } else if let Some(w) = (0..WORDS).find(|&i| sentinel(i) == *v) {
                ops.push(op(3, w));
            } else {
                let k = consts.iter().position(|c| c == v).unwrap_or_else(|| {
                    consts.push(*v);
                    consts.len() - 1
                });
                ops.push(op(2, k));
            }
        }
        E::Add(a, b) | E::Sub(a, b) | E::Mul(a, b) => {
            emit(a, ops, consts);
            emit(b, ops, consts);
            ops.push(op(
                match e {
                    E::Add(..) => 5,
                    E::Sub(..) => 6,
                    _ => 7,
                },
                0,
            ));
        }
    }
}

fn array(name: &str, ty: &str, v: &[String]) -> String {
    format!(
        "{name}: constant({ty}[{}]) = [\n    {},\n]\n",
        v.len(),
        v.join(",\n    ")
    )
}

fn main() {
    let words: Vec<u64> = (0..WORDS).map(sentinel).collect();
    let r = rules_with_id(&words, ID);
    let (sets, which) = r.sets();
    let (mut ops, mut consts) = (Vec::new(), Vec::new());
    for ((e, _), &s) in r.rules.iter().zip(&which) {
        emit(e, &mut ops, &mut consts);
        ops.push((8 << 12) | s as u16);
    }
    assert!(consts.iter().all(|&c| c < stark8::fp::P && c != ID));
    // Op i of a word sits at bits 16 i: the high half holds ops 8 to 15.
    let half = |c: &[u16]| {
        c.iter()
            .enumerate()
            .fold(0u128, |a, (i, &o)| a | (o as u128) << (16 * i))
    };
    let packed: Vec<String> = ops
        .chunks(16)
        .map(|c| {
            let (lo, hi) = c.split_at(c.len().min(8));
            format!("0x{:032x}{:032x}", half(hi), half(lo))
        })
        .collect();
    let g = Fp::root_of_unity(air8::shield::layout::LOG_ROWS);
    let (mut pts, mut starts) = (Vec::new(), vec!["0".to_string()]);
    for s in &sets {
        pts.extend(s.iter().map(|&row| g.pow(row as u64).value().to_string()));
        starts.push(pts.len().to_string());
    }
    let air = air8::shield::air::TransferAir::new(&[0u64; WORDS]).expect("words");
    let per = stark8::stark::periodic::coeffs(&air.periodic());
    let per_flat: Vec<String> = per
        .iter()
        .flatten()
        .map(|c| c.value().to_string())
        .collect();
    let consts_s: Vec<String> = consts.iter().map(u64::to_string).collect();
    println!("# pragma version 0.4.3\n# SPDX-License-Identifier: AGPL-3.0-or-later\n# NONOS Operating System");
    println!("\"\"\"\n@title The transfer AIR's row rules and periodic columns (generated)\n@notice Written by air8's emit_vyper_transfer from the rules themselves; a test\n        holds this file to it. Ops are 16 bits, sixteen a word, low first.\n\"\"\"\n");
    println!(
        "OPS: constant(uint256) = {}\nRULES: constant(uint256) = {}\nSETS: constant(uint256) = {}",
        ops.len(),
        which.len(),
        sets.len()
    );
    println!("{}", array("PROG", "uint256", &packed));
    println!("{}", array("CONSTS", "uint256", &consts_s));
    println!("{}", array("SET_START", "uint256", &starts));
    println!("{}", array("SET_POINTS", "uint256", &pts));
    println!("# Periodic columns: twelve of period 32, then two of period 64, low first.");
    print!("{}", array("PERIODIC", "uint256", &per_flat));
}
