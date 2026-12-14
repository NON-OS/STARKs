// NONOS Operating System (AGPL-3.0-or-later)

//! The transfer AIR as Lean data: the v4 row rules as `E` trees over the
//! two-row window, each with the row set it holds on, then the transition
//! constraints (from `crate::sym`, the Poseidon2 lane steps among them), the
//! periodic columns, the boundary and the shape. The rules are gathered on
//! stand-ins, so each public word is a symbolic leaf (`E.word i`) and the
//! shape does not depend on the 80 words of any one transfer. Lean proves
//! about these exact trees, and tools/check.sh regenerates and diffs the file,
//! so a change to the circuit that is not mirrored in Lean breaks the gate.

use air8::shield::air::{boundaries, periodic, TRANSITIONS};
use air8::shield::expr::E;
use air8::shield::layout::{public, COLUMNS, LOG_ROWS};
use air8::shield::{rules, stand_in, FLAG_STAND_IN};
use core::fmt::Write;

/// A constant's Lean form: a public word, the token flag, or a field constant.
fn konst(v: u64) -> String {
    if v == FLAG_STAND_IN {
        return "E.flag".into();
    }
    match (0..public::WORDS).find(|&i| stand_in(i) == v) {
        Some(i) => format!("E.word {i}"),
        None => format!("E.const {v}"),
    }
}

/// An expression tree as a Lean `E` term, each operand parenthesised.
fn expr(e: &E) -> String {
    match e {
        E::C(v) => konst(*v),
        E::Cur(i) => format!("E.cur {i}"),
        E::Next(i) => format!("E.next {i}"),
        E::Add(a, b) => format!("E.add ({}) ({})", expr(a), expr(b)),
        E::Sub(a, b) => format!("E.sub ({}) ({})", expr(a), expr(b)),
        E::Mul(a, b) => format!("E.mul ({}) ({})", expr(a), expr(b)),
    }
}

/// A list of naturals as a Lean literal.
fn nats(v: &[u64]) -> String {
    let body: Vec<String> = v.iter().map(|x| x.to_string()).collect();
    format!("[{}]", body.join(", "))
}

/// The whole `Shield/Air/Generated.lean`, deterministic from the circuit.
pub fn generate() -> String {
    let ins: Vec<u64> = (0..public::WORDS)
        .map(stand_in)
        .chain([FLAG_STAND_IN])
        .collect();
    let r = rules(&ins);
    let (sets, which) = r.sets();
    let mut s = String::new();
    s.push_str("-- NONOS Operating System (AGPL-3.0-or-later)\n\n");
    s.push_str("-- Emitted from air8 by t1lab/src/bin/emit_lean_air.rs. Do not edit.\n");
    s.push_str("-- tools/check.sh regenerates this file and diffs it.\n\n");
    s.push_str("import Shield.Air.Defs\n\nnamespace Shield.Air\n\n");

    writeln!(s, "def rowSets : List (List Nat) :=").unwrap();
    let set_lines: Vec<String> = sets
        .iter()
        .map(|set| {
            format!(
                "  {}",
                nats(&set.iter().map(|&x| x as u64).collect::<Vec<_>>())
            )
        })
        .collect();
    writeln!(s, "  [{}]\n", set_lines.join(",\n ").trim_start()).unwrap();

    writeln!(s, "def ruleList : List Rule :=").unwrap();
    let rule_lines: Vec<String> = r
        .rules
        .iter()
        .zip(&which)
        .map(|((e, _), &set)| format!("  ⟨{}, {set}⟩", expr(e)))
        .collect();
    writeln!(s, "  [{}]\n", rule_lines.join(",\n ").trim_start()).unwrap();

    writeln!(s, "def periodicCols : List (List Nat) :=").unwrap();
    let per_lines: Vec<String> = periodic()
        .iter()
        .map(|c| {
            format!(
                "  {}",
                nats(&c.iter().map(|x| x.value()).collect::<Vec<_>>())
            )
        })
        .collect();
    writeln!(s, "  [{}]\n", per_lines.join(",\n ").trim_start()).unwrap();

    writeln!(s, "def transitionExprs : List E :=").unwrap();
    let t_lines: Vec<String> = crate::sym::lean_transition_exprs()
        .iter()
        .map(|e| format!("  {e}"))
        .collect();
    writeln!(s, "  [{}]\n", t_lines.join(",\n ").trim_start()).unwrap();

    writeln!(s, "def bounds : List Boundary :=").unwrap();
    let b_lines: Vec<String> = boundaries()
        .iter()
        .map(|b| format!("  ⟨{}, {}, {}⟩", b.column, b.row, b.value.value()))
        .collect();
    writeln!(s, "  [{}]\n", b_lines.join(",\n ").trim_start()).unwrap();

    writeln!(s, "def generated : Circuit :=").unwrap();
    writeln!(
        s,
        "  {{ columns := {COLUMNS}, logRows := {LOG_ROWS}, transitions := {TRANSITIONS},"
    )
    .unwrap();
    writeln!(s, "    words := {},", public::WORDS).unwrap();
    writeln!(s, "    rowSets := rowSets, rules := ruleList,").unwrap();
    writeln!(s, "    transitionExprs := transitionExprs,").unwrap();
    writeln!(s, "    periodic := periodicCols, boundaries := bounds }}").unwrap();
    writeln!(s, "\nend Shield.Air").unwrap();
    s
}
