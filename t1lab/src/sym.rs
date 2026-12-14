// NONOS Operating System (AGPL-3.0-or-later)

//! A symbolic field: each value is a handle into an arena of nodes. Running
//! `air8::shield::air::transitions` over it records the exact `E` expression
//! the prover evaluates for each transition; `t1lab::lean_air` reads it back.

use core::ops::{Add, Mul, Neg, Sub};
use stark8::field::Field;
use stark8::Fp;
use std::cell::RefCell;

/// One recorded operation. `Per c` reads periodic column `c` at the row.
#[derive(Clone, Copy, Debug)]
pub enum Node {
    Const(u64),
    Cur(u32),
    Next(u32),
    Per(u32),
    Add(u32, u32),
    Sub(u32, u32),
    Mul(u32, u32),
    Neg(u32),
}

thread_local! {
    // Handles 0 and 1 are the field zero and one.
    static ARENA: RefCell<Vec<Node>> =
        RefCell::new(vec![Node::Const(0), Node::Const(1)]);
}

fn push(n: Node) -> u32 {
    ARENA.with(|a| {
        let mut a = a.borrow_mut();
        a.push(n);
        (a.len() - 1) as u32
    })
}

/// A handle into the arena.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Sym(pub u32);

macro_rules! binop {
    ($t:ident, $f:ident, $n:ident) => {
        impl $t for Sym {
            type Output = Sym;
            fn $f(self, o: Sym) -> Sym {
                Sym(push(Node::$n(self.0, o.0)))
            }
        }
    };
}
binop!(Add, add, Add);
binop!(Sub, sub, Sub);
binop!(Mul, mul, Mul);
impl Neg for Sym {
    type Output = Sym;
    fn neg(self) -> Sym {
        Sym(push(Node::Neg(self.0)))
    }
}
impl From<Fp> for Sym {
    fn from(f: Fp) -> Sym {
        match f.value() {
            0 => Sym(0),
            1 => Sym(1),
            v => Sym(push(Node::Const(v))),
        }
    }
}
impl Field for Sym {
    const ZERO: Sym = Sym(0);
    const ONE: Sym = Sym(1);
}

/// The arena and the handle of each transition constraint, from running the
/// transfer AIR's `transitions` over symbolic rows.
pub fn transitions() -> (Vec<Node>, Vec<u32>) {
    use air8::shield::air::{transitions, TRANSITIONS};
    use air8::shield::layout::COLUMNS;
    ARENA.with(|a| *a.borrow_mut() = vec![Node::Const(0), Node::Const(1)]);
    let cur: Vec<Sym> = (0..COLUMNS)
        .map(|i| Sym(push(Node::Cur(i as u32))))
        .collect();
    let next: Vec<Sym> = (0..COLUMNS)
        .map(|i| Sym(push(Node::Next(i as u32))))
        .collect();
    let nper = air8::shield::air::periodic().len();
    let per: Vec<Sym> = (0..nper).map(|j| Sym(push(Node::Per(j as u32)))).collect();
    let mut out = vec![Sym(0); TRANSITIONS];
    transitions(&cur, &next, &per, &mut out);
    let arena = ARENA.with(|a| a.borrow().clone());
    (arena, out.iter().map(|s| s.0).collect())
}

/// Node `i` as a Lean `E` term, each shared subtree rendered once and reused.
fn render(arena: &[Node], memo: &mut Vec<Option<String>>, i: u32) -> String {
    if let Some(s) = &memo[i as usize] {
        return s.clone();
    }
    let bin = |memo: &mut Vec<Option<String>>, op, a, b| {
        let x = render(arena, memo, a);
        let y = render(arena, memo, b);
        format!("E.{op} ({x}) ({y})")
    };
    let s = match arena[i as usize] {
        Node::Const(v) => format!("E.const {v}"),
        Node::Cur(c) => format!("E.cur {c}"),
        Node::Next(c) => format!("E.next {c}"),
        Node::Per(c) => format!("E.per {c}"),
        Node::Add(a, b) => bin(memo, "add", a, b),
        Node::Sub(a, b) => bin(memo, "sub", a, b),
        Node::Mul(a, b) => bin(memo, "mul", a, b),
        Node::Neg(a) => format!("E.sub (E.const 0) ({})", render(arena, memo, a)),
    };
    memo[i as usize] = Some(s.clone());
    s
}

/// Every transition constraint as a Lean `E` term, in order.
pub fn lean_transition_exprs() -> Vec<String> {
    let (arena, outs) = transitions();
    let mut memo = vec![None; arena.len()];
    outs.iter().map(|&o| render(&arena, &mut memo, o)).collect()
}
