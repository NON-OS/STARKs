// NONOS Operating System (AGPL-3.0-or-later)

//! The requests of the NSK1 golden vectors, each named by what it shows.

use air8::shield::encode::encode;
use air8::shield::input::Transfer;
use air8::shield::user::transfer;
use shield_kit::request;
use stark8::Fp;

pub const ENTROPY: &[u8; 32] = b"nsk1 golden vector, fixed bytes.";

fn edited(edit: impl Fn(&mut Transfer)) -> Vec<u8> {
    let mut t = transfer();
    edit(&mut t);
    encode(&t)
}

/// Each refusal of the checks, by name, as NPW1. The last passes the checks
/// with public amounts past 2^61, which no proof carries: the prover refuses.
fn refusals() -> Vec<(&'static str, Vec<u8>)> {
    let one = |x: Fp| x + Fp::ONE;
    let past = air8::shield::layout::VALUE_LIMIT;
    vec![
        ("truncated", encode(&transfer())[..100].to_vec()),
        (
            "path-0",
            edited(|t| t.w.inputs[0].siblings[4][0] = one(t.w.inputs[0].siblings[4][0])),
        ),
        (
            "path-1",
            edited(|t| t.w.inputs[1].siblings[9][2] = one(t.w.inputs[1].siblings[9][2])),
        ),
        (
            "insert-root",
            edited(|t| t.root_old[0] = one(t.root_old[0])),
        ),
        ("spent-0", edited(|t| t.spent.push(t.w.nf(0)))),
        ("spent-1", edited(|t| t.spent.push(t.w.nf(1)))),
        ("position-0", edited(|t| t.w.n = 4)),
        ("position-1", edited(|t| t.w.inputs[1].pos = 8 * t.w.n + 4)),
        ("unbalanced", edited(|t| t.w.outputs[0].v += 1)),
        (
            "amount-past-limit",
            edited(|t| (t.w.amount_in, t.w.amount_out) = (past, past)),
        ),
    ]
}

/// The public words of the user transfer, u64 LE.
pub fn words() -> Vec<u8> {
    transfer()
        .w
        .words()
        .into_iter()
        .flat_map(u64::to_le_bytes)
        .collect()
}

/// The prove request of the user transfer.
pub fn prove() -> Vec<u8> {
    request(4, &[&ENTROPY[..], &encode(&transfer())].concat())
}

/// Every request but the prove one, by name; `proof` is the proof it gives.
pub fn requests(proof: &[u8]) -> Vec<(&'static str, Vec<u8>)> {
    let npw = encode(&transfer());
    let mut flipped = proof.to_vec();
    flipped[proof.len() / 2] ^= 1;
    let mut c = vec![
        ("check", request(1, &npw)),
        ("words", request(2, &npw)),
        ("nullifiers", request(3, &npw)),
        ("verify", request(5, &[&words()[..], proof].concat())),
        ("flipped", request(5, &[&words()[..], &flipped].concat())),
        ("short-entropy", request(4, &ENTROPY[..31])),
        ("short-words", request(5, &words()[..100])),
        ("unknown-op", request(9, &npw)),
    ];
    for (name, body) in refusals() {
        c.extend((1..=3).map(|op| (name, request(op, &body))));
        c.push((name, request(4, &[&ENTROPY[..], &body].concat())));
    }
    let header = |at: usize, b: u8| {
        let mut r = request(1, &[]);
        r[at] = b;
        r
    };
    c.push(("bad-magic", header(0, b'X')));
    c.push(("flags", header(6, 1)));
    c.push(("length", [request(1, &[]), vec![0]].concat()));
    c
}
