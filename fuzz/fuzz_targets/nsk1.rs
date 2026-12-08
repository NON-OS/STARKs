// NONOS Operating System (AGPL-3.0-or-later)
//! Requests to the shield device API (shield_kit): the first byte picks a
//! raw request (the fuzzer bytes whole) or an op whose body is the fuzzer
//! bytes written over a golden body (the user transfer for ops 1 to 3,
//! entropy and the transfer for op 4, its words and proof for op 5).
//! Nothing panics; every response is NSK1 with a status the API names; the
//! request is zeroed; a body comes only with status 0 and has its size; op
//! 5 accepts only the golden words and proof. Op 4 runs with the test
//! prover of shield_kit (feature test_prover, which builds only with debug
//! assertions, as cargo fuzz builds by default): everything but the STARK
//! runs as in a release, and its stand-in proof is refused by op 5.
#![no_main]

use libfuzzer_sys::fuzz_target;
use shield_kit::{handle, read_response, request, BAD_REQUEST};
use std::sync::OnceLock;

mod splice;

struct Gold {
    npw: Vec<u8>,
    prove: Vec<u8>,
    verify: Vec<u8>,
}

fn gold() -> &'static Gold {
    static G: OnceLock<Gold> = OnceLock::new();
    G.get_or_init(|| {
        let words = splice::words("t1-user")
            .into_iter()
            .flat_map(u64::to_le_bytes);
        let mut verify: Vec<u8> = words.collect();
        verify.extend(splice::spec("t1-user/proof.bin"));
        let npw = splice::spec("t1-user/witness.npw");
        let prove = [&[0x42u8; 32][..], &npw].concat();
        Gold { npw, prove, verify }
    })
}

fuzz_target!(|data: &[u8]| {
    let Some((&pick, rest)) = data.split_first() else {
        return;
    };
    let g = gold();
    let (op, mut req) = match pick % 6 {
        0 => (
            u16::from_le_bytes([*rest.get(4).unwrap_or(&0), *rest.get(5).unwrap_or(&0)]),
            rest.to_vec(),
        ),
        4 => (4, request(4, &splice::splice(rest, &g.prove))),
        5 => (5, request(5, &splice::splice(rest, &g.verify))),
        k => (k as u16, request(k as u16, &splice::splice(rest, &g.npw))),
    };
    let body = req.get(12..).map(<[u8]>::to_vec).unwrap_or_default();
    let resp = handle(&mut req);
    assert!(req.iter().all(|&b| b == 0), "the request is zeroed");
    let (status, out) = read_response(&resp).expect("an NSK1 response");
    assert!(status <= 11 || status == BAD_REQUEST, "status {status}");
    let size = match (status, op) {
        (0, 2) => 640,
        (0, 3) => 64,
        (0, 4) => 48,
        _ => 0,
    };
    assert_eq!(out.len(), size, "op {op} status {status}");
    if op == 5 && status == 0 {
        assert_eq!(body, g.verify, "only the golden proof is accepted");
    }
    if op == 4 && status == 0 {
        assert_eq!(
            &out[..16],
            shield_kit::test_prover::TEST_PROOF,
            "a test proof"
        );
        let words = air8::shield::input::parse(&body[32..])
            .expect("NPW1")
            .w
            .words();
        let mut check = request(
            5,
            &[
                &words
                    .iter()
                    .flat_map(|w| w.to_le_bytes())
                    .collect::<Vec<u8>>()[..],
                out,
            ]
            .concat(),
        );
        let refused = read_response(&handle(&mut check)).map(|r| r.0);
        assert_eq!(refused, Some(1), "no verifier accepts a test proof");
    }
});
