// NONOS Operating System (AGPL-3.0-or-later)

//! The device API on the golden vectors of spec/t1-user: each op, each
//! refusal, malformed requests, and the NPW1 bytes zeroed after each call.

use shield_kit::{handle, read_response, request, BAD_REQUEST};

const DIR: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../spec/t1-user");

fn file(name: &str) -> Vec<u8> {
    std::fs::read(format!("{DIR}/{name}")).unwrap_or_else(|e| panic!("{name}: {e}"))
}

/// The status and body of op `op` on `body`, with the request checked
/// zeroed after the call.
fn call(op: u16, body: &[u8]) -> (u32, Vec<u8>) {
    let mut req = request(op, body);
    let resp = handle(&mut req);
    assert!(
        req.iter().all(|&b| b == 0),
        "op {op}: the request is zeroed"
    );
    let (s, b) = read_response(&resp).expect("NSK1");
    (s, b.to_vec())
}

fn words() -> Vec<u8> {
    let text = String::from_utf8(file("words.json")).expect("utf8");
    let list = text
        .split('[')
        .nth(1)
        .and_then(|s| s.split(']').next())
        .expect("words");
    list.split(',')
        .flat_map(|w| w.trim().parse::<u64>().expect("a word").to_le_bytes())
        .collect()
}

#[test]
fn check_words_and_nullifiers_of_the_user_transfer() {
    let npw = file("witness.npw");
    assert_eq!(call(1, &npw), (0, vec![]));
    assert_eq!(call(2, &npw), (0, words()));
    let (s, nf) = call(3, &npw);
    assert_eq!((s, nf.len()), (0, 64));
    let w = words();
    let at = |i: usize| w[8 * i..8 * i + 32].to_vec();
    let (n0, n1) = (
        air8::shield::layout::public::NF[0],
        air8::shield::layout::public::NF[1],
    );
    assert_eq!(
        [at(n0), at(n1)].concat(),
        nf,
        "the nullifiers are the public ones"
    );
}

#[test]
fn each_invalid_witness_is_refused_with_its_code() {
    for e in std::fs::read_dir(format!("{DIR}/invalid")).expect("invalid/") {
        let name = e.expect("entry").file_name().into_string().expect("name");
        let code: u32 = name
            .split('-')
            .next()
            .and_then(|c| c.parse().ok())
            .expect("code");
        let npw = file(&format!("invalid/{name}"));
        assert_eq!(call(1, &npw).0, code, "{name}: check");
        assert_eq!(
            call(4, &[&[7u8; 32][..], &npw].concat()).0,
            code,
            "{name}: prove"
        );
    }
}

#[test]
fn a_proof_made_here_and_the_golden_proof_verify_and_a_flip_does_not() {
    let (s, proof) = call(4, &[&[0x42u8; 32][..], &file("witness.npw")].concat());
    assert_eq!(s, 0);
    let w = words();
    assert_eq!(call(5, &[&w[..], &proof].concat()).0, 0);
    let golden = file("proof.bin");
    assert_eq!(call(5, &[&w[..], &golden].concat()).0, 0);
    let mut bad = golden.clone();
    bad[golden.len() / 2] ^= 1;
    assert_eq!(call(5, &[&w[..], &bad].concat()).0, 1);
}

#[test]
fn malformed_requests_are_bad_requests() {
    let npw = file("witness.npw");
    let mut r = request(1, &npw);
    r[0] = b'X';
    assert_eq!(
        read_response(&handle(&mut r)).map(|x| x.0),
        Some(BAD_REQUEST)
    );
    let mut r = request(1, &npw);
    r.push(0);
    assert_eq!(
        read_response(&handle(&mut r)).map(|x| x.0),
        Some(BAD_REQUEST)
    );
    assert_eq!(call(9, &npw).0, BAD_REQUEST);
    assert_eq!(call(4, &[1u8; 31]).0, BAD_REQUEST);
    assert_eq!(call(5, &[0u8; 100]).0, BAD_REQUEST);
    assert_eq!(call(1, &npw[..100]).0, 1);
}
