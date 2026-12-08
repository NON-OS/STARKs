// NONOS Operating System (AGPL-3.0-or-later)

//! The NSK1 golden vectors of spec/nsk1, replayed: each request gives its
//! response byte for byte and is zeroed after the call; every op has a
//! vector with status 0, and every status the API names has a vector but
//! 10 (the prover refusing a transfer that passed the checks: none known).

use shield_kit::{handle, read_response};
use std::collections::BTreeSet;

const DIR: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../spec/nsk1");

#[test]
fn each_golden_request_gives_its_response_byte_for_byte() {
    let mut seen = BTreeSet::new();
    for e in std::fs::read_dir(DIR).expect("spec/nsk1") {
        let name = e.expect("entry").file_name().into_string().expect("name");
        let Some(case) = name.strip_suffix(".req") else {
            continue;
        };
        let mut req = std::fs::read(format!("{DIR}/{name}")).expect("request");
        let want = std::fs::read(format!("{DIR}/{case}.resp")).expect("response");
        let got = handle(&mut req);
        assert!(got == want, "{case}: the response differs");
        assert!(req.iter().all(|&b| b == 0), "{case}: the request is zeroed");
        let status = read_response(&got).expect("NSK1").0;
        let op = case.split('-').next().and_then(|s| s.strip_prefix("op"));
        let named = case.split('-').nth(1).and_then(|s| s.strip_prefix('s'));
        assert_eq!(named, Some(status.to_string().as_str()), "{case}: status");
        seen.insert((op.expect("op").parse::<u16>().expect("op"), status));
    }
    let statuses: BTreeSet<u32> = seen.iter().map(|&(_, s)| s).collect();
    assert!((1..=5).all(|op| seen.contains(&(op, 0))), "status 0 per op");
    assert_eq!(statuses, (0..=9).chain([11, 64]).collect(), "every status");
}
