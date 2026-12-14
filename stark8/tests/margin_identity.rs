// NONOS Operating System (AGPL-3.0-or-later)

//! The set identity names the random-row margin and the pairing of the DEEP
//! coefficients: every named set pairs them, so its identity is the seven
//! words, the margin and the word 1, and a proof made before, under 28 or 32
//! bytes, diverges at the first draw
//! (`t1lab/tests/margin_identity.rs` refuses a proof made at another margin).

use stark8::stark::{Params, FORMAT8, T1};

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

#[test]
fn format_8_names_its_margin_and_the_pairing() {
    assert_eq!(
        hex(&FORMAT8.identity()),
        "000000030000003600000014000000140000001400000003000000010000000200000001"
    );
    let unpaired = Params { pair_gammas: false, ..FORMAT8 };
    assert_eq!(unpaired.identity().len(), 28);
    assert_eq!(&FORMAT8.identity()[..28], &unpaired.identity()[..]);
}

#[test]
fn t1_names_its_margin() {
    let id = T1.identity();
    assert_eq!(id.len(), 36);
    assert_eq!(&id[28..32], &7u32.to_be_bytes());
    assert_eq!(&id[32..], &1u32.to_be_bytes());
    let old = Params { zk_margin: 2, ..T1 };
    assert_eq!(&id[..28], &old.identity()[..28]);
    assert_eq!(&old.identity()[28..32], &2u32.to_be_bytes());
}
