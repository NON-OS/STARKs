// NONOS Operating System (AGPL-3.0-or-later)
//! A spend's wallet inputs as text: its request, which names the pool's
//! leaves and roots, the payee and the fees, and its seed file, which holds
//! the fixture secrets and the notes they own.

use super::cases::Case;
use stark_proofs::crypto::stark::air::RATE;
use stark_proofs::crypto::stark::field::Fp;
use stark_proofs::shield::note::Note;

pub fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn note_json(n: &Note) -> String {
    format!(
        "{{\"value\": {}, \"asset_id\": {}, \"spend_pk\": {:?}, \"blinding\": {:?}}}",
        n.value, n.asset_id, n.spend_pk, n.blinding
    )
}

/// The request for spend `c` of the notes committed as `cms` under `root`,
/// its fee paid to `submitter` and output 0 to `payee_pk` when `c` pays one.
pub fn request(c: &Case, cms: &[String], root: &str, submitter: &str, payee_pk: &str) -> String {
    let spend_pk = if c.to_payee {
        format!("[\"{payee_pk}\", \"self\"]")
    } else {
        "[\"self\", \"self\"]".into()
    };
    let request = format!(
        "{{\n  \"asset_id\": {},\n  \"pool_leaves\": [\"{}\", \"{}\"],\n  \"assoc_leaves\": [\"{}\", \"{}\"],\n  \
         \"input_pool_index\": [0, 1],\n  \"input_assoc_index\": [0, 1],\n  \"note_root\": \"{root}\",\n  \
         \"assoc_root\": \"{root}\",\n  \"recipient\": \"{}\",\n  \"fee_recipient\": \"{submitter}\",\n  \
         \"clearing_price\": {},\n  \"public_amount\": {},\n  \"fee\": {},\n  \"output_values\": [{}, {}],\n  \
         \"output_spend_pk\": {spend_pk}\n}}\n",
        c.asset, cms[0], cms[1], cms[0], cms[1], c.recipient, c.clearing_price, c.public_amount, c.fee, c.outputs[0], c.outputs[1]
    );
    // Word 36: every vector in the 37-word set proves at one grid time.
    if cfg!(feature = "not_before") {
        request.replacen('{', "{\n  \"not_before\": 1790000400,", 1)
    } else {
        request
    }
}

/// The seed file holding the secrets `sks` and the notes they own.
pub fn seed(sks: &[[Fp; RATE]; 2], notes: &[Note; 2]) -> String {
    let limbs = |sk: &[Fp; RATE]| {
        format!(
            "[{}]",
            sk.iter()
                .map(|v| v.to_u64().to_string())
                .collect::<Vec<_>>()
                .join(", ")
        )
    };
    format!(
        "{{\n  \"artifact\": \"live-seed\",\n  \"warning\": \"fixture secrets for a test vector; they spend nothing\",\n  \
         \"secrets\": [{}, {}],\n  \"notes\": [{}, {}]\n}}\n",
        limbs(&sks[0]),
        limbs(&sks[1]),
        note_json(&notes[0]),
        note_json(&notes[1])
    )
}
