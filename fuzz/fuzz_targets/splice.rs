// NONOS Operating System (AGPL-3.0-or-later)
//! The input a target reads: the fuzzer bytes as they are, or, when they are
//! shorter than `base` and carry a 4-byte offset, written over `base` there,
//! so the parser is reached past its head as well as refused in it.

pub fn splice(data: &[u8], base: &[u8]) -> Vec<u8> {
    if data.len() < 4 || data.len() >= base.len() {
        return data.to_vec();
    }
    let at = u32::from_le_bytes([data[0], data[1], data[2], data[3]]) as usize % base.len();
    let mut bytes = base.to_vec();
    for (x, b) in bytes.iter_mut().skip(at).zip(&data[4..]) {
        *x = *b;
    }
    bytes
}

/// A file of the spec directory.
pub fn spec(rel: &str) -> Vec<u8> {
    let path = format!("{}/../spec/{rel}", env!("CARGO_MANIFEST_DIR"));
    std::fs::read(&path).unwrap_or_else(|e| panic!("{path}: {e}"))
}

/// The public words of `words.json` in a spec directory.
pub fn words(dir: &str) -> Vec<u64> {
    let text = String::from_utf8(spec(&format!("{dir}/words.json"))).expect("utf8");
    let inner = text
        .split('[')
        .nth(1)
        .and_then(|s| s.split(']').next())
        .expect("a list");
    inner
        .split(',')
        .map(|w| w.trim().parse().expect("a word"))
        .collect()
}
