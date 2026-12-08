// NONOS Operating System (AGPL-3.0-or-later)

//! The shield device API: one request in, one response out, as bytes, so a
//! capsule serves it over any message channel. No std, no threads, no
//! clock; randomness comes in the request.
//!
//! A request is "NSK1", the op (u16 LE), flags (u16, 0), the body length
//! (u32 LE) and the body. A response is "NSK1", the status (u32 LE: 0, or a
//! refusal code of `air8::shield::check`, 10 the prover refused, 64 a bad
//! request), the body length (u32 LE) and the body.
//!
//! | op | body | response body |
//! |---|---|---|
//! | 1 check | NPW1 | empty |
//! | 2 words | NPW1 | the 80 public words, u64 LE |
//! | 3 nullifiers | NPW1 | the two nullifiers, 4 u64 LE each |
//! | 4 prove | 32 bytes of entropy, then NPW1 | the proof (compact wire) |
//! | 5 verify | the 80 words (u64 LE), then the proof | empty; status 0 accepted, 1 refused |
//!
//! Every NPW1 body is zeroed in the request before `handle` returns, and the
//! parsed witness wiped; nothing is logged.

#![no_std]

extern crate alloc;

mod ops;
#[cfg(feature = "test_prover")]
pub mod test_prover;

use alloc::vec::Vec;

pub const MAGIC: &[u8; 4] = b"NSK1";
pub const BAD_REQUEST: u32 = 64;
/// The bytes of entropy a prove request carries.
pub const ENTROPY: usize = 32;

/// The response to `req`. The NPW1 bytes in `req` are zeroed.
pub fn handle(req: &mut [u8]) -> Vec<u8> {
    let (status, body) = match split(req) {
        Some((op, body)) => ops::run(op, body),
        None => (BAD_REQUEST, Vec::new()),
    };
    for b in req.iter_mut() {
        // SAFETY: `b` is a valid, exclusive byte of the request; a volatile
        // write keeps the store from being dropped as dead.
        unsafe { core::ptr::write_volatile(b, 0) };
    }
    response(status, &body)
}

/// The op and the body of a well-formed request.
fn split(req: &mut [u8]) -> Option<(u16, &mut [u8])> {
    let (head, body) = req.split_at_mut_checked(12)?;
    let op = u16::from_le_bytes([head[4], head[5]]);
    let flags = u16::from_le_bytes([head[6], head[7]]);
    let len = u32::from_le_bytes([head[8], head[9], head[10], head[11]]) as usize;
    (&head[..4] == MAGIC && flags == 0 && len == body.len()).then_some((op, body))
}

/// A request: the op and its body.
pub fn request(op: u16, body: &[u8]) -> Vec<u8> {
    let mut r = Vec::from(&MAGIC[..]);
    r.extend_from_slice(&op.to_le_bytes());
    r.extend_from_slice(&0u16.to_le_bytes());
    r.extend_from_slice(&(body.len() as u32).to_le_bytes());
    r.extend_from_slice(body);
    r
}

/// A response: the status and its body.
pub fn response(status: u32, body: &[u8]) -> Vec<u8> {
    let mut r = Vec::from(&MAGIC[..]);
    r.extend_from_slice(&status.to_le_bytes());
    r.extend_from_slice(&(body.len() as u32).to_le_bytes());
    r.extend_from_slice(body);
    r
}

/// The status and body of a response, if it is NSK1.
pub fn read_response(r: &[u8]) -> Option<(u32, &[u8])> {
    let (head, body) = r.split_at_checked(12)?;
    let status = u32::from_le_bytes([head[4], head[5], head[6], head[7]]);
    let len = u32::from_le_bytes([head[8], head[9], head[10], head[11]]) as usize;
    (&head[..4] == MAGIC && len == body.len()).then_some((status, body))
}
