// NONOS Operating System (AGPL-3.0-or-later)

//! Keccak-256: the Merkle hash of `merkle.rs` and the transcript of
//! `transcript.rs`, behind the `Hash` interface.

use super::{Challenger, Hash};
use crate::fp::Fp;
use crate::fp3::Fp3;
use crate::merkle::Digest;
use crate::transcript::Transcript;

pub struct Keccak;

impl Hash for Keccak {
    type Challenger = Transcript;
    fn leaf(row: &[Fp]) -> Digest {
        crate::merkle::leaf(row)
    }
    fn node(children: &[Digest]) -> Digest {
        crate::merkle::node(children)
    }
}

impl Challenger for Transcript {
    fn new(label: &[u8]) -> Self {
        Transcript::new(label)
    }
    fn absorb(&mut self, data: &[u8]) {
        Transcript::absorb(self, data)
    }
    fn absorb_digest(&mut self, d: &Digest) {
        Transcript::absorb(self, d)
    }
    fn absorb_fp(&mut self, xs: &[Fp]) {
        Transcript::absorb_fp(self, xs)
    }
    fn absorb_fp3(&mut self, xs: &[Fp3]) {
        Transcript::absorb_fp3(self, xs)
    }
    fn draw_fp(&mut self) -> Fp {
        Transcript::draw_fp(self)
    }
    fn draw_fp3(&mut self) -> Fp3 {
        Transcript::draw_fp3(self)
    }
    fn draw_index(&mut self, bits: u32) -> usize {
        Transcript::draw_index(self, bits)
    }
    fn grind(&mut self, bits: u32) -> u64 {
        Transcript::grind(self, bits)
    }
    fn check_grind(&mut self, nonce: u64, bits: u32) -> bool {
        Transcript::check_grind(self, nonce, bits)
    }
}
