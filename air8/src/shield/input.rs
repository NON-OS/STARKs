// NONOS Operating System (AGPL-3.0-or-later)

//! NPW1: one user transfer as the prover takes it, in bytes. "NPW1", the
//! version (u16, 1) and the tree depth (u16, 26), then little-endian u64
//! words: sk (4); the asset (3); each of 2 inputs: dummy (0 or 1), v, r (3),
//! pos, seed (4), its 26 siblings (4 each); each of 3 outputs: t (4), v; n
//! and its 23 insert siblings (4 each); the 4 queue leaves (4 each); the
//! count of bound words (at most 8) and each as (offset, value); fee, tip,
//! amount in, amount out; the note root and the insert root before (4
//! each); the count of spent nullifiers (at most 1024) and each (4). Every
//! word is below p; nothing follows. `check` says whether it can be proved.

use super::hash::Digest;
use super::layout::{public, DEPTH, INSERT_DEPTH, QUEUE};
use super::witness::{Input, Output, Witness};
use alloc::vec::Vec;
use stark8::Fp;

pub const MAGIC: &[u8; 4] = b"NPW1";
pub const MAX_BOUND: usize = 8;
pub const MAX_SPENT: usize = 1024;

/// A transfer to prove: the witness, the roots its paths must rebuild, and
/// the nullifiers the caller knows are spent.
pub struct Transfer {
    pub w: Witness,
    pub root: Digest,
    pub root_old: Digest,
    pub spent: Vec<Digest>,
}

struct Words<'a>(&'a [u8]);

impl Words<'_> {
    fn u(&mut self) -> Option<u64> {
        let (h, t) = self.0.split_first_chunk::<8>()?;
        self.0 = t;
        Some(u64::from_le_bytes(*h)).filter(|&x| x < stark8::fp::P)
    }
    fn f<const N: usize>(&mut self) -> Option<[Fp; N]> {
        let mut a = [Fp::ZERO; N];
        for x in a.iter_mut() {
            *x = Fp::new(self.u()?);
        }
        Some(a)
    }
    fn digests(&mut self, n: usize) -> Option<Vec<Digest>> {
        (0..n).map(|_| self.f::<4>()).collect()
    }
}

/// The transfer in `b`, or None if it is not NPW1 at depth 26.
pub fn parse(b: &[u8]) -> Option<Transfer> {
    let rest = b.strip_prefix(MAGIC)?;
    let (head, rest) = rest.split_first_chunk::<4>()?;
    if head != &[1, 0, DEPTH as u8, 0] {
        return None;
    }
    let mut r = Words(rest);
    let (sk, asset) = (r.f::<4>()?, r.f::<3>()?);
    let mut input = || {
        let dummy = match r.u()? {
            0 => false,
            1 => true,
            _ => return None,
        };
        let (v, rb, pos, seed) = (r.u()?, r.f::<3>()?, r.u()?, r.f::<4>()?);
        let siblings = r.digests(DEPTH)?;
        Some(Input {
            dummy,
            v,
            r: rb,
            pos,
            seed,
            siblings,
        })
    };
    let inputs = [input()?, input()?];
    let mut output = || {
        Some(Output {
            t: r.f::<4>()?,
            v: r.u()?,
        })
    };
    let outputs = [output()?, output()?, output()?];
    let (n, insert_siblings) = (r.u()?, r.digests(INSERT_DEPTH)?);
    let q = r.digests(QUEUE)?;
    let nb = r.u()? as usize;
    let bound = (0..nb.min(MAX_BOUND + 1))
        .map(|_| Some((r.u()? as usize, r.u()?)))
        .collect::<Option<Vec<_>>>()?;
    if nb > MAX_BOUND || bound.iter().any(|&(i, _)| i >= public::WORDS) {
        return None;
    }
    let (fee, tip, amount_in, amount_out) = (r.u()?, r.u()?, r.u()?, r.u()?);
    let (root, root_old) = (r.f::<4>()?, r.f::<4>()?);
    let ns = r.u()? as usize;
    let spent = r.digests(ns.min(MAX_SPENT + 1))?;
    if ns > MAX_SPENT || !r.0.is_empty() {
        return None;
    }
    let queue = [q[0], q[1], q[2], q[3]];
    let w = Witness {
        sk,
        asset,
        inputs,
        outputs,
        n,
        insert_siblings,
        queue,
        bound,
        fee,
        tip,
        amount_in,
        amount_out,
    };
    Some(Transfer {
        w,
        root,
        root_old,
        spent,
    })
}
