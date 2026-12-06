// NONOS Operating System (AGPL-3.0-or-later)

//! Reading a proof: every length from the shape, every element canonical, and
//! nothing left over.

use super::{Shape, MAGIC, VERSION};
use crate::fp::{Fp, P};
use crate::fp3::Fp3;
use crate::fri::{Opening, Proof as FriProof, RADIX};
use crate::stark::{rows::RowOpening, Proof};
use alloc::vec::Vec;

pub(super) struct R<'a>(pub(super) &'a [u8]);

impl R<'_> {
    pub(super) fn take<const N: usize>(&mut self) -> Option<[u8; N]> {
        let (h, t) = self.0.split_first_chunk::<N>()?;
        self.0 = t;
        Some(*h)
    }
    pub(super) fn u64(&mut self) -> Option<u64> {
        self.take::<8>().map(u64::from_be_bytes)
    }
    pub(super) fn fp(&mut self) -> Option<Fp> {
        self.u64().filter(|&v| v < P).map(Fp::new)
    }
    pub(super) fn fp3(&mut self) -> Option<Fp3> {
        Some(Fp3::new(self.fp()?, self.fp()?, self.fp()?))
    }
    pub(super) fn salt(&mut self) -> Option<[Fp; 2]> {
        Some([self.fp()?, self.fp()?])
    }
    pub(super) fn fps(&mut self, n: usize) -> Option<Vec<Fp>> {
        (0..n).map(|_| self.fp()).collect()
    }
    pub(super) fn fp3s(&mut self, n: usize) -> Option<Vec<Fp3>> {
        (0..n).map(|_| self.fp3()).collect()
    }
    pub(super) fn digests(&mut self, n: usize) -> Option<Vec<[u8; 32]>> {
        (0..n).map(|_| self.take::<32>()).collect()
    }
}

/// The proof `bytes` encode, if they are exactly an encoding of `shape`.
pub fn decode(bytes: &[u8], s: &Shape) -> Option<Proof> {
    if bytes.len() != s.bytes() || s.log_l < 3 * s.folds as u32 + 3 {
        return None;
    }
    let mut r = R(bytes);
    let mut p = head(&mut r, s, VERSION)?;
    let ln = s.log_l;
    let len = |depth: u32| crate::merkle::path_len(depth, s.log_arity);
    let (mut trace_rows, mut comp_rows, mut openings) = (Vec::new(), Vec::new(), Vec::new());
    for _ in 0..s.queries {
        trace_rows.push(RowOpening {
            salt: r.salt()?,
            values: r.fps(s.width)?,
            path: r.digests(len(ln))?,
        });
        comp_rows.push(RowOpening {
            salt: r.salt()?,
            values: r.fps(3 * s.chunks + 3)?,
            path: r.digests(len(ln))?,
        });
        let layers = (0..s.folds)
            .map(|l| {
                let salt = r.salt()?;
                let v = r.fp3s(RADIX)?;
                let values: [Fp3; RADIX] = v.try_into().ok()?;
                Some(Opening {
                    salt,
                    values,
                    path: r.digests(len(ln - 3 - 3 * l as u32))?,
                })
            })
            .collect::<Option<Vec<_>>>()?;
        openings.push(layers);
    }
    if !r.0.is_empty() {
        return None;
    }
    (p.trace_rows, p.comp_rows, p.fri.openings) = (trace_rows, comp_rows, openings);
    Some(p)
}

/// The magic, `version` and everything before the openings, as a proof with
/// none.
pub(super) fn head(r: &mut R, s: &Shape, version: u8) -> Option<Proof> {
    if r.take::<4>()? != MAGIC || r.take::<1>()?[0] != version {
        return None;
    }
    let trace_root = r.take::<32>()?;
    let comp_root = r.take::<32>()?;
    let (trace_z, trace_gz, comp_z) = (r.fp3s(s.width)?, r.fp3s(s.width)?, r.fp3s(s.chunks)?);
    let deep_nonce = r.u64()?;
    let roots = r.digests(s.folds)?;
    let commit_nonces = (0..s.folds).map(|_| r.u64()).collect::<Option<Vec<_>>>()?;
    let last = r.fp3s(s.last)?;
    let query_nonce = r.u64()?;
    let fri = FriProof {
        roots,
        commit_nonces,
        last,
        query_nonce,
        openings: Vec::new(),
    };
    Some(Proof {
        trace_root,
        comp_root,
        trace_z,
        trace_gz,
        comp_z,
        deep_nonce,
        fri,
        trace_rows: Vec::new(),
        comp_rows: Vec::new(),
    })
}
