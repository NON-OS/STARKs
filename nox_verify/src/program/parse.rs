// NONOS Operating System (AGPL-3.0-or-later)
//! Reading a program image: its header, constraint tape and boundary list.

use super::*;

struct Cursor<'a> {
    b: &'a [u8],
    at: usize,
}

impl<'a> Cursor<'a> {
    fn take(&mut self, n: usize) -> Option<&'a [u8]> {
        let end = self.at.checked_add(n)?;
        let s = self.b.get(self.at..end)?;
        self.at = end;
        Some(s)
    }
    fn u8(&mut self) -> Option<u8> {
        self.take(1).map(|s| s[0])
    }
    fn u16(&mut self) -> Option<u16> {
        self.take(2).map(|s| u16::from_be_bytes([s[0], s[1]]))
    }
    fn u64(&mut self) -> Option<u64> {
        let s = self.take(8)?;
        let mut a = [0u8; 8];
        a.copy_from_slice(s);
        Some(u64::from_be_bytes(a))
    }
    fn fp(&mut self) -> Option<Fp> {
        let v = self.u64()?;
        (v < crate::crypto::stark::field::P).then(|| Fp::from_u64(v))
    }
}

impl Program {
    /// Parse an image, or `None` for anything malformed: a truncated or
    /// trailing byte, an operand naming a later result, a non-canonical
    /// constant, an inversion (no shipped circuit has one, and refusing them
    /// keeps every evaluation total), or a boundary row off the trace domain.
    pub fn parse(bytes: &[u8], window: usize) -> Option<Program> {
        let mut c = Cursor { b: bytes, at: 0 };
        let n_ops = c.u16()? as usize;
        let n_out = c.u16()? as usize;
        let n_bnd = c.u16()? as usize;
        let n_rows = c.u16()? as usize;
        let n_frame = c.u16()? as usize;
        let n_periodic = c.u16()? as usize;
        let log_t = c.u8()? as u32;
        let n_exempt = c.u8()? as usize;
        if log_t == 0 || log_t > 24 {
            return None;
        }
        let t = 1usize << log_t;
        let g = root_of_unity(log_t);

        /*
         * The engine exempts the transition on the last `window - 1` rows and
         * nothing else. An image claiming any other exemption describes a
         * circuit this engine does not evaluate, so it is refused rather than
         * reinterpreted.
         */
        if n_exempt != window.checked_sub(1)? {
            return None;
        }
        for k in 0..n_exempt {
            if c.fp()? != g.pow((t - 1 - k) as u64) {
                return None;
            }
        }

        let n_inputs = n_frame + n_periodic + 4;
        let mut ops = Vec::with_capacity(n_ops);
        for i in 0..n_ops {
            let earlier = |a: u16| (a as usize) < i;
            let op = match c.u8()? {
                0 => Op::Const(Fp2 { c0: c.fp()?, c1: c.fp()? }),
                1 => {
                    let k = c.u16()?;
                    if k as usize >= n_inputs {
                        return None;
                    }
                    Op::Input(k)
                }
                k @ 2..=4 => {
                    let (a, b) = (c.u16()?, c.u16()?);
                    if !earlier(a) || !earlier(b) {
                        return None;
                    }
                    match k {
                        2 => Op::Add(a, b),
                        3 => Op::Sub(a, b),
                        _ => Op::Mul(a, b),
                    }
                }
                _ => return None,
            };
            ops.push(op);
        }
        let mut outputs = Vec::with_capacity(n_out);
        for _ in 0..n_out {
            let o = c.u16()?;
            if o as usize >= n_ops {
                return None;
            }
            outputs.push(o);
        }

        /*
         * Rows travel as g^row. The trace domain is small enough to index once,
         * and a value that is no power of g below t is no row.
         */
        let mut row_of = Vec::with_capacity(n_rows);
        let mut powers = Vec::with_capacity(t);
        let mut x = Fp::ONE;
        for _ in 0..t {
            powers.push(x);
            x = x * g;
        }
        for _ in 0..n_rows {
            let v = c.fp()?;
            row_of.push(powers.iter().position(|p| *p == v)?);
        }

        let mut boundaries = Vec::with_capacity(n_bnd);
        for _ in 0..n_bnd {
            let col = c.u8()? as usize;
            let row = *row_of.get(c.u16()? as usize)?;
            let src = match c.u8()? {
                0 => Source::Value(c.fp()?),
                1 => Source::Public(c.u8()? as usize),
                _ => return None,
            };
            boundaries.push((col, row, src));
        }
        if c.at != bytes.len() {
            return None;
        }
        Some(Program {
            log_t,
            n_frame,
            n_periodic,
            ops,
            outputs,
            boundaries,
        })
    }

    /// The highest public word a boundary reads, plus one: the fewest words a
    /// statement over this image can have.
    pub fn public_words(&self) -> usize {
        self.boundaries
            .iter()
            .filter_map(|(_, _, s)| match s {
                Source::Public(k) => Some(k + 1),
                Source::Value(_) => None,
            })
            .max()
            .unwrap_or(0)
    }
}
