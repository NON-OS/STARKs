// NONOS Operating System (AGPL-3.0-or-later)
//! A program image bound to one statement's public words, as the engine's
//! `Air`.

use super::*;

/// A program image bound to one statement's public words: the AIR the engine
/// verifies against.
pub struct ProgramAir<'a> {
    program: &'a Program,
    shape: Shape,
    boundaries: Vec<(usize, usize, Fp)>,
    challenges: [Fp2; 4],
}

impl<'a> ProgramAir<'a> {
    /// `None` when the words are fewer than the image reads, a boundary names
    /// a column off the trace, or the frame the image reads is not the
    /// statement's window over its width.
    pub fn new(program: &'a Program, shape: Shape, publics: &[Fp]) -> Option<ProgramAir<'a>> {
        if program.n_frame != shape.window * shape.trace_width
            || shape.region_width >= shape.trace_width
        {
            return None;
        }
        let mut boundaries = Vec::with_capacity(program.boundaries.len());
        for &(col, row, src) in &program.boundaries {
            if col >= shape.trace_width {
                return None;
            }
            let v = match src {
                Source::Value(v) => v,
                Source::Public(k) => *publics.get(k)?,
            };
            boundaries.push((col, row, v));
        }
        Some(ProgramAir {
            program,
            shape,
            boundaries,
            challenges: [Fp2::ZERO; 4],
        })
    }

    fn eval(&self, window: &[Fp2], periodic: &[Fp2]) -> Vec<Fp2> {
        let p = self.program;
        let mut vals: Vec<Fp2> = Vec::with_capacity(p.ops.len());
        let input = |k: u16| -> Fp2 {
            let k = k as usize;
            if k < p.n_frame {
                window.get(k).copied().unwrap_or(Fp2::ZERO)
            } else if k < p.n_frame + p.n_periodic {
                periodic.get(k - p.n_frame).copied().unwrap_or(Fp2::ZERO)
            } else {
                self.challenges[k - p.n_frame - p.n_periodic]
            }
        };
        for op in &p.ops {
            let v = match *op {
                Op::Const(c) => c,
                Op::Input(k) => input(k),
                Op::Add(a, b) => vals[a as usize] + vals[b as usize],
                Op::Sub(a, b) => vals[a as usize] - vals[b as usize],
                Op::Mul(a, b) => vals[a as usize] * vals[b as usize],
            };
            vals.push(v);
        }
        p.outputs.iter().map(|&o| vals[o as usize]).collect()
    }
}

impl Air for ProgramAir<'_> {
    fn log_trace_len(&self) -> u32 {
        self.program.log_t
    }
    fn trace_width(&self) -> usize {
        self.shape.trace_width
    }
    fn window_size(&self) -> usize {
        self.shape.window
    }
    fn constraint_degree(&self) -> usize {
        self.shape.constraint_degree
    }
    fn num_transition(&self) -> usize {
        self.program.outputs.len()
    }
    fn transition(&self, window: &[Fp], periodic: &[Fp]) -> Vec<Fp> {
        let w: Vec<Fp2> = window.iter().map(|v| Fp2::from_base(*v)).collect();
        let p: Vec<Fp2> = periodic.iter().map(|v| Fp2::from_base(*v)).collect();
        self.eval(&w, &p).iter().map(|v| v.c0).collect()
    }
    fn boundary(&self) -> Vec<(usize, usize, Fp)> {
        self.boundaries.clone()
    }
}

impl AirExt for ProgramAir<'_> {
    fn transition_ext(&self, window: &[Fp2], periodic: &[Fp2]) -> Vec<Fp2> {
        self.eval(window, periodic)
    }
    fn challenge_lanes(&self) -> usize {
        self.shape.challenge_lanes
    }
    fn mask_pair(&self) -> Option<(usize, usize)> {
        self.shape.mask_pair
    }
    fn periodic_count(&self) -> usize {
        self.program.n_periodic
    }
    fn periodic_at(&self, _g: Fp, _t: usize, _z: Fp2) -> Option<Vec<Fp2>> {
        None
    }
}

impl Permuted for ProgramAir<'_> {
    fn region_width(&self) -> usize {
        self.shape.region_width
    }
    fn set_challenges(&mut self, beta: Fp, gamma: Fp) {
        self.set_challenges_ext(Fp2::from_base(beta), Fp2::from_base(gamma));
    }
    /// The image reads the challenges as four base-field inputs, each
    /// component its own input: beta's two, then gamma's two.
    fn set_challenges_ext(&mut self, beta: Fp2, gamma: Fp2) {
        self.challenges = [
            Fp2::from_base(beta.c0),
            Fp2::from_base(beta.c1),
            Fp2::from_base(gamma.c0),
            Fp2::from_base(gamma.c1),
        ];
    }
    /// A verifier fills nothing: there is no trace here.
    fn fill_products(&self, _trace: &mut [Fp]) {}
}
