// NONOS Operating System (AGPL-3.0-or-later)

//! A statement every verifier must refuse, built only with the `forge`
//! feature: two equal nullifiers, one note spent as both inputs. The
//! constraints hold for it, so a proof of it is valid; only the check of
//! the public words refuses it. It exists to prove that the verifiers make
//! that check (`spec/t2-same-note`). No default build has it.

impl super::air::TransferAir {
    /// `new` without the refusal of two equal nullifiers.
    pub fn admitting_one_note_twice(words: &[u64]) -> Option<Self> {
        Self::build(words)
    }
}
