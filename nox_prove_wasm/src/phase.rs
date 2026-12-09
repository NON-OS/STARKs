// NONOS Operating System (AGPL-3.0-or-later)

//! The progress of a proof, out to the page: as each phase of the prover
//! ends (`stark8::stark::Phase`, numbered from 1 in transcript order) the
//! module calls the import `env.np_phase` with its number and nothing else;
//! a return of 0 stops the proof, which is then refused with `CANCELLED`
//! after every prover buffer is cleared. Natively nothing is imported and
//! every proof goes on.

use stark8::stark::Phase;

/// The refusal of a proof the page stopped.
pub const CANCELLED: u32 = 12;

#[cfg(target_arch = "wasm32")]
#[link(wasm_import_module = "env")]
extern "C" {
    fn np_phase(phase: u32) -> u32;
}

/// Report the end of `ph`; false when the page asks to stop.
#[cfg(target_arch = "wasm32")]
pub fn at(ph: Phase) -> bool {
    // SAFETY: np_phase is an import of the page that takes and returns a
    // plain u32 and reads or writes no memory of this module.
    unsafe { np_phase(ph as u32 + 1) != 0 }
}

/// Report the end of `ph`: natively, always go on.
#[cfg(not(target_arch = "wasm32"))]
pub fn at(_: Phase) -> bool {
    true
}
