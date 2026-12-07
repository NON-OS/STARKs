// NONOS Operating System (AGPL-3.0-or-later)

//! The wallet-facing types: the launch circuit's pinned periodic root, the
//! errors a proof can fail with, the prover's phases and the options a call
//! takes.

use super::*;

/// The periodic root of the radix-4, 24-byte-digest build: what a verifier of
/// that build holds.
const ROOT_24: [u8; 24] = [
    0x76, 0x10, 0xe7, 0x59, 0x93, 0xc1, 0xde, 0x7b, 0x8d, 0xa0, 0x7a, 0x5c, 0xa6, 0x92, 0x0f, 0x0e,
    0x66, 0xcd, 0xb8, 0x8d, 0x6a, 0x43, 0x3e, 0x23,
];

/// The deployed circuit's periodic root (spec/transfer/MANIFEST.md): overlay,
/// checkpoint rule, 32-byte digests, radix 8.
const ROOT_32: [u8; 32] = [
    0x89, 0x8b, 0x80, 0x0f, 0x60, 0xf4, 0x67, 0xf0, 0x4a, 0xc9, 0x14, 0x0f, 0xb4, 0x25, 0xcd, 0x54,
    0x18, 0x1e, 0x4d, 0x16, 0x42, 0xf6, 0x1f, 0xc3, 0x8b, 0x59, 0x65, 0xd0, 0x8a, 0xce, 0x28, 0x88,
];

/// The periodic root a cache must carry, chosen by the digest width the engine
/// was built with, so a workspace build that unifies the engine's features
/// still pins the root of the width it hashes at. A cache whose root is
/// anything else is refused before use.
pub const PERIODIC_ROOT: [u8; DIGEST_BYTES] = {
    let src: &[u8] = if DIGEST_BYTES == 24 {
        &ROOT_24
    } else {
        &ROOT_32
    };
    let mut out = [0u8; DIGEST_BYTES];
    let mut i = 0;
    while i < DIGEST_BYTES {
        out[i] = src[i];
        i += 1;
    }
    out
};

/// Why a proof was not made or not accepted. Every refusal is one of these;
/// nothing in this crate panics on its input.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Error {
    /// The request or the seed file is malformed or inconsistent.
    Request(String),
    /// The request breaks an anonymity default and does not opt out of it.
    Policy(String),
    /// The entropy ran out: pass `ENTROPY_BYTES` fresh bytes.
    Entropy(String),
    /// The periodic cache is malformed or belongs to another circuit.
    Cache(String),
    /// The circuit refused the witness: a spend that cannot be proved.
    Circuit(String),
    /// A proof failed verification. From `prove_with` this means nothing
    /// was returned; from `verify`, the proof is not accepted.
    NotVerified(String),
    /// The proof verified but the zero-knowledge rank condition was not
    /// certified for it (stark_proofs/docs/12-zero-knowledge.md, Section 4.4). Nothing was
    /// returned: prove again with fresh entropy. About one proof in 2,044.
    Rank(String),
    /// The caller cancelled between phases.
    Cancelled,
}

impl Error {
    /// A stable number per kind, the one the C and wallet interfaces return.
    /// Never renumber: a wallet maps these one to one to what it shows. 8 is the
    /// C interface's null-pointer code, which has no `Error` of its own.
    pub const fn code(&self) -> i32 {
        match self {
            Error::Request(_) => 1,
            Error::Policy(_) => 2,
            Error::Entropy(_) => 3,
            Error::Cache(_) => 4,
            Error::Circuit(_) => 5,
            Error::NotVerified(_) => 6,
            Error::Cancelled => 7,
            Error::Rank(_) => 9,
        }
    }
}

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Error::Request(s) => write!(f, "request: {s}"),
            Error::Policy(s) => write!(f, "anonymity default: {s}"),
            Error::Entropy(s) => write!(f, "entropy: {s}"),
            Error::Cache(s) => write!(f, "periodic cache: {s}"),
            Error::Circuit(s) => write!(f, "circuit: {s}"),
            Error::NotVerified(s) => write!(f, "not verified: {s}"),
            Error::Rank(s) => write!(f, "rank condition: {s}"),
            Error::Cancelled => write!(f, "cancelled"),
        }
    }
}

impl std::error::Error for Error {}

/// The phases a proof reports, in order.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Phase {
    Request,
    Blinding,
    Region,
    Products,
    Periodic,
    Composition,
    CompositionTree,
    Deep,
    Fri,
    Queries,
    Verified,
}

impl Phase {
    /// The phase the prover reports under `name`, and how far through the
    /// whole proof it ends, from measured phase times on eight cores.
    pub(crate) fn of(name: &str) -> Option<(Phase, f32)> {
        Some(match name {
            "region committed" => (Phase::Region, 0.14),
            "products committed" => (Phase::Products, 0.22),
            "periodic" => (Phase::Periodic, 0.24),
            "composition" => (Phase::Composition, 0.42),
            "composition tree" => (Phase::CompositionTree, 0.46),
            "deep" => (Phase::Deep, 0.55),
            "fri" => (Phase::Fri, 0.93),
            "queries" => (Phase::Queries, 0.96),
            _ => return None,
        })
    }
}

/// What a caller may pass besides the request, the seed and the entropy.
#[derive(Default)]
pub struct Options<'a> {
    /// The periodic cache the app bundles. Without it the tree is rebuilt,
    /// a quarter more time and half a gigabyte more memory.
    pub cache: Option<&'a [u8]>,
    /// Called at every phase boundary with the phase just finished and the
    /// fraction of the proof done.
    pub progress: Option<&'a (dyn Fn(Phase, f32) + Sync)>,
    /// Set to stop the proof at the next phase boundary.
    pub cancel: Option<&'a AtomicBool>,
}

impl Options<'_> {
    pub(crate) fn report(&self, p: Phase, f: f32) {
        if let Some(cb) = self.progress {
            cb(p, f);
        }
    }

    pub(crate) fn cancelled(&self) -> bool {
        self.cancel
            .map(|c| c.load(Ordering::Relaxed))
            .unwrap_or(false)
    }
}
