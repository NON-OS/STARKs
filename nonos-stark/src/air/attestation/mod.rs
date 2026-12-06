// NONOS Operating System (AGPL-3.0-or-later)

//! Format 7's attestation: the statement, its build, its trailer, the verifier,
//! enrolment and measurement.

pub(in crate::air) mod attest;
pub(in crate::air) mod attest_build;
pub(in crate::air) mod attest_trailer;
pub(in crate::air) mod attest_verify;
pub(in crate::air) mod enroll;
pub(in crate::air) mod measure;
