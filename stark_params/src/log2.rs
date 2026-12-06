// NONOS Operating System (AGPL-3.0-or-later)

//! Base-2 logarithm without `std`, so the calculator links into a gate.
//!
//! `x = 2^e · m` with `m` in `[1, 2)`, and `ln m = 2 atanh(s)` with
//! `s = (m - 1)/(m + 1) ≤ 1/3`. The series in `s²` is summed until a term
//! falls below 2^-60, far inside the 0.01-bit resolution of every figure.

const LN2: f64 = core::f64::consts::LN_2;

/// log2 of a positive, finite, normal `x`. Anything else returns NaN, which
/// fails every comparison a caller makes.
pub fn log2(x: f64) -> f64 {
    if !x.is_normal() || x < 0.0 {
        return f64::NAN;
    }
    let bits = x.to_bits();
    let e = ((bits >> 52) & 0x7ff) as i64 - 1023;
    let m = f64::from_bits((bits & ((1u64 << 52) - 1)) | (1023u64 << 52));
    let s = (m - 1.0) / (m + 1.0);
    let s2 = s * s;
    let mut term = s;
    let mut sum = 0.0;
    let mut k = 1.0;
    while term > 1e-18 {
        sum += term / k;
        term *= s2;
        k += 2.0;
    }
    e as f64 + 2.0 * sum / LN2
}

#[cfg(test)]
mod tests {
    use super::log2;

    #[test]
    fn powers_of_two_are_exact_and_others_close() {
        for e in -60..60 {
            assert_eq!(log2(2f64.powi(e)), e as f64);
        }
        assert!((log2(3.0) - 1.584_962_500_721_156).abs() < 1e-12);
        assert!((log2(7.0) - 2.807_354_922_057_604).abs() < 1e-12);
        assert!((log2(48.0 / 7.0) - 2.777_607_578_663_552).abs() < 1e-12);
        assert!(log2(0.0).is_nan() && log2(-1.0).is_nan() && log2(f64::INFINITY).is_nan());
    }
}
