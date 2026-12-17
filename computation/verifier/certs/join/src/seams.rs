//! The real-valued functions this crate adds on top of the interval layer: the constants of
//! the seams (L.6, L.9), as enclosures in ivl (MPFR, outward rounding). Each is a composition
//! of ivl operations only (from_i64, from_ratio, mul, div, exp); ivl is not edited.
//!
//! Tested in tests/reference.rs against 60-digit mpmath values at more than 200 arguments,
//! including the special branches (c = 0, negative c, large c, d = 0).

use ivl::Interval;

/// An enclosure of e^c.
pub fn exp_int(c: i64, prec: u32) -> Interval {
    Interval::from_i64(c, prec).exp()
}

/// An enclosure of d * c^2 * e^-c. Seam 2 (L.9) is den_seam(900, 22) < 1/1000.
pub fn den_seam(d: i64, c: i64, prec: u32) -> Interval {
    let cc = Interval::from_i64(c, prec).mul(&Interval::from_i64(c, prec));
    Interval::from_i64(d, prec).mul(&cc).div(&exp_int(c, prec))
}

/// An enclosure of k * c * e^-c, the bound n e^-c with n = k c. L.6 needs
/// sparse_seam(128, 22) < 1/1000.
pub fn sparse_seam(k: i64, c: i64, prec: u32) -> Interval {
    Interval::from_i64(k, prec).mul(&Interval::from_i64(c, prec)).div(&exp_int(c, prec))
}

/// An enclosure of (1/1000) e^c / c, the rank at which the sparse test n e^-c <= 1/1000
/// first fails at ratio c (L.9, for reading). UNDEFINED at c = 0.
pub fn sparse_rank(c: i64, prec: u32) -> Interval {
    Interval::from_ratio(1, 1000, prec).mul(&exp_int(c, prec)).div(&Interval::from_i64(c, prec))
}
