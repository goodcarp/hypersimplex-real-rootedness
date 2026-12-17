//! The two auxiliary functions the layer lacks (tm and lq, copy D.8), and
//! small helpers. Each function's reason for enclosing is written on it.

use ivl::{Interval, Rnd};

/// Below this magnitude tm and lq are enclosed by their slope bound instead
/// of the cancelling closed form.
pub const SMALL_LOG2: i64 = 40;

pub fn small(prec: u32) -> Interval {
    Interval::from_ratio(1, 1i64 << SMALL_LOG2, prec)
}

/// True iff `x` is the exact point 0.
pub fn is_exact_zero(x: &Interval) -> bool {
    match x.endpoints() {
        Some((l, h)) => l.is_zero() && h.is_zero(),
        None => false,
    }
}

/// tm(y) = 1/y - 1/(e^y - 1), tm(0) = 1/2 (copy D.8), enclosed on the
/// interval `y` (meant for a point or a very narrow interval).
///  * y the point 0: [1/2, 1/2].
///  * |y| < 2^-40 on all of y: [1/2 - |y|max/4, 1/2 + |y|max/4], by the mean
///    value theorem and |tm'| <= 1/4 on R (D.8).
///  * y excludes 0: 1/y - 1/expm1(y) in interval arithmetic (each piece
///    encloses its own range, so the difference encloses tm on y).
///  * otherwise: tm is decreasing on R (D.8), so the hull of tm at the two
///    ends (each a point, handled by the cases above).
pub fn tm_pt(y: &Interval) -> Interval {
    let p = y.prec();
    let half = Interval::from_ratio(1, 2, p);
    if is_exact_zero(y) {
        return half;
    }
    let ay = y.abs();
    if ay.lt(&small(p)) {
        let d = &ay.upper() / &Interval::from_i64(4, p);
        return (&half - &d).hull(&(&half + &d));
    }
    if y.excludes_zero() {
        let one = Interval::one(p);
        return &(&one / y) - &(&one / &y.expm1());
    }
    tm_pt(&y.upper()).hull(&tm_pt(&y.lower()))
}

/// tm over an interval: tm decreases on all of R (D.8), so its range on
/// [lo, hi] is [tm(hi), tm(lo)], contained in the hull of the two point
/// enclosures.
pub fn tm_range(y: &Interval) -> Interval {
    tm_pt(&y.upper()).hull(&tm_pt(&y.lower()))
}

/// lq(y) = (y - log(1+y))/y^2, lq(0) = 1/2 (copy D.8), for y > -1.
///  * y the point 0: 1/2.
///  * |y| < 2^-40 on all of y: [1/2 - |y|max/2, 1/2 + |y|max/2], by the
///    mean value theorem: |lq'(y)| = int_0^1 t^2/(1+yt)^2 dt <= 1/3 for
///    y >= 0 and <= 1/(3(1-|y|)^2) < 1/2 for -2^-40 < y < 0.
///  * y excludes 0 and y > -1: the closed form in interval arithmetic.
///  * otherwise: lq is decreasing on (-1, inf) (its derivative is
///    -int_0^1 t^2/(1+yt)^2 dt < 0), so the hull at the two ends.
pub fn lq_pt(y: &Interval) -> Interval {
    let p = y.prec();
    let half = Interval::from_ratio(1, 2, p);
    if is_exact_zero(y) {
        return half;
    }
    let ay = y.abs();
    if ay.lt(&small(p)) {
        let d = &ay.upper() / &Interval::from_i64(2, p);
        return (&half - &d).hull(&(&half + &d));
    }
    let minus_one = Interval::from_i64(-1, p);
    if y.excludes_zero() && y.gt(&minus_one) {
        return &(y - &y.log1p()) / &y.sqr();
    }
    if !y.gt(&minus_one) {
        return Interval::undefined(p);
    }
    lq_pt(&y.upper()).hull(&lq_pt(&y.lower()))
}

/// lq over an interval (decreasing on (-1, inf)).
pub fn lq_range(y: &Interval) -> Interval {
    lq_pt(&y.upper()).hull(&lq_pt(&y.lower()))
}

/// Lower endpoint printed rounded down (a lower bound), `n` digits.
pub fn lo_str(x: &Interval, n: usize) -> String {
    match x.endpoints() {
        Some((l, _)) => l.to_sci(n, Rnd::Down).unwrap_or_else(|| "UNDEFINED".into()),
        None => "UNDEFINED".into(),
    }
}

/// The interval printed outward with `n` digits.
pub fn ivs(x: &Interval, n: usize) -> String {
    x.to_decimal_string(n)
}

/// For printing and steering only (never certified): the midpoint as f64.
pub fn approx(x: &Interval) -> f64 {
    match x.endpoints() {
        Some((l, h)) => {
            let a: f64 = l.to_sci(20, Rnd::Down).and_then(|s| s.parse().ok()).unwrap_or(f64::NAN);
            let b: f64 = h.to_sci(20, Rnd::Up).and_then(|s| s.parse().ok()).unwrap_or(f64::NAN);
            0.5 * (a + b)
        }
        None => f64::NAN,
    }
}
