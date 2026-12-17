//! Closed real intervals [lo, hi] with outward rounding on MPFR.
//!
//! INVARIANT. An `Interval` is either UNDEFINED or a pair of MPFR numbers
//! lo <= hi that are both finite (never NaN, never +-Inf) and both have exactly
//! the interval's precision. Every constructor goes through `from_ends`, which
//! enforces this and returns UNDEFINED otherwise (so an overflow to Inf, or a
//! NaN from MPFR, can only ever produce UNDEFINED).
//!
//! SOUNDNESS CONTRACT. For an operation F and inputs X1, ..., Xk, the result
//! contains F(x1, ..., xk) for every choice of reals xi in Xi, at any
//! precision. When no such enclosure can be given (the function is undefined
//! or unbounded somewhere on the input, or an input is UNDEFINED), the result
//! is UNDEFINED, for which `lt` and `gt` are false and `is_finite` is false.
//!
//! HOW THE ENDPOINTS ARE ROUNDED. Every MPFR call is correctly rounded in the
//! direction asked for. A lower endpoint is always computed with Rnd::Down
//! from a quantity that is <= every value of F on the input, and an upper
//! endpoint with Rnd::Up from a quantity that is >= every value. The comment
//! on each function names the monotonicity or the case analysis that says
//! which input endpoints give those extreme quantities.
//!
//! PRECISION. Each interval carries its precision in bits. Unary operations
//! work at the precision of their operand; binary operations at the larger
//! precision of their operands. Constructors take the precision explicitly.

use crate::mpfr::{Float, Fn1, Fn2, Rnd, MAX_PREC, MIN_PREC};
use std::cmp::Ordering;
use std::fmt;
use std::ops;

use Rnd::{Down, Up};

/// The default working precision in bits.
pub const DEFAULT_PREC: u32 = 128;

/// `factorial(n)` returns UNDEFINED for n above this (a running-time cap; the
/// certificates use small n).
pub const FACTORIAL_MAX: u64 = 1 << 20;

/// sin and cos of a non-point interval with an endpoint of magnitude above
/// 2^TRIG_LOCATE_MAX_LOG2 return [-1, 1] without locating the extrema. (The
/// limit keeps every candidate index m*pi/2 inside i64 with room to spare;
/// the location itself is rigorous at any magnitude.)
pub const TRIG_LOCATE_MAX_LOG2: u32 = 60;

/// Extra bits used when sin and cos locate the critical points m*pi/2.
/// Soundness does not depend on this number (the candidate set is a superset
/// at any working precision); it only makes the candidate set tight.
pub const TRIG_GUARD_BITS: u32 = 32;

/// A closed real interval, or UNDEFINED. See the module documentation.
#[derive(Clone)]
pub struct Interval {
    prec: u32,
    ends: Option<(Float, Float)>,
}

/// A decimal string outside the accepted grammar, or a malformed bound pair.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DecimalError(pub String);

impl fmt::Display for DecimalError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for DecimalError {}

// ---------------------------------------------------------------------------
// Decimal strings: a strict grammar, and an exact comparison.
// ---------------------------------------------------------------------------

/// A decimal number kept exactly: value = (-1)^neg * 0.D1 D2 ... Dk * 10^exp
/// with D1 != 0 and Dk != 0; zero has no digits.
#[derive(Debug, PartialEq, Eq)]
struct Decimal {
    neg: bool,
    digits: Vec<u8>,
    exp: i64,
}

/// Accepts exactly  [+-]? ( D+ ( '.' D* )? | '.' D+ ) ( [eE] [+-]? 0* D{1,9} )?
/// with D an ASCII digit. No blanks, no "inf", no "nan", no hexadecimal. (MPFR
/// itself accepts more than this, so the check comes first.) The exponent has
/// at most 9 digits after its leading zeros, which may be any in number.
fn parse_decimal(s: &str) -> Result<Decimal, DecimalError> {
    let err = |why: &str| Err(DecimalError(format!("bad decimal {:?}: {}", s, why)));
    let b = s.as_bytes();
    let mut i = 0;
    let mut neg = false;
    if i < b.len() && (b[i] == b'+' || b[i] == b'-') {
        neg = b[i] == b'-';
        i += 1;
    }
    let mut int_digits: Vec<u8> = Vec::new();
    while i < b.len() && b[i].is_ascii_digit() {
        int_digits.push(b[i] - b'0');
        i += 1;
    }
    let mut frac_digits: Vec<u8> = Vec::new();
    if i < b.len() && b[i] == b'.' {
        i += 1;
        while i < b.len() && b[i].is_ascii_digit() {
            frac_digits.push(b[i] - b'0');
            i += 1;
        }
    }
    if int_digits.is_empty() && frac_digits.is_empty() {
        return err("no digits in the significand");
    }
    let mut e10: i64 = 0;
    if i < b.len() && (b[i] == b'e' || b[i] == b'E') {
        i += 1;
        let mut eneg = false;
        if i < b.len() && (b[i] == b'+' || b[i] == b'-') {
            eneg = b[i] == b'-';
            i += 1;
        }
        let start = i;
        while i < b.len() && b[i] == b'0' {
            i += 1;
        }
        let first_sig = i;
        while i < b.len() && b[i].is_ascii_digit() {
            e10 = e10 * 10 + i64::from(b[i] - b'0');
            i += 1;
            if i - first_sig > 9 {
                return err("exponent has more than 9 significant digits");
            }
        }
        if i == start {
            return err("no digits in the exponent");
        }
        if eneg {
            e10 = -e10;
        }
    }
    if i != b.len() {
        return err("unexpected character");
    }
    // value = 0.(int_digits frac_digits) * 10^(len(int_digits) + e10)
    let mut exp = match i64::try_from(int_digits.len()) {
        Ok(n) => n + e10,
        Err(_) => return err("too long"),
    };
    let mut digits = int_digits;
    digits.extend_from_slice(&frac_digits);
    let lead = digits.iter().take_while(|&&d| d == 0).count();
    digits.drain(..lead);
    exp -= lead as i64;
    while digits.last() == Some(&0) {
        digits.pop();
    }
    if digits.is_empty() {
        return Ok(Decimal { neg: false, digits, exp: 0 });
    }
    Ok(Decimal { neg, digits, exp })
}

/// Exact order of two parsed decimals.
fn cmp_decimal(a: &Decimal, b: &Decimal) -> Ordering {
    let sign = |d: &Decimal| -> i32 {
        if d.digits.is_empty() {
            0
        } else if d.neg {
            -1
        } else {
            1
        }
    };
    let (sa, sb) = (sign(a), sign(b));
    if sa != sb {
        return sa.cmp(&sb);
    }
    if sa == 0 {
        return Ordering::Equal;
    }
    // Same nonzero sign: compare magnitudes. Normalised (first digit nonzero),
    // so a larger exponent is a larger magnitude; for equal exponents the
    // digit strings compare lexicographically (a proper prefix is smaller,
    // since neither has trailing zeros).
    let mag = a.exp.cmp(&b.exp).then_with(|| a.digits.cmp(&b.digits));
    if sa > 0 {
        mag
    } else {
        mag.reverse()
    }
}

// ---------------------------------------------------------------------------
// Small helpers on Float.
// ---------------------------------------------------------------------------

fn le(a: &Float, b: &Float) -> bool {
    matches!(a.cmp_f(b), Some(Ordering::Less) | Some(Ordering::Equal))
}

fn lt_f(a: &Float, b: &Float) -> bool {
    a.cmp_f(b) == Some(Ordering::Less)
}

fn is_neg(a: &Float) -> bool {
    a.sign() == Some(Ordering::Less)
}

fn is_pos(a: &Float) -> bool {
    a.sign() == Some(Ordering::Greater)
}

/// The least candidate, or None if any candidate is NaN or infinite.
fn least(c: Vec<Float>) -> Option<Float> {
    let mut best: Option<Float> = None;
    for x in c {
        if !x.is_finite() {
            return None;
        }
        best = match best {
            Some(b) if !lt_f(&x, &b) => Some(b),
            _ => Some(x),
        };
    }
    best
}

/// The greatest candidate, or None if any candidate is NaN or infinite.
fn greatest(c: Vec<Float>) -> Option<Float> {
    let mut best: Option<Float> = None;
    for x in c {
        if !x.is_finite() {
            return None;
        }
        best = match best {
            Some(b) if !lt_f(&b, &x) => Some(b),
            _ => Some(x),
        };
    }
    best
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Trig {
    Sin,
    Cos,
}

// ---------------------------------------------------------------------------
// Construction and inspection.
// ---------------------------------------------------------------------------

impl Interval {
    /// The UNDEFINED interval at precision `prec`.
    pub fn undefined(prec: u32) -> Interval {
        assert!(
            (MIN_PREC..=MAX_PREC).contains(&prec),
            "precision {} outside [{}, {}]",
            prec,
            MIN_PREC,
            MAX_PREC
        );
        Interval { prec, ends: None }
    }

    /// The single gate to a defined interval. `lo` is a lower bound and `hi`
    /// an upper bound computed by the caller; they are first brought to
    /// exactly `prec` bits (lo rounded Down, hi rounded Up, so the bounds stay
    /// valid), then the result is UNDEFINED if either is missing, NaN or
    /// infinite, or if lo > hi.
    fn from_ends(prec: u32, lo: Option<Float>, hi: Option<Float>) -> Interval {
        let (lo, hi) = match (lo, hi) {
            (Some(l), Some(h)) => (l, h),
            _ => return Interval::undefined(prec),
        };
        let lo = if lo.prec() == prec { lo } else { lo.round_to(prec, Down) };
        let hi = if hi.prec() == prec { hi } else { hi.round_to(prec, Up) };
        if !lo.is_finite() || !hi.is_finite() || !le(&lo, &hi) {
            return Interval::undefined(prec);
        }
        Interval { prec, ends: Some((lo, hi)) }
    }

    fn make(prec: u32, lo: Float, hi: Float) -> Interval {
        Interval::from_ends(prec, Some(lo), Some(hi))
    }

    /// The integer n: [n rounded Down, n rounded Up] (a point when prec >= 64,
    /// or whenever n is representable).
    pub fn from_i64(n: i64, prec: u32) -> Interval {
        Interval::make(prec, Float::from_i64(n, prec, Down), Float::from_i64(n, prec, Up))
    }

    /// The integer n, as `from_i64`.
    pub fn from_u64(n: u64, prec: u32) -> Interval {
        Interval::make(prec, Float::from_u64(n, prec, Down), Float::from_u64(n, prec, Up))
    }

    /// The rational p/q: [p/q rounded Down, p/q rounded Up]; UNDEFINED if
    /// q = 0. p and q are first held exactly in 64-bit MPFR numbers (every i64
    /// fits), so the only rounding is the correctly rounded division.
    pub fn from_ratio(p: i64, q: i64, prec: u32) -> Interval {
        if q == 0 {
            return Interval::undefined(prec);
        }
        let pf = Float::from_i64(p, 64, Down);
        let qf = Float::from_i64(q, 64, Down);
        Interval::make(
            prec,
            Float::apply2(Fn2::Div, &pf, &qf, prec, Down),
            Float::apply2(Fn2::Div, &pf, &qf, prec, Up),
        )
    }

    /// The exact decimal number written in `s` (grammar: see `parse_decimal`;
    /// e.g. ".999", "12.01", "-.19468", "1e-75"): lo is mpfr_set_str of `s`
    /// rounded Down and hi is mpfr_set_str of `s` rounded Up, so the interval
    /// is a point exactly when the decimal is representable at `prec`.
    /// Exponent range (MPFR's default, binary exponents in [1-2^30, 2^30-1]):
    /// a value too LARGE in magnitude (overflow, e.g. "1e999999999") gives
    /// UNDEFINED; a nonzero value too SMALL (underflow, e.g. "1e-999999999")
    /// gives a valid enclosure with one endpoint 0 and the other the smallest
    /// representable number of the right sign, e.g. [0, 2.4e-323228497].
    pub fn from_decimal(s: &str, prec: u32) -> Result<Interval, DecimalError> {
        parse_decimal(s)?;
        let lo = Float::from_str_radix10(s, prec, Down);
        let hi = Float::from_str_radix10(s, prec, Up);
        if lo.is_none() || hi.is_none() {
            return Err(DecimalError(format!("mpfr_set_str rejected {:?}", s)));
        }
        Ok(Interval::from_ends(prec, lo, hi))
    }

    /// The interval between the decimals `lo` and `hi` (both in the grammar of
    /// `from_decimal`): lo is read rounded Down and hi rounded Up. An error if
    /// lo > hi as exact decimals (compared exactly, before any rounding).
    pub fn from_decimal_bounds(lo: &str, hi: &str, prec: u32) -> Result<Interval, DecimalError> {
        let dl = parse_decimal(lo)?;
        let dh = parse_decimal(hi)?;
        if cmp_decimal(&dl, &dh) == Ordering::Greater {
            return Err(DecimalError(format!("lower bound {} exceeds upper bound {}", lo, hi)));
        }
        let l = Float::from_str_radix10(lo, prec, Down);
        let h = Float::from_str_radix10(hi, prec, Up);
        if l.is_none() || h.is_none() {
            return Err(DecimalError(format!("mpfr_set_str rejected {:?} or {:?}", lo, hi)));
        }
        Ok(Interval::from_ends(prec, l, h))
    }

    /// [pi rounded Down, pi rounded Up] (mpfr_const_pi).
    pub fn pi(prec: u32) -> Interval {
        Interval::make(prec, Float::pi(prec, Down), Float::pi(prec, Up))
    }

    /// [n! rounded Down, n! rounded Up] (mpfr_fac_ui); UNDEFINED for
    /// n > FACTORIAL_MAX.
    pub fn factorial(n: u64, prec: u32) -> Interval {
        if n > FACTORIAL_MAX {
            return Interval::undefined(prec);
        }
        Interval::from_ends(prec, Float::factorial(n, prec, Down), Float::factorial(n, prec, Up))
    }

    /// The point 0.
    pub fn zero(prec: u32) -> Interval {
        Interval::from_i64(0, prec)
    }

    /// The point 1.
    pub fn one(prec: u32) -> Interval {
        Interval::from_i64(1, prec)
    }

    /// Precision in bits.
    pub fn prec(&self) -> u32 {
        self.prec
    }

    /// (lo, hi), or None for UNDEFINED.
    pub fn endpoints(&self) -> Option<(&Float, &Float)> {
        self.ends.as_ref().map(|(l, h)| (l, h))
    }

    pub fn is_undefined(&self) -> bool {
        self.ends.is_none()
    }

    /// True iff the interval is defined (its endpoints are then finite by the
    /// invariant). False for UNDEFINED.
    pub fn is_finite(&self) -> bool {
        self.ends.is_some()
    }

    /// True iff defined and lo = hi.
    pub fn is_point(&self) -> bool {
        match &self.ends {
            Some((l, h)) => l.cmp_f(h) == Some(Ordering::Equal),
            None => false,
        }
    }

    /// "Might the value be 0?": lo <= 0 <= hi. This is a possibility test, not
    /// a definite comparison, so it is TRUE for UNDEFINED (an undefined value
    /// is not known to be nonzero), as in Arb.
    ///
    /// TRAP: a TRUE answer is never evidence of anything (not that 0 is in a
    /// range, not that a root exists): it is true for every wide enclosure
    /// and for UNDEFINED. Use it only NEGATED, `!x.contains_zero()`, which
    /// proves x != 0 and is false on UNDEFINED; or use `excludes_zero`, the
    /// same predicate under a positive name.
    pub fn contains_zero(&self) -> bool {
        match &self.ends {
            Some((l, h)) => !is_pos(l) && !is_neg(h),
            None => true,
        }
    }

    /// Definite: true iff defined and 0 is not in [lo, hi] (lo > 0 or
    /// hi < 0), which proves x != 0 for every x in the interval. FALSE on
    /// UNDEFINED, like every definite predicate. Equal to
    /// `!self.contains_zero()`.
    pub fn excludes_zero(&self) -> bool {
        match &self.ends {
            Some((l, h)) => is_pos(l) || is_neg(h),
            None => false, // excludes_zero
        }
    }

    /// Definite comparison: true iff both are defined and self.hi < other.lo,
    /// i.e. x < y for every x in self and y in other. Exact comparison of the
    /// two MPFR numbers, across precisions.
    pub fn lt(&self, other: &Interval) -> bool {
        match (&self.ends, &other.ends) {
            (Some((_, ah)), Some((bl, _))) => lt_f(ah, bl),
            _ => false,
        }
    }

    /// Definite comparison: true iff both are defined and self.lo > other.hi.
    pub fn gt(&self, other: &Interval) -> bool {
        other.lt(self)
    }

    /// Set inclusion: true iff both are defined and self.lo <= other.lo and
    /// other.hi <= self.hi. (Used by tests; false if either is UNDEFINED.)
    pub fn encloses(&self, other: &Interval) -> bool {
        match (&self.ends, &other.ends) {
            (Some((al, ah)), Some((bl, bh))) => le(al, bl) && le(bh, ah),
            _ => false,
        }
    }

    /// The lower endpoint as a point interval (exact).
    pub fn lower(&self) -> Interval {
        match &self.ends {
            Some((l, _)) => Interval::make(self.prec, l.clone(), l.clone()),
            None => Interval::undefined(self.prec),
        }
    }

    /// The upper endpoint as a point interval (exact).
    pub fn upper(&self) -> Interval {
        match &self.ends {
            Some((_, h)) => Interval::make(self.prec, h.clone(), h.clone()),
            None => Interval::undefined(self.prec),
        }
    }

    /// An enclosure of the exact midpoint (lo + hi) / 2, computed as
    /// (lower + upper) / 2 in this interval arithmetic. It is a point interval
    /// whenever (lo + hi) / 2 is representable at this precision (always,
    /// unless lo and hi differ wildly in magnitude).
    pub fn midpoint(&self) -> Interval {
        let two = Interval::from_i64(2, self.prec);
        &(&self.lower() + &self.upper()) / &two
    }

    /// Smallest interval containing both: [min(lo), max(hi)]. UNDEFINED if
    /// either is UNDEFINED. Endpoints are copied (exact, as the result
    /// precision is at least each operand's).
    pub fn hull(&self, other: &Interval) -> Interval {
        let p = self.prec.max(other.prec);
        match (&self.ends, &other.ends) {
            (Some((al, ah)), Some((bl, bh))) => Interval::from_ends(
                p,
                least(vec![al.round_to(p, Down), bl.round_to(p, Down)]),
                greatest(vec![ah.round_to(p, Up), bh.round_to(p, Up)]),
            ),
            _ => Interval::undefined(p),
        }
    }

    /// Interval maximum {max(x, y)}: [max(a.lo, b.lo), max(a.hi, b.hi)].
    /// Since x >= a.lo and y >= b.lo, max(x, y) >= max(a.lo, b.lo); since
    /// x <= a.hi and y <= b.hi, max(x, y) <= max(a.hi, b.hi). Exact copies.
    pub fn max(&self, other: &Interval) -> Interval {
        let p = self.prec.max(other.prec);
        match (&self.ends, &other.ends) {
            (Some((al, ah)), Some((bl, bh))) => Interval::from_ends(
                p,
                greatest(vec![al.round_to(p, Down), bl.round_to(p, Down)]),
                greatest(vec![ah.round_to(p, Up), bh.round_to(p, Up)]),
            ),
            _ => Interval::undefined(p),
        }
    }

    /// Interval minimum {min(x, y)}: [min(a.lo, b.lo), min(a.hi, b.hi)], by
    /// the mirror argument of `max`.
    pub fn min(&self, other: &Interval) -> Interval {
        let p = self.prec.max(other.prec);
        match (&self.ends, &other.ends) {
            (Some((al, ah)), Some((bl, bh))) => Interval::from_ends(
                p,
                least(vec![al.round_to(p, Down), bl.round_to(p, Down)]),
                least(vec![ah.round_to(p, Up), bh.round_to(p, Up)]),
            ),
            _ => Interval::undefined(p),
        }
    }

    /// "[lo,hi]" with `digits` significant decimal digits, lo printed rounded
    /// Down and hi printed rounded Up (mpfr_get_str), so the printed interval
    /// contains this one; "UNDEFINED" for UNDEFINED. Numbers print as
    /// "d.ddd...e+E" (zero as "0").
    pub fn to_decimal_string(&self, digits: usize) -> String {
        match &self.ends {
            Some((l, h)) => match (l.to_sci(digits, Down), h.to_sci(digits, Up)) {
                (Some(a), Some(b)) => format!("[{},{}]", a, b),
                _ => "UNDEFINED".to_string(),
            },
            None => "UNDEFINED".to_string(),
        }
    }
}

// ---------------------------------------------------------------------------
// Arithmetic.
// ---------------------------------------------------------------------------

impl Interval {
    /// f nondecreasing on the whole interval: [f(lo) Down, f(hi) Up].
    fn increasing(&self, f: Fn1) -> Interval {
        let p = self.prec;
        match &self.ends {
            Some((l, h)) => Interval::make(p, Float::apply1(f, l, p, Down), Float::apply1(f, h, p, Up)),
            None => Interval::undefined(p),
        }
    }

    /// f nonincreasing on the whole interval: [f(hi) Down, f(lo) Up].
    fn decreasing(&self, f: Fn1) -> Interval {
        let p = self.prec;
        match &self.ends {
            Some((l, h)) => Interval::make(p, Float::apply1(f, h, p, Down), Float::apply1(f, l, p, Up)),
            None => Interval::undefined(p),
        }
    }

    /// x + y is increasing in both: [a.lo + b.lo (Down), a.hi + b.hi (Up)].
    pub fn add(&self, other: &Interval) -> Interval {
        let p = self.prec.max(other.prec);
        match (&self.ends, &other.ends) {
            (Some((al, ah)), Some((bl, bh))) => Interval::make(
                p,
                Float::apply2(Fn2::Add, al, bl, p, Down),
                Float::apply2(Fn2::Add, ah, bh, p, Up),
            ),
            _ => Interval::undefined(p),
        }
    }

    /// x - y is increasing in x and decreasing in y:
    /// [a.lo - b.hi (Down), a.hi - b.lo (Up)].
    pub fn sub(&self, other: &Interval) -> Interval {
        let p = self.prec.max(other.prec);
        match (&self.ends, &other.ends) {
            (Some((al, ah)), Some((bl, bh))) => Interval::make(
                p,
                Float::apply2(Fn2::Sub, al, bh, p, Down),
                Float::apply2(Fn2::Sub, ah, bl, p, Up),
            ),
            _ => Interval::undefined(p),
        }
    }

    /// x * y is bilinear, so for fixed y it is monotone in x and for fixed x
    /// monotone in y; its extremes over the box are therefore attained at the
    /// four corners. lo = the least of the four corner products each rounded
    /// Down, hi = the greatest of the four corner products each rounded Up.
    /// (No sign-case table: all four products are computed both ways, which
    /// covers every sign pattern, zeros included.)
    pub fn mul(&self, other: &Interval) -> Interval {
        let p = self.prec.max(other.prec);
        match (&self.ends, &other.ends) {
            (Some((al, ah)), Some((bl, bh))) => {
                let corners = [(al, bl), (al, bh), (ah, bl), (ah, bh)];
                let downs = corners.iter().map(|(x, y)| Float::apply2(Fn2::Mul, x, y, p, Down)).collect();
                let ups = corners.iter().map(|(x, y)| Float::apply2(Fn2::Mul, x, y, p, Up)).collect();
                Interval::from_ends(p, least(downs), greatest(ups))
            }
            _ => Interval::undefined(p),
        }
    }

    /// x / y. UNDEFINED if the divisor contains 0 (b.lo <= 0 <= b.hi): the
    /// quotient is then undefined or unbounded on the box. Otherwise the
    /// divisor lies strictly on one side of 0, where x / y is monotone in x
    /// for fixed y (linear) and monotone in y for fixed x (x times the
    /// monotone 1/y), so the extremes are at the four corners: lo = least of
    /// the four corner quotients rounded Down, hi = greatest rounded Up.
    pub fn div(&self, other: &Interval) -> Interval {
        let p = self.prec.max(other.prec);
        if other.contains_zero() {
            return Interval::undefined(p);
        }
        match (&self.ends, &other.ends) {
            (Some((al, ah)), Some((bl, bh))) => {
                let corners = [(al, bl), (al, bh), (ah, bl), (ah, bh)];
                let downs = corners.iter().map(|(x, y)| Float::apply2(Fn2::Div, x, y, p, Down)).collect();
                let ups = corners.iter().map(|(x, y)| Float::apply2(Fn2::Div, x, y, p, Up)).collect();
                Interval::from_ends(p, least(downs), greatest(ups))
            }
            _ => Interval::undefined(p),
        }
    }

    /// -x is decreasing: [-hi (Down), -lo (Up)] (exact at equal precision).
    pub fn neg(&self) -> Interval {
        self.decreasing(Fn1::Neg)
    }

    /// |x|: if lo >= 0 the identity, [lo, hi]; if hi <= 0 it is -x,
    /// [-hi, -lo]; otherwise 0 is inside, the minimum is |0| = 0 and the
    /// maximum is max(-lo, hi) (|x| is decreasing left of 0, increasing right
    /// of 0). Negations are exact; they are still rounded outward.
    pub fn abs(&self) -> Interval {
        let p = self.prec;
        let (l, h) = match &self.ends {
            Some(e) => e,
            None => return Interval::undefined(p),
        };
        if !is_neg(l) {
            self.clone()
        } else if !is_pos(h) {
            self.neg()
        } else {
            Interval::from_ends(
                p,
                Some(Float::from_i64(0, p, Down)),
                greatest(vec![Float::apply1(Fn1::Neg, l, p, Up), h.round_to(p, Up)]),
            )
        }
    }

    /// x^2 (as `powi(2)`): never negative, so [-1, 2]^2 = [0, 4].
    pub fn sqr(&self) -> Interval {
        self.powi(2)
    }

    /// x^n for an integer n (mpfr_pow_si, correctly rounded).
    ///  * n = 0: [1, 1] for every x (including 0^0 = 1, the integer-power
    ///    convention).
    ///  * n > 0 odd: x^n is increasing on all of R: [lo^n Down, hi^n Up].
    ///  * n > 0 even: x^n = |x|^n, increasing in |x| >= 0. With
    ///    |x| in [m, M] (see `abs`): [m^n Down, M^n Up]. So an interval that
    ///    straddles 0 gets lower bound 0^n = 0.
    ///  * n < 0: UNDEFINED if x contains 0 (x^n is unbounded near 0).
    ///    Otherwise x lies on one side of 0.
    ///      n even: |x|^n is decreasing in |x| > 0: [M^n Down, m^n Up].
    ///      n odd: x^n is decreasing on (0, inf) and on (-inf, 0), so on the
    ///      interval: [hi^n Down, lo^n Up].
    pub fn powi(&self, n: i64) -> Interval {
        let p = self.prec;
        if self.is_undefined() {
            return Interval::undefined(p);
        }
        if n == 0 {
            return Interval::one(p);
        }
        let even = n % 2 == 0;
        if n < 0 && self.contains_zero() {
            return Interval::undefined(p);
        }
        // For even n work on |x| = [m, M] with 0 <= m; for odd n on x itself.
        let base = if even { self.abs() } else { self.clone() };
        let (l, h) = match &base.ends {
            Some(e) => e,
            None => return Interval::undefined(p),
        };
        if n > 0 {
            // increasing in the base (|x| >= 0 for even n; all of R for odd n)
            Interval::from_ends(p, Float::pow_si(l, n, p, Down), Float::pow_si(h, n, p, Up))
        } else {
            // decreasing in the base on the side of 0 where it lies
            Interval::from_ends(p, Float::pow_si(h, n, p, Down), Float::pow_si(l, n, p, Up))
        }
    }

    /// x^y for real y, base x >= 0 (mpfr_pow, correctly rounded).
    ///  * UNDEFINED if either is UNDEFINED or if x.lo < 0.
    ///  * y exactly the point 0: [1, 1] for every x >= 0 (0^0 = 1 only here).
    ///  * x.lo = 0 (x contains 0): defined only for definite y > 0 (y.lo > 0),
    ///    where 0^y = 0; otherwise UNDEFINED (0^y is infinite for y < 0, and at
    ///    (0, 0) the map is discontinuous).
    ///  * Remaining cases: x.lo > 0, or x.lo = 0 with y.lo > 0. On that box
    ///    f(x, y) = x^y is continuous and monotone in each variable separately:
    ///    for fixed y, x -> x^y is increasing (y > 0, including at x = 0),
    ///    constant (y = 0) or decreasing (y < 0, then x > 0); for fixed x,
    ///    y -> x^y = exp(y log x) is increasing (x > 1), constant (x = 1 or
    ///    x = 0) or decreasing (0 < x < 1). Hence its extremes are at the four
    ///    corners: lo = least corner value rounded Down, hi = greatest corner
    ///    value rounded Up.
    pub fn powr(&self, y: &Interval) -> Interval {
        let p = self.prec.max(y.prec);
        let ((xl, xh), (yl, yh)) = match (&self.ends, &y.ends) {
            (Some(a), Some(b)) => (a, b),
            _ => return Interval::undefined(p),
        };
        if is_neg(xl) {
            return Interval::undefined(p);
        }
        if yl.is_zero() && yh.is_zero() {
            return Interval::one(p);
        }
        if xl.is_zero() && !is_pos(yl) {
            return Interval::undefined(p);
        }
        let corners = [(xl, yl), (xl, yh), (xh, yl), (xh, yh)];
        let downs = corners.iter().map(|(a, b)| Float::apply2(Fn2::Pow, a, b, p, Down)).collect();
        let ups = corners.iter().map(|(a, b)| Float::apply2(Fn2::Pow, a, b, p, Up)).collect();
        Interval::from_ends(p, least(downs), greatest(ups))
    }

    /// sqrt is increasing on [0, inf): [sqrt(lo) Down, sqrt(hi) Up].
    /// UNDEFINED if lo < 0 (not real for part of the input).
    pub fn sqrt(&self) -> Interval {
        match &self.ends {
            Some((l, _)) if is_neg(l) => Interval::undefined(self.prec),
            _ => self.increasing(Fn1::Sqrt),
        }
    }

    /// exp is increasing: [exp(lo) Down, exp(hi) Up]. UNDEFINED on overflow.
    pub fn exp(&self) -> Interval {
        self.increasing(Fn1::Exp)
    }

    /// log is increasing on (0, inf): [log(lo) Down, log(hi) Up].
    /// UNDEFINED if lo <= 0.
    pub fn log(&self) -> Interval {
        match &self.ends {
            Some((l, _)) if !is_pos(l) => Interval::undefined(self.prec),
            _ => self.increasing(Fn1::Log),
        }
    }

    /// log(1 + x) is increasing on (-1, inf): [log1p(lo) Down, log1p(hi) Up].
    /// UNDEFINED if lo <= -1.
    pub fn log1p(&self) -> Interval {
        let minus_one = Float::from_i64(-1, 64, Down);
        match &self.ends {
            Some((l, _)) if le(l, &minus_one) => Interval::undefined(self.prec),
            _ => self.increasing(Fn1::Log1p),
        }
    }

    /// exp(x) - 1 is increasing: [expm1(lo) Down, expm1(hi) Up].
    pub fn expm1(&self) -> Interval {
        self.increasing(Fn1::Expm1)
    }

    /// sinh is increasing: [sinh(lo) Down, sinh(hi) Up].
    pub fn sinh(&self) -> Interval {
        self.increasing(Fn1::Sinh)
    }

    /// asinh is increasing: [asinh(lo) Down, asinh(hi) Up].
    pub fn asinh(&self) -> Interval {
        self.increasing(Fn1::Asinh)
    }

    /// atan is increasing on all of R (its derivative 1/(1+x^2) is
    /// positive), so its range on [lo, hi] is [atan(lo), atan(hi)]:
    /// [atan(lo) Down, atan(hi) Up] (mpfr_atan, correctly rounded). It is
    /// defined for every finite input and bounded by pi/2 in magnitude, so it
    /// cannot overflow; UNDEFINED only for an UNDEFINED input.
    pub fn atan(&self) -> Interval {
        self.increasing(Fn1::Atan)
    }

    /// cosh is decreasing on (-inf, 0] and increasing on [0, inf), with
    /// minimum cosh(0) = 1:
    ///  * lo >= 0: [cosh(lo) Down, cosh(hi) Up];
    ///  * hi <= 0: [cosh(hi) Down, cosh(lo) Up];
    ///  * lo < 0 < hi: [1, max(cosh(lo), cosh(hi)) Up] (the maximum of the
    ///    even function increasing in |x| is at the endpoint of larger |x|;
    ///    both endpoints are tried).
    pub fn cosh(&self) -> Interval {
        let p = self.prec;
        let (l, h) = match &self.ends {
            Some(e) => e,
            None => return Interval::undefined(p),
        };
        if !is_neg(l) {
            self.increasing(Fn1::Cosh)
        } else if !is_pos(h) {
            self.decreasing(Fn1::Cosh)
        } else {
            Interval::from_ends(
                p,
                Some(Float::from_i64(1, p, Down)),
                greatest(vec![Float::apply1(Fn1::Cosh, l, p, Up), Float::apply1(Fn1::Cosh, h, p, Up)]),
            )
        }
    }

    /// sin; see `trig`.
    pub fn sin(&self) -> Interval {
        self.trig(Trig::Sin)
    }

    /// cos; see `trig`.
    pub fn cos(&self) -> Interval {
        self.trig(Trig::Cos)
    }

    /// sin and cos. f = sin or cos is continuous, so its range on [lo, hi] is
    /// [min, max] where min and max are attained at lo, at hi, or at interior
    /// critical points. The critical points of both are among the m*pi/2,
    /// m an integer: sin has them at odd m (value +1 when m = 1 mod 4, -1 when
    /// m = 3 mod 4), cos at even m (+1 when m = 0 mod 4, -1 when m = 2 mod 4).
    ///
    ///  * A point interval: [f(lo) Down, f(lo) Up] (no extrema to locate).
    ///  * |lo| or |hi| > 2^TRIG_LOCATE_MAX_LOG2: [-1, 1] (always valid).
    ///  * Otherwise: the candidate range [m_min, m_max] from `trig_candidates`
    ///    contains every m with m*pi/2 in [lo, hi] (a superset). If it has 4
    ///    or more integers (in particular whenever the width may exceed
    ///    2 pi) it meets every residue mod 4 and the result is [-1, 1].
    ///    Otherwise the result is the hull of [f(lo) Down, f(lo) Up],
    ///    [f(hi) Down, f(hi) Up], and the value +1 or -1 of each critical
    ///    candidate. The hull of the values at a superset of the points where
    ///    min and max are attained contains [min, max].
    fn trig(&self, t: Trig) -> Interval {
        let p = self.prec;
        let (l, h) = match &self.ends {
            Some(e) => e,
            None => return Interval::undefined(p),
        };
        let f = match t {
            Trig::Sin => Fn1::Sin,
            Trig::Cos => Fn1::Cos,
        };
        if l.cmp_f(h) == Some(Ordering::Equal) {
            return Interval::make(p, Float::apply1(f, l, p, Down), Float::apply1(f, l, p, Up));
        }
        let full = Interval::make(p, Float::from_i64(-1, p, Down), Float::from_i64(1, p, Up));
        // 2^40 is a power of two, exact at any precision >= 1.
        let big = Float::from_u64(1u64 << TRIG_LOCATE_MAX_LOG2, 64, Down);
        let neg_big = Float::from_i64(-(1i64 << TRIG_LOCATE_MAX_LOG2), 64, Down);
        if lt_f(l, &neg_big) || lt_f(&big, h) {
            return full;
        }
        // Endpoint values, rounded outward.
        let mut res_lo = least(vec![Float::apply1(f, l, p, Down), Float::apply1(f, h, p, Down)]);
        let mut res_hi = greatest(vec![Float::apply1(f, l, p, Up), Float::apply1(f, h, p, Up)]);
        let (m_min, m_max) = match self.trig_candidates(TRIG_GUARD_BITS) {
            Some(c) => c,
            None => return full,
        };
        // |m| < 2^60 here, so the subtraction cannot overflow.
        if m_max - m_min >= 3 {
            return full;
        }
        let mut m = m_min;
        while m <= m_max {
            let r = m.rem_euclid(4);
            let (is_max, is_min) = match t {
                Trig::Sin => (r == 1, r == 3),
                Trig::Cos => (r == 0, r == 2),
            };
            if is_max {
                res_hi = Some(Float::from_i64(1, p, Up));
            }
            if is_min {
                res_lo = Some(Float::from_i64(-1, p, Down));
            }
            m += 1;
        }
        Interval::from_ends(p, res_lo, res_hi)
    }

    /// The critical points of sin and cos are the m*pi/2, m an integer, and
    /// m*pi/2 lies in [lo, hi] iff 2 lo/pi <= m <= 2 hi/pi. U_lo and U_hi are
    /// enclosures of 2 lo/pi and 2 hi/pi computed in this interval arithmetic
    /// with an ENCLOSURE of pi, at `guard` more bits than the interval. Every
    /// integer m with 2 lo/pi <= m <= 2 hi/pi then satisfies
    ///     m_min := ceil(U_lo.lo) <= m <= floor(U_hi.hi) =: m_max,
    /// so [m_min, m_max] contains every critical index in [lo, hi], at ANY
    /// `guard` (including 0): when a floor or ceiling cannot be decided
    /// because U is wide, the doubtful index is simply INCLUDED (a superset).
    /// The guard bits only make the superset tight. None if the interval is
    /// UNDEFINED or a bound does not fit i64.
    fn trig_candidates(&self, guard: u32) -> Option<(i64, i64)> {
        let wp = (self.prec + guard).min(MAX_PREC);
        let pi = Interval::pi(wp);
        let two = Interval::from_i64(2, wp);
        let u_lo = &(&two * &self.lower()) / &pi;
        let u_hi = &(&two * &self.upper()) / &pi;
        let m_min = match u_lo.endpoints() {
            Some((a, _)) => a.to_i64(Up), // ceil(U_lo.lo)
            None => None,
        };
        let m_max = match u_hi.endpoints() {
            Some((_, b)) => b.to_i64(Down), // floor(U_hi.hi)
            None => None,
        };
        Some((m_min?, m_max?))
    }

    /// log Gamma(x) (mpfr_lngamma, correctly rounded). Defined for:
    ///  * a point x > 0 (Gamma(x) > 0 there, so log Gamma(x) is real):
    ///    [lngamma(x) Down, lngamma(x) Up];
    ///  * an interval with lo >= 2: log Gamma is increasing on [2, inf)
    ///    (digamma(2) = 1 - gamma > 0 and digamma is increasing):
    ///    [lngamma(lo) Down, lngamma(hi) Up];
    ///  * an interval with 0 < lo < 2 on which the monotonicity is PROVED by
    ///    the sign of digamma = (log Gamma)'. Digamma is strictly increasing on
    ///    (0, inf) (its derivative, trigamma, is sum 1/(x+k)^2 > 0), so
    ///      if digamma(hi) rounded Up is <= 0, then digamma <= 0 on the whole
    ///      interval and log Gamma is nonincreasing there:
    ///      [lngamma(hi) Down, lngamma(lo) Up];
    ///      if digamma(lo) rounded Down is >= 0, then digamma >= 0 on the
    ///      whole interval and log Gamma is nondecreasing there:
    ///      [lngamma(lo) Down, lngamma(hi) Up].
    ///    (This covers, e.g., a one-ulp interval read from a decimal such as
    ///    "1.214" that is not representable.)
    ///  * any other interval with lo > 0 (it may contain the minimum point
    ///    x0 = 1.4616... of log Gamma): by CONVEXITY. log Gamma is convex on
    ///    (0, inf), since (log Gamma)'' = trigamma = sum_k 1/(x+k)^2 > 0. So
    ///      the maximum on [lo, hi] is at an endpoint:
    ///        hi_bound = max(lngamma(lo) Up, lngamma(hi) Up);
    ///      every tangent line lies below the graph: for a in {lo, hi} and
    ///      every x > 0, lngamma(x) >= lngamma(a) + digamma(a) (x - a).
    ///      Each right-hand side is evaluated for x in [lo, hi] in this
    ///      interval arithmetic, from the correctly rounded point enclosures
    ///      [f(a) Down, f(a) Up] of lngamma(a) and digamma(a), with x - a
    ///      enclosed by [lo, hi] - [a, a]; the lower endpoint of each result
    ///      is a lower bound of lngamma on [lo, hi], and the larger of the
    ///      two is taken. (Near x0 the slope digamma(a) is tiny, so a short
    ///      interval gets a nearly tight bound.)
    /// UNDEFINED: lo <= 0 (poles, Gamma < 0), or an MPFR overflow.
    pub fn lgamma(&self) -> Interval {
        let p = self.prec;
        let (l, h) = match &self.ends {
            Some(e) => e,
            None => return Interval::undefined(p),
        };
        if !is_pos(l) {
            return Interval::undefined(p);
        }
        if self.is_point() {
            return self.increasing(Fn1::Lngamma);
        }
        let two = Float::from_i64(2, 64, Down);
        if le(&two, l) {
            return self.increasing(Fn1::Lngamma);
        }
        let dh = Float::apply1(Fn1::Digamma, h, p, Up);
        if dh.is_finite() && !is_pos(&dh) {
            return self.decreasing(Fn1::Lngamma);
        }
        let dl = Float::apply1(Fn1::Digamma, l, p, Down);
        if dl.is_finite() && !is_neg(&dl) {
            return self.increasing(Fn1::Lngamma);
        }
        // Convex case (see above).
        let at = |x: &Float, f: Fn1| Interval::make(p, Float::apply1(f, x, p, Down), Float::apply1(f, x, p, Up));
        let dx_lo = self - &self.lower(); // x - lo, in [0, w]
        let dx_hi = self - &self.upper(); // x - hi, in [-w, 0]
        let t_lo = &at(l, Fn1::Lngamma) + &(&at(l, Fn1::Digamma) * &dx_lo);
        let t_hi = &at(h, Fn1::Lngamma) + &(&at(h, Fn1::Digamma) * &dx_hi);
        let mut lows: Vec<Float> = Vec::new();
        for t in [&t_lo, &t_hi] {
            if let Some((a, _)) = t.endpoints() {
                lows.push(a.clone());
            }
        }
        Interval::from_ends(
            p,
            greatest(lows),
            greatest(vec![Float::apply1(Fn1::Lngamma, l, p, Up), Float::apply1(Fn1::Lngamma, h, p, Up)]),
        )
    }
}

// ---------------------------------------------------------------------------
// Operators, Display, Debug.
// ---------------------------------------------------------------------------

macro_rules! binop {
    ($tr:ident, $m:ident) => {
        impl ops::$tr<&Interval> for &Interval {
            type Output = Interval;
            fn $m(self, rhs: &Interval) -> Interval {
                Interval::$m(self, rhs)
            }
        }
        impl ops::$tr<Interval> for Interval {
            type Output = Interval;
            fn $m(self, rhs: Interval) -> Interval {
                Interval::$m(&self, &rhs)
            }
        }
        impl ops::$tr<&Interval> for Interval {
            type Output = Interval;
            fn $m(self, rhs: &Interval) -> Interval {
                Interval::$m(&self, rhs)
            }
        }
        impl ops::$tr<Interval> for &Interval {
            type Output = Interval;
            fn $m(self, rhs: Interval) -> Interval {
                Interval::$m(self, &rhs)
            }
        }
    };
}

binop!(Add, add);
binop!(Sub, sub);
binop!(Mul, mul);
binop!(Div, div);

impl ops::Neg for &Interval {
    type Output = Interval;
    fn neg(self) -> Interval {
        Interval::neg(self)
    }
}

impl ops::Neg for Interval {
    type Output = Interval;
    fn neg(self) -> Interval {
        Interval::neg(&self)
    }
}

impl fmt::Display for Interval {
    /// Outward-rounded, with about as many digits as the precision carries
    /// plus 3.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let digits = (self.prec as usize) * 30103 / 100000 + 3;
        f.write_str(&self.to_decimal_string(digits))
    }
}

impl fmt::Debug for Interval {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Interval(prec={}, {})", self.prec, self)
    }
}

// ---------------------------------------------------------------------------
// Tests.
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    const P: u32 = DEFAULT_PREC;

    fn d(s: &str) -> Interval {
        Interval::from_decimal(s, P).unwrap()
    }

    fn b(lo: &str, hi: &str) -> Interval {
        Interval::from_decimal_bounds(lo, hi, P).unwrap()
    }

    fn i(n: i64) -> Interval {
        Interval::from_i64(n, P)
    }

    /// Exactly the same endpoints.
    fn same(x: &Interval, y: &Interval) -> bool {
        match (x.endpoints(), y.endpoints()) {
            (Some((a, b)), Some((c, e))) => {
                a.cmp_f(c) == Some(Ordering::Equal) && b.cmp_f(e) == Some(Ordering::Equal)
            }
            _ => false,
        }
    }

    /// lo < hi strictly (an inexact result was rounded outward).
    fn wide(x: &Interval) -> bool {
        x.lower().lt(&x.upper())
    }

    /// Both definite comparisons fail both ways.
    fn incomparable(x: &Interval, y: &Interval) -> bool {
        !x.lt(y) && !x.gt(y) && !y.lt(x) && !y.gt(x)
    }

    // ---- decimal parsing ----

    #[test]
    fn decimal_grammar() {
        for s in [".999", "12.01", "-.19468", "1e-75", "5.", "+3", "0", "-0", "1E+5", "007.500e-003"] {
            assert!(Interval::from_decimal(s, P).is_ok(), "{}", s);
        }
        for s in [
            "", ".", "-", "+", "e5", "1e", "1e+", " 3", "3 ", "inf", "-inf", "nan", "@inf@", "0x10", "1.2.3",
            "1e1234567890", "1,5", "--1", "1e5.5", "\u{0}",
        ] {
            assert!(Interval::from_decimal(s, P).is_err(), "{:?}", s);
        }
    }

    #[test]
    fn decimal_exact_compare() {
        let c = |a: &str, b: &str| cmp_decimal(&parse_decimal(a).unwrap(), &parse_decimal(b).unwrap());
        assert_eq!(c("1", "1.000"), Ordering::Equal);
        assert_eq!(c("0.12", "0.123"), Ordering::Less);
        assert_eq!(c("-0.12", "-0.123"), Ordering::Greater);
        assert_eq!(c("1e-75", "0"), Ordering::Greater);
        assert_eq!(c("-0", "0"), Ordering::Equal);
        assert_eq!(c("99", "1e2"), Ordering::Less);
        assert_eq!(c(".1", "0.0999999999999999999999999999999999999999999999"), Ordering::Greater);
        assert_eq!(c("-5", "3"), Ordering::Less);
        assert_eq!(c("12.01", "1201e-2"), Ordering::Equal);
    }

    #[test]
    fn decimal_construction() {
        // dyadic: a point
        assert!(d("0.5").is_point());
        assert!(d("-12.25").is_point());
        // not dyadic: outward, so strictly wider, and containing the value
        for s in [".999", "12.01", "-.19468", "1e-75", "0.1"] {
            let x = d(s);
            assert!(wide(&x), "{}", s);
            // the same decimal at much higher precision lies inside
            let y = Interval::from_decimal(s, 1000).unwrap();
            assert!(x.encloses(&y), "{}", s);
        }
        // bounds: lo down, hi up
        let x = b("0.1", "0.2");
        assert!(x.encloses(&Interval::from_decimal("0.1", 1000).unwrap()));
        assert!(x.encloses(&Interval::from_decimal("0.2", 1000).unwrap()));
        // crossing bounds are rejected, also when they differ below one ulp
        assert!(Interval::from_decimal_bounds("2", "1", P).is_err());
        assert!(Interval::from_decimal_bounds(
            "0.10000000000000000000000000000000000000000000000000001",
            "0.1",
            P
        )
        .is_err());
        assert!(Interval::from_decimal_bounds("1", "1", P).unwrap().is_point());
        // beyond the exponent range: UNDEFINED, not an error and not a guess
        let huge = Interval::from_decimal("1e999999999", P).unwrap();
        assert!(huge.is_undefined());
    }

    #[test]
    fn integer_and_ratio_construction() {
        assert!(i(3).is_point());
        assert!(Interval::from_i64(i64::MIN, 64).is_point());
        assert!(Interval::from_u64(u64::MAX, 64).is_point());
        // 7 at 2 bits is [6, 8]
        let x = Interval::from_i64(7, 2);
        assert!(same(&x, &b("6", "8")));
        assert!(x.encloses(&Interval::from_i64(7, 64)));
        let third = Interval::from_ratio(1, 3, P);
        assert!(wide(&third));
        assert!(third.encloses(&Interval::from_ratio(1, 3, 2000)));
        assert!(Interval::from_ratio(-3, 4, P).is_point());
        assert!(Interval::from_ratio(1, 0, P).is_undefined());
    }

    // ---- arithmetic ----

    #[test]
    fn add_sub() {
        let third = Interval::from_ratio(1, 3, P);
        let two_thirds = Interval::from_ratio(2, 3, P);
        let s = &third + &two_thirds;
        assert!(s.encloses(&i(1)) && wide(&s));
        assert!(same(&(&i(2) + &i(3)), &i(5)));
        let x = b("1", "2");
        let z = &x - &x; // dependency: [1-2, 2-1]
        assert!(same(&z, &b("-1", "1")));
        assert!(same(&(&b("1", "2") - &b("10", "20")), &b("-19", "-8")));
    }

    #[test]
    fn mul_sign_cases() {
        let third = Interval::from_ratio(1, 3, P);
        let y = &third * &i(3);
        assert!(y.encloses(&i(1)) && wide(&y));
        assert!(same(&(&b("-2", "3") * &b("-5", "7")), &b("-15", "21")));
        assert!(same(&(&b("1", "2") * &b("-3", "-1")), &b("-6", "-1")));
        assert!(same(&(&b("-2", "-1") * &b("-3", "-1")), &b("1", "6")));
        assert!(same(&(&b("-2", "-1") * &b("-3", "4")), &b("-8", "6")));
        assert!(same(&(&b("0", "0") * &b("-3", "4")), &b("0", "0")));
        assert!(same(&(&b("0", "2") * &b("3", "4")), &b("0", "8")));
    }

    #[test]
    fn div_cases() {
        let q = &i(1) / &i(3);
        assert!(wide(&q) && q.encloses(&Interval::from_ratio(1, 3, 4000)));
        assert!(same(&(&b("1", "2") / &b("-4", "-2")), &b("-1", "-0.25")));
        assert!(same(&(&b("-1", "2") / &b("2", "4")), &b("-0.5", "1")));
        assert!(same(&(&b("-8", "-2") / &b("-4", "-2")), &b("0.5", "4")));
        assert!((&i(1) / &b("-1", "1")).is_undefined());
        assert!((&i(1) / &b("0", "1")).is_undefined());
        assert!((&i(1) / &b("-1", "0")).is_undefined());
        assert!((&i(0) / &i(0)).is_undefined());
        let back = &(&i(1) / &i(3)) * &i(3);
        assert!(back.encloses(&i(1)));
    }

    #[test]
    fn neg_abs() {
        assert!(same(&(-&b("1", "2")), &b("-2", "-1")));
        assert!(same(&b("-3", "2").abs(), &b("0", "3")));
        assert!(same(&b("-2", "3").abs(), &b("0", "3")));
        assert!(same(&b("-3", "-2").abs(), &b("2", "3")));
        assert!(same(&b("2", "3").abs(), &b("2", "3")));
        assert!(same(&b("0", "0").abs(), &b("0", "0")));
    }

    #[test]
    fn integer_powers() {
        assert!(same(&b("-1", "2").sqr(), &b("0", "4")));
        assert!(same(&b("-3", "-2").sqr(), &b("4", "9")));
        assert!(same(&b("-2", "3").powi(3), &b("-8", "27")));
        assert!(same(&b("-2", "3").powi(2), &b("0", "9")));
        assert!(same(&b("-3", "2").powi(4), &b("0", "81")));
        assert!(same(&b("-3", "-2").powi(3), &b("-27", "-8")));
        assert!(same(&b("2", "4").powi(-1), &b("0.25", "0.5")));
        assert!(same(&b("-4", "-2").powi(-1), &b("-0.5", "-0.25")));
        assert!(same(&b("-2", "-1").powi(-2), &b("0.25", "1")));
        assert!(same(&b("1", "2").powi(-2), &b("0.25", "1")));
        assert!(b("-1", "1").powi(-1).is_undefined());
        assert!(b("0", "1").powi(-2).is_undefined());
        assert!(same(&b("-1", "1").powi(0), &i(1)));
        assert!(same(&i(0).powi(0), &i(1)));
        let t = Interval::from_ratio(1, 3, P).powi(-1);
        assert!(t.encloses(&i(3)));
        let big = i(3).powi(200);
        assert!(wide(&big) && big.encloses(&Interval::from_i64(3, 400).powi(200)));
    }

    #[test]
    fn real_powers() {
        let half = d("0.5");
        assert!(same(&i(4).powr(&half), &i(2)));
        assert!(same(&b("0", "4").powr(&half), &b("0", "2")));
        assert!(same(&b("0", "0").powr(&b("1", "2")), &b("0", "0")));
        assert!(same(&b("0", "1").powr(&i(0)), &i(1)));
        assert!(same(&i(0).powr(&i(0)), &i(1)));
        assert!(b("0", "1").powr(&b("0", "1")).is_undefined());
        assert!(b("0", "1").powr(&b("-1", "1")).is_undefined());
        assert!(b("0", "1").powr(&i(-1)).is_undefined());
        assert!(b("-1", "1").powr(&i(2)).is_undefined());
        assert!(d("-0.5").powr(&half).is_undefined());
        assert!(same(&b("2", "4").powr(&b("-1", "1")), &b("0.25", "4")));
        assert!(same(&b("0.25", "4").powr(&b("-0.5", "0.5")), &b("0.5", "2")));
        let c = i(2).powr(&Interval::from_ratio(1, 3, P));
        assert!(wide(&c) && c.powi(3).encloses(&i(2)));
        assert!(i(10).powr(&d("-75")).encloses(&Interval::from_decimal("1e-75", 2000).unwrap()));
    }

    #[test]
    fn sqrt_domain() {
        assert!(same(&i(4).sqrt(), &i(2)));
        let r = i(2).sqrt();
        assert!(wide(&r) && r.sqr().encloses(&i(2)));
        assert!(same(&b("0", "4").sqrt(), &b("0", "2")));
        assert!(b("-1", "4").sqrt().is_undefined());
        assert!(d("-1e-75").sqrt().is_undefined());
    }

    #[test]
    fn exp_log_family() {
        assert!(same(&i(0).exp(), &i(1)));
        let e = i(1).exp();
        assert!(wide(&e));
        let e_dec = b("2.71828182845904523536028747135266249775", "2.71828182845904523536028747135266249776");
        assert!(incomparable(&e, &e_dec));
        assert!(e.log().encloses(&i(1)));
        assert!(same(&i(1).log(), &i(0)));
        assert!(i(2).exp().log().encloses(&i(2)));
        assert!(b("0", "1").log().is_undefined());
        assert!(b("-1", "1").log().is_undefined());
        assert!(i(0).log().is_undefined());
        assert!(same(&i(0).log1p(), &i(0)));
        assert!(same(&i(0).expm1(), &i(0)));
        let x = d("1e-30");
        let y = x.expm1();
        assert!(wide(&y) && y.log1p().encloses(&x));
        assert!(b("-1", "0").log1p().is_undefined());
        assert!(d("-1.5").log1p().is_undefined());
        assert!(d("-0.999").log1p().is_finite());
        // overflow to Inf becomes UNDEFINED
        assert!(d("1e12").exp().is_undefined());
    }

    #[test]
    fn sin_cos() {
        let pi = Interval::pi(P);
        assert!(wide(&pi));
        let s = pi.sin();
        assert!(s.contains_zero() && wide(&s));
        let half_pi = &pi / &i(2);
        let s1 = half_pi.sin();
        assert!(s1.encloses(&i(1)));
        assert!(pi.cos().encloses(&i(-1)));
        assert!(same(&i(0).cos(), &i(1)));
        assert!(same(&i(0).sin(), &i(0)));
        // [1, 2] contains pi/2: the maximum 1 is exact
        let r = b("1", "2").sin();
        assert!(r.upper().encloses(&i(1)) && r.lower().lt(&i(1)));
        // [-1, 1] contains 0: cos max is exactly 1, min is cos(1) rounded down
        let c = b("-1", "1").cos();
        assert!(c.upper().encloses(&i(1)));
        assert!(same(&c.lower(), &i(1).cos().lower()));
        // [3, 3.5] contains pi: cos min is exactly -1
        let c2 = b("3", "3.5").cos();
        assert!(c2.lower().encloses(&i(-1)) && c2.lt(&i(0)));
        // [0, 4]: max 1 at pi/2, min sin(4)
        let s4 = b("0", "4").sin();
        assert!(s4.upper().encloses(&i(1)) && same(&s4.lower(), &i(4).sin().lower()));
        // width above 2 pi: [-1, 1]
        assert!(same(&b("0", "7").sin(), &b("-1", "1")));
        assert!(same(&b("-100", "100").cos(), &b("-1", "1")));
        // monotone piece without extrema: [0.1, 0.2]
        let m = b("0.1", "0.2").sin();
        assert!(m.gt(&i(0)) && m.lt(&d("0.2")));
        // identity check
        let x = d("0.7");
        let one = &x.sin().sqr() + &x.cos().sqr();
        assert!(one.encloses(&i(1)) && wide(&one));
        // large arguments: a point is still evaluated; an interval gets [-1, 1]
        let big = d("1e20");
        assert!(big.sin().is_finite() && wide(&big.sin()) && big.sin().lt(&i(1)));
        assert!(same(&b("1e20", "1.0000000001e20").sin(), &b("-1", "1")));
    }

    #[test]
    fn hyperbolic() {
        assert!(same(&i(0).sinh(), &i(0)));
        assert!(same(&i(0).cosh(), &i(1)));
        assert!(same(&i(0).asinh(), &i(0)));
        let x = d("0.3");
        assert!(x.sinh().asinh().encloses(&x));
        let c = b("-1", "2").cosh();
        assert!(c.lower().encloses(&i(1)) && same(&c.upper(), &i(2).cosh().upper()));
        let c2 = b("-3", "-1").cosh();
        assert!(same(&c2.lower(), &i(-1).cosh().lower()) && same(&c2.upper(), &i(-3).cosh().upper()));
        let c3 = b("1", "3").cosh();
        assert!(same(&c3.lower(), &i(1).cosh().lower()) && same(&c3.upper(), &i(3).cosh().upper()));
        // cosh^2 - sinh^2 = 1
        let one = &x.cosh().sqr() - &x.sinh().sqr();
        assert!(one.encloses(&i(1)));
    }

    #[test]
    fn atan_cases() {
        // atan(0) = 0 exactly
        assert!(same(&i(0).atan(), &i(0)));
        // atan(1) = pi/4: inexact, so strictly wider than a point, and it
        // contains a 1000-bit enclosure of pi/4
        let q = i(1).atan();
        let pi4 = &Interval::pi(1000) / &Interval::from_i64(4, 1000);
        assert!(wide(&q) && q.encloses(&pi4), "{}", q);
        // atan(sqrt 3) = pi/3, atan(1/sqrt 3) = pi/6 (enclosures in, truth from pi)
        let s3 = i(3).sqrt();
        let pi3 = &Interval::pi(1000) / &Interval::from_i64(3, 1000);
        let pi6 = &Interval::pi(1000) / &Interval::from_i64(6, 1000);
        assert!(s3.atan().encloses(&pi3) && (&i(1) / &s3).atan().encloses(&pi6));
        // odd function, and tan(atan(x)) = x through sin/cos
        let x = d("0.7");
        assert!(same(&(-&x).atan(), &-&x.atan()));
        let t = x.atan();
        assert!((&t.sin() / &t.cos()).encloses(&x));
        // monotone: an interval maps to [atan(lo) Down, atan(hi) Up]
        let r = b("-1", "2").atan();
        assert!(same(&r.lower(), &i(-1).atan().lower()) && same(&r.upper(), &i(2).atan().upper()));
        assert!(r.contains_zero() && r.lt(&d("1.1072")) && r.gt(&d("-0.7854")), "{}", r);
        // bounded by pi/2, so it never overflows. For x >= 1e300 the value
        // pi/2 - 1/x + ... is within 1e-300 of pi/2, far below one ulp, so
        // the result is exactly [RD(pi/2), RU(pi/2)] = pi(P)/2 (halving is
        // exact); likewise -pi/2 for x <= -1e300. Also near the top of the
        // exponent range.
        let half_pi = &Interval::pi(P) / &i(2);
        for s in ["1e300", "1e100000000"] {
            let a = d(s).atan();
            assert!(same(&a, &half_pi), "{} {}", s, a);
            assert!(same(&d(&format!("-{}", s)).atan(), &-&half_pi), "-{}", s);
        }
        // tiny arguments: atan(x) = x - x^3/3 + ..., and x^3/3 is far below
        // one ulp of x = 1e-30. The input is [RD(1e-30), RU(1e-30)]; its
        // image is [atan(RD) rounded Down, atan(RU) rounded Up]. atan(RD) is
        // strictly below the representable RD, so rounding Down gives the
        // next number below RD; atan(RU) is strictly below RU and above the
        // number before it, so rounding Up gives RU itself.
        let tiny = d("1e-30");
        let at = tiny.atan();
        assert!(same(&at.upper(), &tiny.upper()) && at.lower().lt(&tiny.lower()), "{} vs {}", at, tiny);
    }

    /// Directed rounding of atan: for point inputs at several precisions the
    /// two endpoints must be EXACTLY the downward and upward roundings, to
    /// the working precision, of the true value. The true value comes from a
    /// 2000-bit enclosure of atan at the same point; its lower end rounded
    /// Down and its upper end rounded Up give those two numbers unless a
    /// p-bit number lies within 2^-2000 of the value (that would make the
    /// test fail, not pass). The arctangent of a nonzero rational is
    /// irrational, so every nonzero case must also be strictly wide. A lower
    /// end rounded Up, an upper end rounded Down, or swapped endpoints fail.
    #[test]
    fn atan_directed_rounding_exact() {
        let hp = 2000;
        let mut checked = 0;
        let mut g = Lcg(5151);
        let mut inputs: Vec<String> = [
            "0.1", "1", "3", "-0.5", "1e-30", "1e30", "-7.25", "123456.789", "0.9999999", "-1e-300", "2.5e15",
        ]
        .iter()
        .map(|s| s.to_string())
        .collect();
        for _ in 0..60 {
            let e = g.range(-60, 60);
            let m = g.range(1, 999_999_999);
            let sign = if g.next() % 2 == 0 { "" } else { "-" };
            inputs.push(format!("{}{}e{}", sign, m, e));
        }
        for p in [2u32, 24, 53, 64, 113, 128, 256] {
            for s in &inputs {
                let x = Interval::from_decimal(s, p).unwrap().lower(); // a p-bit point
                assert!(x.is_point() && x.prec() == p);
                let r = x.atan();
                let xh = &x + &Interval::zero(hp); // the same point, exactly, at hp bits
                assert!(xh.is_point());
                let h = xh.atan();
                let (hl, hh) = h.endpoints().unwrap();
                let (rl, rh) = r.endpoints().unwrap();
                let want_lo = hl.round_to(p, Down);
                let want_hi = hh.round_to(p, Up);
                assert_eq!(rl.cmp_f(&want_lo), Some(Ordering::Equal), "lo of atan({}) at {} bits: {}", s, p, r);
                assert_eq!(rh.cmp_f(&want_hi), Some(Ordering::Equal), "hi of atan({}) at {} bits: {}", s, p, r);
                assert!(r.encloses(&h) && wide(&r), "atan({}) at {} bits: {}", s, p, r);
                checked += 1;
            }
        }
        assert!(checked >= 7 * 71, "{}", checked);
    }

    #[test]
    fn lgamma_cases() {
        // lgamma(5) = log 24
        let g = i(5).lgamma();
        assert!(wide(&g) && incomparable(&g, &i(24).log()));
        // lgamma([2, 3]) = [0, log 2], with lgamma(2) = 0 exactly
        let r = b("2", "3").lgamma();
        assert!(r.lower().encloses(&i(0)) && r.upper().encloses(&i(2).log().upper()));
        // point 1/2: log sqrt(pi)
        let h = d("0.5").lgamma();
        assert!(incomparable(&h, &Interval::pi(P).sqrt().log()));
        assert!(same(&i(1).lgamma(), &i(0)));
        // straddles the minimum x0 = 1.4616...: defined by convexity (see
        // lgamma_convex_branch for containment checks)
        assert!(b("1", "3").lgamma().is_finite());
        assert!(b("1.4", "1.5").lgamma().is_finite());
        // proved monotone pieces below 2, via the sign of digamma
        let dec = b("0.25", "1").lgamma(); // decreasing: [lgamma(1), lgamma(0.25)] = [0, ...]
        assert!(dec.lower().encloses(&i(0)) && same(&dec.upper(), &d("0.25").lgamma().upper()));
        let inc = b("1.5", "2.5").lgamma(); // increasing
        assert!(same(&inc.lower(), &d("1.5").lgamma().lower()) && same(&inc.upper(), &d("2.5").lgamma().upper()));
        // a non-representable decimal below 2 is a one-ulp interval, now defined
        let x = d("1.214");
        assert!(!x.is_point() && x.lgamma().is_finite() && wide(&x.lgamma()));
        assert!(b("0", "1").lgamma().is_undefined());
        assert!(b("-0.5", "0.5").lgamma().is_undefined());
        assert!(i(0).lgamma().is_undefined());
        assert!(i(-1).lgamma().is_undefined());
        assert!(d("-0.5").lgamma().is_undefined());
        // lgamma(n + 1) = log n!
        let f = Interval::factorial(30, P).log();
        assert!(incomparable(&f, &i(31).lgamma()));
    }

    #[test]
    fn factorial_and_pi() {
        assert!(same(&Interval::factorial(5, P), &i(120)));
        assert!(same(&Interval::factorial(0, P), &i(1)));
        let exact30 = Interval::from_decimal("265252859812191058636308480000000", 200).unwrap();
        assert!(exact30.is_point());
        assert!(same(&Interval::factorial(30, 200), &exact30));
        let low = Interval::factorial(30, 24);
        assert!(wide(&low) && low.encloses(&exact30));
        assert!(Interval::factorial(FACTORIAL_MAX + 1, P).is_undefined());
        let p128 = Interval::pi(128);
        let p300 = Interval::pi(300);
        assert!(p128.encloses(&p300) && wide(&p128));
        let pi_dec = b(
            "3.14159265358979323846264338327950288419716939937510",
            "3.14159265358979323846264338327950288419716939937511",
        );
        assert!(incomparable(&p128, &pi_dec));
    }

    #[test]
    fn max_min_hull_lower_upper_mid() {
        let x = b("1", "3");
        let y = b("2", "2.5");
        assert!(same(&x.max(&y), &b("2", "3")));
        assert!(same(&x.min(&y), &b("1", "2.5")));
        assert!(same(&b("1", "2").hull(&b("5", "6")), &b("1", "6")));
        assert!(same(&x.lower(), &i(1)) && same(&x.upper(), &i(3)));
        assert!(same(&x.midpoint(), &i(2)));
        assert!(same(&b("1", "2").midpoint(), &d("1.5")));
        let t = Interval::from_ratio(1, 3, P);
        let m = t.midpoint();
        assert!(t.encloses(&m));
        // mixed precision: result at the larger precision
        let lo = Interval::from_ratio(1, 3, 64);
        let hi = Interval::from_ratio(1, 3, 200);
        assert_eq!((&lo + &hi).prec(), 200);
        assert_eq!(lo.max(&hi).prec(), 200);
        assert_eq!(lo.hull(&hi).prec(), 200);
        assert!(lo.hull(&hi).encloses(&lo));
    }

    #[test]
    fn comparisons() {
        assert!(i(1).lt(&i(2)) && i(2).gt(&i(1)));
        assert!(!i(1).lt(&i(1)) && !i(1).gt(&i(1)));
        // touching at one endpoint: not definite either way
        assert!(incomparable(&b("1", "2"), &b("2", "3")));
        // overlapping
        assert!(incomparable(&b("1", "3"), &b("2", "4")));
        assert!(incomparable(&b("1", "4"), &b("2", "3")));
        assert!(b("1", "2").lt(&b("2.5", "3")));
        assert!(b("-2", "-1").lt(&i(0)));
        // 1/3 at 64 bits vs at 128 bits overlap
        assert!(incomparable(&Interval::from_ratio(1, 3, 64), &Interval::from_ratio(1, 3, 128)));
    }

    #[test]
    fn undefined_everywhere() {
        let u = Interval::undefined(P);
        let x = i(1);
        assert!(!u.is_finite() && u.is_undefined() && !u.is_point());
        assert!(u.contains_zero());
        assert!(incomparable(&u, &x) && incomparable(&u, &u));
        assert!(!u.encloses(&u) && !x.encloses(&u) && !u.encloses(&x));
        assert_eq!(u.to_decimal_string(50), "UNDEFINED");
        for r in [
            &u + &x,
            &x + &u,
            &u - &x,
            &u * &x,
            &x * &u,
            &u / &x,
            &x / &u,
            -&u,
            u.abs(),
            u.sqr(),
            u.powi(0),
            u.powi(3),
            u.powr(&x),
            x.powr(&u),
            u.sqrt(),
            u.exp(),
            u.log(),
            u.log1p(),
            u.expm1(),
            u.sin(),
            u.cos(),
            u.sinh(),
            u.cosh(),
            u.asinh(),
            u.atan(),
            u.lgamma(),
            u.max(&x),
            x.min(&u),
            u.hull(&x),
            x.hull(&u),
            u.lower(),
            u.upper(),
            u.midpoint(),
        ] {
            assert!(r.is_undefined());
        }
    }

    #[test]
    fn printing_outward() {
        let t = Interval::from_ratio(1, 3, P);
        let s = t.to_decimal_string(50);
        assert!(s.starts_with("[3.33333333333333333333333333333"), "{}", s);
        let inner = &s[1..s.len() - 1];
        let (lo_s, hi_s) = inner.split_once(',').unwrap();
        assert!(lo_s.ends_with("e-1") && hi_s.ends_with("e-1"));
        // the printed bounds, read back, enclose the interval
        let printed = Interval::from_decimal_bounds(lo_s, hi_s, 2000).unwrap();
        assert!(printed.encloses(&t));
        // with few digits the printed interval is strictly wider
        assert_eq!(t.to_decimal_string(4), "[3.333e-1,3.334e-1]");
        assert_eq!(b("-1", "-0.25").to_decimal_string(3), "[-1.00e+0,-2.50e-1]");
        assert_eq!(b("0", "2").to_decimal_string(3), "[0,2.00e+0]");
        assert_eq!(Interval::pi(P).to_decimal_string(5), "[3.1415e+0,3.1416e+0]");
        let n = Interval::from_ratio(-1, 3, P).to_decimal_string(4);
        assert_eq!(n, "[-3.334e-1,-3.333e-1]");
        assert_eq!(format!("{}", i(5)).len() > 3, true);
    }

    // ---- randomized range containment ----
    //
    // For a function F and input box X, sample exact points x of X (dyadic,
    // so representable at both precisions), evaluate F at the point at 256
    // bits, and check that the result lies inside F(X) computed at 53 bits.
    // The point path is a single correctly rounded MPFR call, independent of
    // the range logic under test (sign cases, monotonicity, extrema). Since
    // F(X)'s endpoints are 53-bit numbers, hence 256-bit numbers, a sound
    // F(X) must contain the tightest 256-bit enclosure of F(x).

    struct Lcg(u64);

    impl Lcg {
        fn next(&mut self) -> u64 {
            self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            self.0 >> 33
        }
        fn range(&mut self, lo: i64, hi: i64) -> i64 {
            lo + (self.next() % ((hi - lo + 1) as u64)) as i64
        }
    }

    const LP: u32 = 53;
    const HP: u32 = 256;
    const SAMPLES: i64 = 16;

    /// Interval [a/16, (a+w)/16] at precision LP, plus the sample points
    /// (16 a + j w) / 256 at precision HP, j = 0..=SAMPLES.
    fn boxed(a: i64, w: i64) -> (Interval, Vec<Interval>) {
        let x = Interval::from_ratio(a, 16, LP).hull(&Interval::from_ratio(a + w, 16, LP));
        let pts = (0..=SAMPLES).map(|j| Interval::from_ratio(16 * a + j * w, 256, HP)).collect();
        (x, pts)
    }

    fn check_unary(name: &str, f: &dyn Fn(&Interval) -> Interval, amin: i64, amax: i64, wmax: i64, seed: u64) {
        let mut g = Lcg(seed);
        let mut checked = 0;
        for _ in 0..150 {
            let a = g.range(amin, amax);
            let w = g.range(0, wmax);
            let (x, pts) = boxed(a, w);
            let fx = f(&x);
            if fx.is_undefined() {
                continue;
            }
            for pt in &pts {
                let fp = f(pt);
                assert!(fp.is_finite(), "{}: point value undefined at {} in {}", name, pt, x);
                assert!(fx.encloses(&fp), "{}: {} not inside {} = {}({})", name, fp, fx, name, x);
                checked += 1;
            }
        }
        assert!(checked > 500, "{}: only {} checks", name, checked);
    }

    #[test]
    fn random_unary_containment() {
        check_unary("neg", &|x| -x, -96, 96, 120, 1);
        check_unary("abs", &|x| x.abs(), -96, 96, 120, 2);
        check_unary("sqr", &|x| x.sqr(), -96, 96, 120, 3);
        check_unary("exp", &|x| x.exp(), -96, 96, 120, 4);
        check_unary("expm1", &|x| x.expm1(), -96, 96, 120, 5);
        check_unary("sinh", &|x| x.sinh(), -96, 96, 120, 6);
        check_unary("cosh", &|x| x.cosh(), -96, 96, 120, 7);
        check_unary("asinh", &|x| x.asinh(), -96, 96, 120, 8);
        check_unary("atan", &|x| x.atan(), -96, 96, 120, 19);
        check_unary("atan-narrow", &|x| x.atan(), -40, 40, 6, 20);
        check_unary("sin", &|x| x.sin(), -120, 120, 120, 9);
        check_unary("cos", &|x| x.cos(), -120, 120, 120, 10);
        check_unary("sin-narrow", &|x| x.sin(), -120, 120, 12, 11);
        check_unary("cos-narrow", &|x| x.cos(), -120, 120, 12, 12);
        check_unary("sqrt", &|x| x.sqrt(), 0, 96, 120, 13);
        check_unary("log", &|x| x.log(), 1, 96, 120, 14);
        check_unary("log1p", &|x| x.log1p(), -15, 96, 120, 15);
        check_unary("lgamma", &|x| x.lgamma(), 32, 96, 120, 16);
        check_unary("lgamma-below-2", &|x| x.lgamma(), 1, 40, 12, 18);
        check_unary("midpoint-free mul by self", &|x| x * x, -96, 96, 120, 17);
        for n in -5..=5i64 {
            check_unary("powi", &|x| x.powi(n), -96, 96, 120, (100 + n) as u64);
        }
    }

    fn check_binary(
        name: &str,
        f: &dyn Fn(&Interval, &Interval) -> Interval,
        xa: (i64, i64),
        ya: (i64, i64),
        wmax: i64,
        seed: u64,
    ) {
        let mut g = Lcg(seed);
        let mut checked = 0;
        for _ in 0..80 {
            let (x, xp) = boxed(g.range(xa.0, xa.1), g.range(0, wmax));
            let (y, yp) = boxed(g.range(ya.0, ya.1), g.range(0, wmax));
            let fxy = f(&x, &y);
            if fxy.is_undefined() {
                continue;
            }
            for p in xp.iter().step_by(2) {
                for q in yp.iter().step_by(2) {
                    let fp = f(p, q);
                    assert!(fp.is_finite(), "{}: point value undefined", name);
                    assert!(fxy.encloses(&fp), "{}: {} not inside {} = {}({}, {})", name, fp, fxy, name, x, y);
                    checked += 1;
                }
            }
        }
        assert!(checked > 500, "{}: only {} checks", name, checked);
    }

    #[test]
    fn random_binary_containment() {
        check_binary("add", &|x, y| x + y, (-96, 96), (-96, 96), 80, 21);
        check_binary("sub", &|x, y| x - y, (-96, 96), (-96, 96), 80, 22);
        check_binary("mul", &|x, y| x * y, (-96, 96), (-96, 96), 80, 23);
        check_binary("div", &|x, y| x / y, (-96, 96), (-96, 96), 80, 24);
        check_binary("max", &|x, y| x.max(y), (-96, 96), (-96, 96), 80, 25);
        check_binary("min", &|x, y| x.min(y), (-96, 96), (-96, 96), 80, 26);
        check_binary("powr", &|x, y| x.powr(y), (0, 96), (-48, 48), 60, 27);
        check_binary("powr-pos", &|x, y| x.powr(y), (1, 96), (-48, 48), 60, 28);
    }

    #[test]
    fn random_div_undefined_iff_divisor_has_zero() {
        // The truth comes from the integers a, w that define the divisor box
        // [a/16, (a+w)/16], independently of `contains_zero`.
        let mut g = Lcg(99);
        let (mut undef, mut def) = (0, 0);
        for _ in 0..300 {
            let (x, _) = boxed(g.range(-96, 96), g.range(0, 80));
            let (a, w) = (g.range(-40, 40), g.range(0, 40));
            let (y, _) = boxed(a, w);
            let has0 = a <= 0 && 0 <= a + w;
            assert_eq!((&x / &y).is_undefined(), has0, "{} / {}", x, y);
            if has0 {
                undef += 1;
            } else {
                def += 1;
            }
        }
        assert!(undef > 50 && def > 50, "{} {}", undef, def);
        // divisors with tiny nonzero endpoints are fine; a signed zero is not
        assert!((&i(1) / &b("1e-300", "1")).is_finite());
        assert!((&i(1) / &b("-1", "-1e-300")).is_finite());
        assert!((&i(1) / &b("-0", "1")).is_undefined());
        assert!((&i(1) / &b("-1", "-0")).is_undefined());
    }

    // ---- inexact operands, locator, lgamma convexity, ... ----

    /// The randomized boxes above have endpoints that are multiples of 1/16,
    /// on which add, sub and mul are exact, so a wrong rounding direction
    /// there is invisible. These operands are not.
    #[test]
    fn inexact_operands_round_outward() {
        // 1 + 1e-70 at 128 bits is not representable: hi must exceed 1.
        let s = &i(1) + &d("1e-70");
        let exact = Interval::from_decimal(&format!("1.{}1", "0".repeat(69)), 1000).unwrap();
        assert!(s.upper().gt(&i(1)) && s.encloses(&exact), "{}", s);
        assert!(same(&s.lower(), &i(1)));
        // 1 - 1e-70: lo must be below 1
        let t = &i(1) - &d("1e-70");
        assert!(t.lower().lt(&i(1)) && same(&t.upper(), &i(1)), "{}", t);
        // 1e-70 - 1: hi must be above -1
        let u = &d("1e-70") - &i(1);
        assert!(u.upper().gt(&i(-1)), "{}", u);
        // 0.1 + 0.2 at 53 bits encloses the decimal 0.3
        let p = &Interval::from_decimal("0.1", 53).unwrap() + &Interval::from_decimal("0.2", 53).unwrap();
        assert!(p.encloses(&Interval::from_decimal("0.3", 1000).unwrap()), "{}", p);
        // 3 * (the double nearest 1/3) = 1 - 2^-54 is not a 53-bit number
        let third = Interval::from_ratio(1, 3, 53).lower();
        let y = &third * &Interval::from_i64(3, 53);
        let y64 = &third * &Interval::from_i64(3, 64);
        assert!(y64.is_point() && wide(&y) && y.encloses(&y64), "{}", y);
        let y2 = &Interval::from_i64(-3, 53) * &third; // negative product
        assert!(wide(&y2) && y2.encloses(&-&y64), "{}", y2);
        // a quotient that is not representable is strictly wider than a point
        let q = &Interval::from_i64(1, 53) / &Interval::from_i64(3, 53);
        assert!(wide(&q) && q.encloses(&Interval::from_ratio(1, 3, 2000)));
    }

    /// A random 53-bit number with a full 53-bit significand, value in
    /// [2^(e-1), 2^e) in magnitude with e in [emin, emax], random sign unless
    /// `positive`.
    fn rand_full(g: &mut Lcg, emin: i64, emax: i64, positive: bool) -> Interval {
        let m = (1i64 << 52) | ((((g.next() << 22) ^ g.next()) as i64) & ((1i64 << 52) - 1));
        let e = g.range(emin, emax);
        let x = &Interval::from_i64(m, LP) * &Interval::from_i64(2, LP).powi(e - 53);
        assert!(x.is_point());
        if positive || g.next() % 2 == 0 {
            x
        } else {
            -x
        }
    }

    /// A box between two random full-significand 53-bit numbers, plus the
    /// exact sample points lo + j (hi - lo) / 16 at HP, j = 0..=16.
    fn fine_box(g: &mut Lcg, emin: i64, emax: i64, positive: bool) -> (Interval, Vec<Interval>) {
        let x = rand_full(g, emin, emax, positive).hull(&rand_full(g, emin, emax, positive));
        let zero = Interval::zero(HP);
        let lo = &x.lower() + &zero;
        let w = &(&x.upper() + &zero) - &lo;
        let pts: Vec<Interval> = (0..=16)
            .map(|j| &lo + &(&w * &Interval::from_ratio(j, 16, HP)))
            .collect();
        for q in &pts {
            assert!(q.is_point() && x.lower().prec() == LP);
        }
        (x, pts)
    }

    fn check_unary_fine(name: &str, f: &dyn Fn(&Interval) -> Interval, emin: i64, emax: i64, positive: bool, seed: u64) {
        let mut g = Lcg(seed);
        let mut checked = 0;
        for _ in 0..120 {
            let (x, pts) = fine_box(&mut g, emin, emax, positive);
            let fx = f(&x);
            if fx.is_undefined() {
                continue;
            }
            for pt in &pts {
                let fp = f(pt);
                assert!(fp.is_finite(), "{}: point value undefined at {} in {}", name, pt, x);
                assert!(fx.encloses(&fp), "{}: {} not inside {} = {}({})", name, fp, fx, name, x);
                checked += 1;
            }
        }
        assert!(checked > 500, "{}: only {} checks", name, checked);
    }

    fn check_binary_fine(name: &str, f: &dyn Fn(&Interval, &Interval) -> Interval, ex: (i64, i64), ey: (i64, i64), ypos: bool, seed: u64) {
        let mut g = Lcg(seed);
        let mut checked = 0;
        for _ in 0..80 {
            let (x, xp) = fine_box(&mut g, ex.0, ex.1, false);
            let (y, yp) = fine_box(&mut g, ey.0, ey.1, ypos);
            let fxy = f(&x, &y);
            if fxy.is_undefined() {
                continue;
            }
            for p in xp.iter().step_by(2) {
                for q in yp.iter().step_by(2) {
                    let fp = f(p, q);
                    assert!(fp.is_finite(), "{}: point value undefined", name);
                    assert!(fxy.encloses(&fp), "{}: {} not inside {} = {}({}, {})", name, fp, fxy, name, x, y);
                    checked += 1;
                }
            }
        }
        assert!(checked > 500, "{}: only {} checks", name, checked);
    }

    #[test]
    fn random_containment_inexact_operands() {
        // exponents spread over 2^-8 .. 2^6, so sums and products of the
        // 53-bit endpoints are inexact at 53 bits but exact at 256 bits
        check_binary_fine("add", &|x, y| x + y, (-8, 6), (-8, 6), false, 31);
        check_binary_fine("sub", &|x, y| x - y, (-8, 6), (-8, 6), false, 32);
        check_binary_fine("mul", &|x, y| x * y, (-8, 6), (-8, 6), false, 33);
        check_binary_fine("div", &|x, y| x / y, (-8, 6), (-8, 6), true, 34);
        check_binary_fine("div-neg", &|x, y| x / &(-y), (-8, 6), (-8, 6), true, 35);
        check_binary_fine("max", &|x, y| x.max(y), (-8, 6), (-8, 6), false, 36);
        check_binary_fine("min", &|x, y| x.min(y), (-8, 6), (-8, 6), false, 37);
        check_binary_fine("powr", &|x, y| x.abs().powr(y), (-8, 3), (-6, 3), false, 38);
        check_unary_fine("sqr", &|x| x.sqr(), -8, 6, false, 41);
        check_unary_fine("powi3", &|x| x.powi(3), -8, 6, false, 42);
        check_unary_fine("powi-2", &|x| x.powi(-2), -8, 6, false, 43);
        check_unary_fine("abs", &|x| x.abs(), -8, 6, false, 44);
        check_unary_fine("exp", &|x| x.exp(), -8, 6, false, 45);
        check_unary_fine("expm1", &|x| x.expm1(), -8, 6, false, 46);
        check_unary_fine("sinh", &|x| x.sinh(), -8, 6, false, 47);
        check_unary_fine("cosh", &|x| x.cosh(), -8, 6, false, 48);
        check_unary_fine("asinh", &|x| x.asinh(), -8, 6, false, 49);
        check_unary_fine("atan", &|x| x.atan(), -8, 6, false, 56);
        check_unary_fine("atan-large", &|x| x.atan(), 20, 60, false, 57);
        check_unary_fine("sin", &|x| x.sin(), -8, 6, false, 50);
        check_unary_fine("cos", &|x| x.cos(), -8, 6, false, 51);
        check_unary_fine("sqrt", &|x| x.sqrt(), -8, 6, true, 52);
        check_unary_fine("log", &|x| x.log(), -8, 6, true, 53);
        check_unary_fine("log1p", &|x| x.log1p(), -8, 6, true, 54);
        check_unary_fine("lgamma", &|x| x.lgamma(), -8, 4, true, 55);
    }

    /// The locator must return a superset at ANY guard, including 0, where
    /// the enclosures of 2 lo/pi and 2 hi/pi are as wide as the spacing of
    /// the endpoints. X = [RD_p(m pi/2), RU_p(m pi/2)] (the two p-bit
    /// neighbours of m pi/2, from a 1200-bit enclosure) contains m pi/2 with
    /// both endpoints as close to it as the precision allows.
    #[test]
    fn trig_locator_superset_at_any_guard() {
        let mut g = Lcg(4242);
        let mut ms: Vec<i64> = (-400..=400).collect();
        for _ in 0..400 {
            let k = g.range(2, 59);
            let m = ((((g.next() << 31) ^ g.next()) as i64) & ((1i64 << k) - 1)) | (1i64 << (k - 1));
            ms.push(if g.next() % 2 == 0 { m } else { -m });
        }
        let hx = 1200;
        let pi = Interval::pi(hx);
        let two = Interval::from_i64(2, hx);
        let mut checked = 0;
        for &m in &ms {
            let c = &(&Interval::from_i64(m, hx) * &pi) / &two;
            let (cl, ch) = c.endpoints().unwrap();
            for p in [8u32, 24, 53, 64, 113] {
                let x = Interval::from_ends(p, Some(cl.clone()), Some(ch.clone()));
                assert!(x.encloses(&c));
                for guard in [0, 1, 2, TRIG_GUARD_BITS] {
                    let (a, b) = x.trig_candidates(guard).expect("fits i64");
                    assert!(a <= m && m <= b, "m = {} not in [{}, {}] for {} at guard {}", m, a, b, x, guard);
                    checked += 1;
                }
                // value level: the extremum at m pi/2 is in the result
                let v = Interval::from_i64(if m.rem_euclid(4) < 2 { 1 } else { -1 }, p);
                let r = if m % 2 == 0 { x.cos() } else { x.sin() };
                assert!(r.encloses(&v), "m = {}: {} does not contain {} at {} bits", m, r, v, p);
            }
        }
        assert!(checked > 20000, "{}", checked);
    }

    #[test]
    fn trig_known_trap_and_large_arguments() {
        // [lo, hi] contains m pi/2 with m = 380701234503 = 3 mod 4 at
        // hi - m pi/2 = 1.05e-5: sin reaches -1 there. A locator that rounds
        // pi up and floors 2 hi/pi at 53 bits misses it (lower end
        // -0.99999999994507).
        let x = Interval::from_decimal_bounds(
            "598004100763094970703125e-12",
            "598004100763594970703125e-12",
            53,
        )
        .unwrap();
        let s = x.sin();
        assert!(x.is_point() == false && same(&s.lower(), &Interval::from_i64(-1, 53)), "{}", s);
        // the maximum is at lo, about 0.5 before m pi/2: -cos(0.49999) = -0.8776
        assert!(s.upper().gt(&d("-0.8776")) && s.upper().lt(&d("-0.8775")), "{}", s);
        // an endpoint above the old 2^40 limit: a one-ulp interval at 128
        // bits is now located (it used to give [-1, 1])
        let y = d("-6.300201707569531371426229790981096e16");
        assert!(!y.is_point());
        let cy = y.cos();
        assert!(cy.is_finite() && (&cy.upper() - &cy.lower()).lt(&d("1e-15")), "{}", cy);
        let y400 = Interval::from_decimal("-6.300201707569531371426229790981096e16", 400).unwrap();
        assert!(cy.encloses(&y400.cos()), "{} vs {}", cy, y400.cos());
        // beyond 2^60 a non-point interval still gives [-1, 1]
        assert!(same(&b("1e19", "1.0000000000000000001e19").sin(), &b("-1", "1")));
    }

    #[test]
    fn lgamma_convex_branch() {
        // x0 = 1.46163214496836234126...; lgamma(x0) = -0.12148629053584960...
        let x0 = "1.4616321449683623412626595423257213284681962040064";
        // [1.4, 1.5] contains x0: defined, and contains the values at the
        // endpoints and near x0 (a one-ulp 256-bit interval around x0)
        let r = b("1.4", "1.5").lgamma();
        let near = Interval::from_decimal(x0, HP).unwrap().lgamma();
        assert!(near.is_finite() && wide(&near));
        assert!(r.encloses(&near) && r.encloses(&d("1.4").lgamma()) && r.encloses(&d("1.5").lgamma()), "{}", r);
        assert!(r.lower().lt(&d("-0.1214862905358496")) && r.upper().lt(&d("-0.119")), "{}", r);
        // a one-ulp interval at x0 is nearly tight
        let t = d(x0).lgamma();
        assert!(t.is_finite() && (&t.upper() - &t.lower()).lt(&d("1e-36")), "{}", t);
        assert!(t.lt(&d("-0.12148629053584960")) && t.gt(&d("-0.12148629053584961")), "{}", t);
        // wide and low-precision intervals
        let w = b("0.001", "100").lgamma();
        for s in ["0.001", "1", "2", "100"] {
            assert!(w.encloses(&d(s).lgamma()), "{} {}", s, w);
        }
        assert!(w.encloses(&near));
        assert!(Interval::from_decimal_bounds("1", "2", 2).unwrap().lgamma().is_finite());
        // still UNDEFINED at or below 0
        assert!(b("0", "3").lgamma().is_undefined());
        assert!(b("-1", "3").lgamma().is_undefined());
        // every box with lo > 0 is now defined
        let mut g = Lcg(77);
        for _ in 0..200 {
            let (x, _) = boxed(g.range(1, 60), g.range(0, 60));
            assert!(x.lgamma().is_finite(), "{}", x);
        }
    }

    #[test]
    fn excludes_zero_is_definite() {
        let u = Interval::undefined(P);
        assert!(!u.excludes_zero() && u.contains_zero());
        assert!(d("1e-75").excludes_zero() && d("-1e-75").excludes_zero());
        assert!(!b("0", "1").excludes_zero() && !b("-1", "-0").excludes_zero() && !b("-1", "1").excludes_zero());
        for x in [u, i(0), i(3), b("-2", "-1"), b("-1", "2"), b("0", "0"), d("-0")] {
            assert_eq!(x.excludes_zero(), !x.contains_zero(), "{}", x);
        }
    }

    #[test]
    fn exponent_range_overflow_and_underflow() {
        // overflow: UNDEFINED
        assert!(d("1e999999999").is_undefined() && d("-1e999999999").is_undefined());
        // underflow: a valid enclosure with one endpoint 0, not UNDEFINED
        let t = d("1e-999999999");
        assert!(t.is_finite() && same(&t.lower(), &i(0)) && t.upper().gt(&i(0)), "{}", t);
        assert!(t.contains_zero() && !t.excludes_zero() && !t.gt(&i(0)));
        let n = d("-1e-999999999");
        assert!(n.is_finite() && same(&n.upper(), &i(0)) && n.lower().lt(&i(0)), "{}", n);
        let s = &t + &i(0);
        assert!(s.encloses(&t));
    }

    #[test]
    fn exponent_leading_zeros() {
        assert!(same(&d("1e0000000001"), &i(10)));
        assert!(same(&d("1E+000000000000000000000000000000000000002"), &i(100)));
        assert!(same(&d("2.5E-0000000000000000000003"), &d("0.0025")));
        assert!(same(&d("-.5e-00"), &d("-0.5")));
        assert!(Interval::from_decimal("1e00001234567890", P).is_err());
        assert!(Interval::from_decimal("1e000", P).is_ok());
        assert!(Interval::from_decimal("1e-", P).is_err());
        let c = |a: &str, b: &str| cmp_decimal(&parse_decimal(a).unwrap(), &parse_decimal(b).unwrap());
        assert_eq!(c("1e0000000001", "10"), Ordering::Equal);
        assert_eq!(c("3e-000000000000000000005", "0.00003"), Ordering::Equal);
    }
}
