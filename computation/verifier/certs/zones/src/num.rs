//! Small helpers over the ivl interval layer: exact rational constants,
//! endpoint access, directed-rounded printing, the two functions the layer
//! lacks (bern and the Bernoulli remainder Rem), and running extremes.
//!
//! Nothing here does arithmetic in f64. Every certified quantity is an
//! `ivl::Interval` with outward rounding. The functions this crate adds
//! outside the interval layer (bern, rem, wzone, and in other modules norm2,
//! prove and the radial cell bound) are tested against 64-digit reference
//! values in tests/functions.rs and tests/prove_ref.rs.

use ivl::{Float, Interval, Rnd};
use std::cmp::Ordering;

pub type Iv = Interval;

/// A rational as (numerator, positive denominator).
pub type Rat = (i64, i64);

/// Working precision carrier.
#[derive(Clone, Copy, Debug)]
pub struct Ctx {
    pub prec: u32,
}

impl Ctx {
    /// The rational p/q, outward rounded (a point when dyadic and short).
    pub fn r(&self, p: i64, q: i64) -> Iv {
        Interval::from_ratio(p, q, self.prec)
    }
    /// The integer n (a point at prec >= 64; exact for small n at any prec).
    pub fn i(&self, n: i64) -> Iv {
        Interval::from_i64(n, self.prec)
    }
    pub fn pi(&self) -> Iv {
        Interval::pi(self.prec)
    }
    pub fn fac(&self, n: u64) -> Iv {
        Interval::factorial(n, self.prec)
    }
}

/// W_zone(k0, c1) = 2 asinh sqrt(c1/k0) (copy G.6 with lambda = 4, and G.17
/// with k0 = 129). c1/k0 enters as one exact rational, rounded outward once.
/// Used by the signed slabs (prove) and by the radial check.
pub fn wzone(c1: Rat, k0: i64, cx: Ctx) -> Iv {
    &cx.i(2) * &cx.r(c1.0, c1.1 * k0).sqrt().asinh()
}

/// A decimal in scientific notation, as `to_sci` prints it ("d.ddde+E"),
/// rewritten in plain positional notation with the same digits (no
/// rounding: the value is unchanged). Anything else is returned as is.
pub fn sci_to_plain(s: &str) -> String {
    let (neg, body) = match s.strip_prefix('-') {
        Some(b) => (true, b),
        None => (false, s),
    };
    let (mant, exp) = match body.split_once('e') {
        Some((m, e)) => match e.parse::<i64>() {
            Ok(x) => (m, x),
            Err(_) => return s.to_string(),
        },
        None => return s.to_string(),
    };
    let (ip, fp) = mant.split_once('.').unwrap_or((mant, ""));
    if ip.len() != 1 || !ip.bytes().all(|b| b.is_ascii_digit()) || !fp.bytes().all(|b| b.is_ascii_digit()) {
        return s.to_string();
    }
    let digits = format!("{}{}", ip, fp);
    // value = 0.DIGITS * 10^(exp+1)
    let point = exp + 1;
    let mut out = String::new();
    if neg {
        out.push('-');
    }
    if point <= 0 {
        out.push_str("0.");
        for _ in 0..(-point) {
            out.push('0');
        }
        out.push_str(&digits);
    } else if (point as usize) >= digits.len() {
        out.push_str(&digits);
        for _ in 0..(point as usize - digits.len()) {
            out.push('0');
        }
    } else {
        out.push_str(&digits[..point as usize]);
        out.push('.');
        out.push_str(&digits[point as usize..]);
    }
    out
}

/// FNV-1a, 64 bits, of a byte string. Used only to print a short digest of
/// the sorted leaf list, so that two runs can be compared at a glance.
pub fn fnv1a64(bytes: &[u8]) -> u64 {
    let mut h: u64 = 0xcbf29ce484222325;
    for &b in bytes {
        h ^= b as u64;
        h = h.wrapping_mul(0x100000001b3);
    }
    h
}

/// Ceiling of the upper endpoint, as an integer (None if undefined).
pub fn ceil_upper(x: &Iv) -> Option<i64> {
    x.endpoints().and_then(|(_, h)| h.to_i64(Rnd::Up))
}

/// Lower endpoint printed rounded DOWN with `d` significant digits.
pub fn lo_sci(x: &Iv, d: usize) -> String {
    match x.endpoints() {
        Some((l, _)) => l.to_sci(d, Rnd::Down).unwrap_or_else(|| "UNDEFINED".into()),
        None => "UNDEFINED".into(),
    }
}

/// Upper endpoint printed rounded UP with `d` significant digits.
pub fn hi_sci(x: &Iv, d: usize) -> String {
    match x.endpoints() {
        Some((_, h)) => h.to_sci(d, Rnd::Up).unwrap_or_else(|| "UNDEFINED".into()),
        None => "UNDEFINED".into(),
    }
}

/// "[lo,hi]" with `d` digits, outward.
pub fn iv_str(x: &Iv, d: usize) -> String {
    x.to_decimal_string(d)
}

/// Exact order of two endpoint Floats (None if either is NaN).
fn cmpf(a: &Float, b: &Float) -> Option<Ordering> {
    a.cmp_f(b)
}

/// Keep, in `slot`, the interval with the larger UPPER endpoint.
pub fn keep_max(slot: &mut Option<Iv>, x: &Iv) {
    let replace = match (slot.as_ref(), x.endpoints()) {
        (_, None) => slot.is_none(),
        (None, Some(_)) => true,
        (Some(s), Some((_, xh))) => match s.endpoints() {
            None => true,
            Some((_, sh)) => cmpf(xh, sh) == Some(Ordering::Greater),
        },
    };
    if replace {
        *slot = Some(x.clone());
    }
}

/// Keep, in `slot`, the interval with the smaller LOWER endpoint.
pub fn keep_min(slot: &mut Option<Iv>, x: &Iv) {
    let replace = match (slot.as_ref(), x.endpoints()) {
        (_, None) => slot.is_none(),
        (None, Some(_)) => true,
        (Some(s), Some((xl, _))) => match s.endpoints() {
            None => true,
            Some((sl, _)) => cmpf(xl, sl) == Some(Ordering::Less),
        },
    };
    if replace {
        *slot = Some(x.clone());
    }
}

/// Exact comparison of two decimal strings in the layer's printed format
/// (read at 512 bits, rounded down; strings of at most 40 significant digits
/// are therefore distinguished exactly). Used only to pick which already
/// printed extreme to report when results come back from several threads.
pub fn cmp_dec(a: &str, b: &str) -> Ordering {
    let fa = Float::from_str_radix10(a, 512, Rnd::Down);
    let fb = Float::from_str_radix10(b, 512, Rnd::Down);
    match (fa, fb) {
        (Some(x), Some(y)) => x.cmp_f(&y).unwrap_or(Ordering::Equal),
        _ => Ordering::Equal,
    }
}

/// bern(x) = x / (e^x - 1) on an interval x that is certainly positive,
/// evaluated as x / expm1(x) in interval arithmetic (an enclosure of the
/// expression over every x in the interval); bern(0) = 1 for the exact point
/// zero. Any other argument stops the run (as the copy's G.6 says the
/// author's program does).
pub fn bern(x: &Iv, cx: Ctx) -> Result<Iv, String> {
    let zero = cx.i(0);
    if x.is_point() && !x.excludes_zero() {
        return Ok(cx.i(1));
    }
    if !x.gt(&zero) {
        return Err(format!("bern: argument not certainly positive: {}", iv_str(x, 20)));
    }
    Ok(x / &x.expm1())
}

/// The Bernoulli remainder bound of (G.7.1) at |z| = kappa:
/// Rem(kappa) = kappa^4 [10/(1-e) + 4e/(1-e)^2] / 1440, e = kappa^2/36.
/// Stops the run unless e < 1 is certain. Returns (Rem, e).
pub fn rem(kappa: &Iv, cx: Ctx) -> Result<(Iv, Iv), String> {
    let one = cx.i(1);
    let e = &kappa.sqr() / &cx.i(36);
    if !e.lt(&one) {
        return Err(format!(
            "Rem: kappa^2/36 < 1 not certain (kappa = {}, kappa^2/36 = {})",
            iv_str(kappa, 20),
            iv_str(&e, 20)
        ));
    }
    let om = &one - &e;
    let t = &(&cx.i(10) / &om) + &(&(&cx.i(4) * &e) / &om.sqr());
    Ok((&(&kappa.powi(4) * &t) / &cx.i(1440), e))
}
