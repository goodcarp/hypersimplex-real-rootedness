//! Certified helpers built from the operations of the `ivl` layer.
//!
//! Every function here returns an enclosure (or UNDEFINED); the reason each
//! one encloses is written on it. No f64 enters a
//! certified quantity: f64 is never used in this module.

use crate::exact::{ends_to_dec, parse_sci, Round};
use ivl::Interval;

/// The exact integer `k` (any size up to u128) as an interval. Read from its
/// decimal string; it is a point whenever k < 2^prec (k < 2^67 in this
/// program, prec >= 96), and an outward enclosure otherwise.
pub fn int_u128(k: u128, prec: u32) -> Interval {
    Interval::from_decimal(&k.to_string(), prec).expect("an integer is always a valid decimal")
}

/// The rational p/q, outward ([p/q rounded down, p/q rounded up]).
pub fn ratio(p: i64, q: i64, prec: u32) -> Interval {
    Interval::from_ratio(p, q, prec)
}

/// Euler's number e, as exp([1,1]) (exp is increasing; the layer rounds the
/// two ends outward).
pub fn euler(prec: u32) -> Interval {
    Interval::one(prec).exp()
}

/// bern(t) = t / (e^t - 1), bern(0) = 1, on an interval T contained in
/// [0, inf). UNDEFINED if T is UNDEFINED or T.lo < 0.
///
/// Why it encloses. bern is decreasing on [0, inf) (copy F.8, H9:
/// bern'(t) = (e^t (1 - t) - 1)/(e^t - 1)^2 < 0 for t > 0; continuous at 0
/// with bern(0) = 1). So its range on [L, U] is [bern(U), bern(L)]. At a
/// point u > 0, the interval quotient [u,u] / expm1([u,u]) contains
/// u / (e^u - 1) (each operation of the layer encloses; expm1(u) > 0 so the
/// divisor excludes 0). At u = 0 the value is exactly 1. The hull of an
/// enclosure of bern(U) and an enclosure of bern(L) contains [bern(U), bern(L)].
pub fn bern(t: &Interval) -> Interval {
    let p = t.prec();
    if t.is_undefined() {
        return Interval::undefined(p);
    }
    let zero = Interval::zero(p);
    if t.lower().lt(&zero) {
        return Interval::undefined(p);
    }
    let at_point = |u: &Interval| -> Interval {
        // u is a point >= 0
        if u.gt(&zero) {
            u / &u.expm1()
        } else {
            Interval::one(p)
        }
    };
    let enc_u = at_point(&t.upper());
    let enc_l = at_point(&t.lower());
    enc_u.hull(&enc_l)
}

/// w_max(c, k) = 2 asinh(sqrt(3c/k)) (copy F.1, with lambda-bar = 12).
/// Each operation encloses; sqrt is applied to a positive interval.
pub fn w_max(c: &Interval, k: &Interval) -> Interval {
    let p = c.prec().max(k.prec());
    let three = Interval::from_i64(3, p);
    let two = Interval::from_i64(2, p);
    &two * &(&(&three * c) / k).sqrt().asinh()
}

/// The top of a w-range: the upper end (an exact point) of the enclosure of
/// min(w_max(c, k), 8). It is >= the exact min(w_max(c, k), 8), because the
/// upper end of an enclosure is >= the value it encloses.
pub fn w_top(c: &Interval, k: &Interval) -> Interval {
    let p = c.prec().max(k.prec());
    let eight = Interval::from_i64(8, p);
    w_max(c, k).min(&eight).upper()
}

/// B_ang(Omega) of (F.6.1):
///   d0 = 38/(64 Omega), d1 = 16 (30/31)/(64 Omega),
///   B = sum_{h=1}^{3} (1 + d0 h(h+1))^(-32) + (1 + 20 d1)^(-32) [1 + (1 + 20 d1)/(310 d1)].
/// Pure composition of enclosing operations; powi(-32) of a positive interval.
pub fn b_ang(omega: &Interval) -> Interval {
    let p = omega.prec();
    let one = Interval::one(p);
    let sixty_four = Interval::from_i64(64, p);
    let d0 = &Interval::from_i64(38, p) / &(&sixty_four * omega);
    // 16 * 30 / 31 = 480/31, entered exactly as a ratio
    let d1 = &ratio(480, 31, p) / &(&sixty_four * omega);
    let mut s = Interval::zero(p);
    for h in 1..=3i64 {
        let hh = Interval::from_i64(h * (h + 1), p);
        s = &s + &(&one + &(&d0 * &hh)).powi(-32);
    }
    let a = &one + &(&Interval::from_i64(20, p) * &d1);
    let tail = &a.powi(-32) * &(&one + &(&a / &(&Interval::from_i64(310, p) * &d1)));
    &s + &tail
}

/// A small exact rational (i128 numerator and denominator, reduced), only for
/// the identity of line 57.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Q {
    pub n: i128,
    pub d: i128,
}

fn gcd(a: i128, b: i128) -> i128 {
    let (mut a, mut b) = (a.abs(), b.abs());
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

impl Q {
    pub fn new(n: i128, d: i128) -> Q {
        assert!(d != 0);
        let g = gcd(n, d).max(1);
        let s = if d < 0 { -1 } else { 1 };
        Q { n: s * n / g, d: s * d / g }
    }
    pub fn int(n: i128) -> Q {
        Q::new(n, 1)
    }
    pub fn add(self, o: Q) -> Q {
        Q::new(self.n * o.d + o.n * self.d, self.d * o.d)
    }
    pub fn sub(self, o: Q) -> Q {
        Q::new(self.n * o.d - o.n * self.d, self.d * o.d)
    }
    pub fn mul(self, o: Q) -> Q {
        Q::new(self.n * o.n, self.d * o.d)
    }
    pub fn div(self, o: Q) -> Q {
        assert!(o.n != 0);
        Q::new(self.n * o.d, self.d * o.n)
    }
    pub fn pow(self, e: u32) -> Q {
        let mut r = Q::int(1);
        for _ in 0..e {
            r = r.mul(self);
        }
        r
    }
}

/// "[lo,hi]" with `d` significant digits, lo printed down and hi printed up.
pub fn show(x: &Interval, d: usize) -> String {
    x.to_decimal_string(d)
}

/// An interval printed as a ball "m +/- r" that contains it. Printing only.
/// The exact midpoint of the two ends is formed in exact decimal arithmetic
/// (`exact.rs`) and printed to `d` significant digits (rounded to nearest);
/// the radius is then max(hi - m, m - lo) for the printed m, computed exactly
/// and printed rounded up to 3 digits, so [m - r, m + r] contains [lo, hi].
/// Intervals with a negative end fall back to "[lo,hi]".
pub fn show_ball(x: &Interval, d: usize) -> String {
    let (lo, hi) = match ends_to_dec(x) {
        Some(v) => v,
        None => return show(x, d),
    };
    let mid = lo.add(&hi).half();
    let ms = mid.to_sci(d, Round::Nearest);
    let m = parse_sci(&ms).expect("to_sci output parses back");
    let r1 = hi.abs_diff(&m);
    let r2 = m.abs_diff(&lo);
    let r = if r1.lt_dec(&r2) { r2 } else { r1 };
    format!("{} +/- {}", ms, r.to_sci(3, Round::Up))
}

/// The lower printed end of "[a,b]".
pub fn first_end(s: &str) -> String {
    s.trim_start_matches('[').split(',').next().unwrap_or("").to_string()
}

/// The upper printed end of "[a,b]".
pub fn last_end(s: &str) -> String {
    s.trim_end_matches(']').split(',').last().unwrap_or("").to_string()
}

/// Split a cell [lo, hi] (both point intervals, lo < hi) at a point s with
/// lo < s < hi: the exact midpoint when it is representable, else the upper
/// end of the layer's enclosure of the midpoint. Any such s gives
/// [lo, s] U [s, hi] = [lo, hi], so the choice affects only the mesh, not the
/// cover. None if no such point could be certified (then the caller refuses).
pub fn split_point(lo: &Interval, hi: &Interval) -> Option<Interval> {
    let m = lo.hull(hi).midpoint();
    let s = if m.is_point() { m } else { m.upper() };
    if lo.lt(&s) && s.lt(hi) {
        Some(s)
    } else {
        None
    }
}
