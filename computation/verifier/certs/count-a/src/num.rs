//! The per-thread numeric context: exact constants entering the interval
//! layer, the two auxiliary functions tm and lq of the copy (D.8), and the
//! printing helpers. Every certified quantity here is an `ivl::Interval`
//! (outward rounded). No f64 is used: margins are ordered by an exact
//! comparison of their rounded-down decimal lower ends (`Margin`, `dec_cmp`).

use crate::q::Q;
use ivl::{Interval, Rnd};
use std::collections::HashMap;

pub struct Num {
    pub p: u32,
    half: Interval,
    small: Interval, // the decimal 1e-9, outward
    tm_cache: HashMap<Q, Interval>,
    pub ent_cache: HashMap<(i64, Q), Interval>,
}

impl Num {
    pub fn new(p: u32) -> Num {
        Num {
            p,
            half: Interval::from_ratio(1, 2, p),
            small: Interval::from_decimal("1e-9", p).expect("decimal"),
            tm_cache: HashMap::new(),
            ent_cache: HashMap::new(),
        }
    }

    /// The exact integer n (a point at every precision >= 64).
    pub fn i(&self, n: i64) -> Interval {
        Interval::from_i64(n, self.p)
    }

    /// The rational a/b, outward.
    pub fn r(&self, a: i64, b: i64) -> Interval {
        Interval::from_ratio(a, b, self.p)
    }

    /// An exact rational, outward: a point when it is dyadic and fits.
    pub fn q(&self, x: Q) -> Interval {
        let (n, d) = (x.num(), x.den());
        match (i64::try_from(n), i64::try_from(d)) {
            (Ok(a), Ok(b)) => Interval::from_ratio(a, b, self.p),
            _ => {
                let a = Interval::from_decimal(&n.to_string(), self.p).expect("int");
                let b = Interval::from_decimal(&d.to_string(), self.p).expect("int");
                &a / &b
            }
        }
    }

    pub fn pi(&self) -> Interval {
        Interval::pi(self.p)
    }

    /// tm(y) = 1/y - 1/(e^y - 1), tm(0) = 1/2, at an interval `x` that is a
    /// point or very narrow. tm is decreasing on R with |tm'| <= 1/4 (D.8).
    /// Exact 0: 1/2. |x| certainly below 1e-9: [1/2 - M/4, 1/2 + M/4] with M
    /// the upper end of |x| (mean value theorem with |tm'| <= 1/4).
    /// Otherwise the formula in interval arithmetic (each operation encloses).
    pub fn tm_pt(&self, x: &Interval) -> Interval {
        if x.is_point() && !x.excludes_zero() {
            return self.half.clone();
        }
        let ax = x.abs();
        if ax.lt(&self.small) {
            let r = &ax.upper() / &self.i(4);
            return (&self.half - &r).hull(&(&self.half + &r));
        }
        let one = self.i(1);
        &(&one / x) - &(&one / &x.expm1())
    }

    /// tm over an interval: tm is decreasing on all of R, so the range on
    /// [lo, hi] lies between tm(hi) and tm(lo); each end is taken as an exact
    /// point and enclosed by `tm_pt`.
    pub fn tm_range(&self, x: &Interval) -> Interval {
        if x.is_undefined() {
            return x.clone();
        }
        self.tm_pt(&x.upper()).hull(&self.tm_pt(&x.lower()))
    }

    /// tm at an exact rational trial point (cached per thread; a cached value
    /// is the same enclosure as a fresh one at the same precision).
    pub fn tm_q(&mut self, t: Q) -> Interval {
        if let Some(v) = self.tm_cache.get(&t) {
            return v.clone();
        }
        let v = self.tm_range(&self.q(t));
        self.tm_cache.insert(t, v.clone());
        v
    }

    /// lq(y) = (y - log(1+y))/y^2, lq(0) = 1/2, at a point y >= 0 (or a very
    /// narrow interval in [0, inf)). lq decreases on [0, inf) with
    /// lq' in [-1/3, 0] (D.8). Exact 0: 1/2. 0 <= y < 1e-9 certainly:
    /// [1/2 - M/3, 1/2]. Otherwise the formula in interval arithmetic.
    /// A possibly negative argument gives UNDEFINED (never certifies).
    pub fn lq_pt(&self, y: &Interval) -> Interval {
        if y.is_undefined() {
            return y.clone();
        }
        let zero = self.i(0);
        if zero.gt(&y.lower()) {
            // the lower end is negative: lq is only used on [0, inf)
            return Interval::undefined(self.p);
        }
        if y.is_point() && !y.excludes_zero() {
            return self.half.clone();
        }
        if y.lt(&self.small) {
            let r = &y.upper() / &self.i(3);
            return (&self.half - &r).hull(&self.half);
        }
        &(y - &y.log1p()) / &y.sqr()
    }

    /// lq over [a, b] for exact rationals 0 <= a <= b: decreasing, so the
    /// range is between lq at the upper end of the enclosure of b and lq at
    /// the lower end of the enclosure of a.
    pub fn lq_qrange(&self, a: Q, b: Q) -> Interval {
        let ya = self.q(a).lower();
        let yb = self.q(b).upper();
        self.lq_pt(&yb).hull(&self.lq_pt(&ya))
    }
}

/// Lower end of an interval, printed rounded down with `d` digits.
pub fn lo_str(x: &Interval, d: usize) -> String {
    match x.endpoints() {
        Some((l, _)) => l.to_sci(d, Rnd::Down).unwrap_or_else(|| "UNDEFINED".into()),
        None => "UNDEFINED".into(),
    }
}

/// A certified margin as two rounded-down decimals of its lower end: `key`
/// with 20 digits (used to ORDER margins, compared exactly by `dec_cmp`) and
/// `shown` with 8 digits (printed). Rounding down is monotone, so the least
/// `shown` over a set of margins is the 8-digit rounding down of the least
/// margin, a valid lower bound for every margin of the set.
#[derive(Clone, Debug)]
pub struct Margin {
    pub key: String,
    pub shown: String,
}

impl Margin {
    pub fn of(x: &Interval) -> Margin {
        Margin { key: lo_str(x, 20), shown: lo_str(x, 8) }
    }
    /// true iff self is smaller than o (exact comparison of the 20-digit keys).
    pub fn less(&self, o: &Margin) -> bool {
        dec_cmp(&self.key, &o.key) == std::cmp::Ordering::Less
    }
}

/// The one order of certified margins: `(a, at_a)` comes before `(b, at_b)`
/// iff a is smaller, or the two are equal and `at_a` is the smaller text (so
/// the result never depends on the order in which the margins arrived).
pub fn precedes(a: &Margin, at_a: &str, b: &Margin, at_b: &str) -> bool {
    if a.less(b) {
        return true;
    }
    if b.less(a) {
        return false;
    }
    at_a < at_b
}

/// THE least of a list of certified margins, each with the place it was
/// certified at, in the order of `precedes`; None for an empty list. The least of a single
/// evaluation (over its gates), of a part (over its accepted cells or
/// slabs, from the list the cover check verified) and of a whole certificate
/// (over its parts) are computed by this function (`closing.rs`).
pub fn least_of<I: IntoIterator<Item = (Margin, String)>>(items: I) -> Option<(Margin, String)> {
    let mut best: Option<(Margin, String)> = None;
    for (m, at) in items {
        let replace = match &best {
            None => true,
            Some((bm, bat)) => precedes(&m, &at, bm, bat),
        };
        if replace {
            best = Some((m, at));
        }
    }
    best
}

/// A decimal written by `lo_str`/`to_sci` ("d.ddde+E", "-d.ddde-E" or "0")
/// as (negative, significant digits without trailing zeros, E) with
/// |value| = 0.DIGITS * 10^E. None if the text is not of that form
/// ("UNDEFINED" among others).
fn dec_parts(s: &str) -> Option<(bool, Vec<u8>, i64)> {
    let s = s.trim();
    if s == "0" {
        return Some((false, Vec::new(), 0));
    }
    let (neg, body) = match s.strip_prefix('-') {
        Some(b) => (true, b),
        None => (false, s),
    };
    let (mant, exp) = match body.split_once(['e', 'E']) {
        Some((m, e)) => (m, e.parse::<i64>().ok()?),
        None => (body, 0),
    };
    let (ip, fp) = match mant.split_once('.') {
        Some((a, b)) => (a, b),
        None => (mant, ""),
    };
    if ip.is_empty() && fp.is_empty() {
        return None;
    }
    if !ip.bytes().chain(fp.bytes()).all(|b| b.is_ascii_digit()) {
        return None;
    }
    let mut digits: Vec<u8> = ip.bytes().chain(fp.bytes()).map(|b| b - b'0').collect();
    let mut e = exp + ip.len() as i64;
    while digits.first() == Some(&0) {
        digits.remove(0);
        e -= 1;
    }
    while digits.last() == Some(&0) {
        digits.pop();
    }
    if digits.is_empty() {
        return Some((false, Vec::new(), 0));
    }
    Some((neg, digits, e))
}

/// Exact comparison of two decimals in the form printed by `lo_str`. A text
/// that cannot be read compares as smaller than every number (so it can only
/// make a printed least margin smaller, never larger).
pub fn dec_cmp(a: &str, b: &str) -> std::cmp::Ordering {
    use std::cmp::Ordering::*;
    let (pa, pb) = (dec_parts(a), dec_parts(b));
    let (pa, pb) = match (pa, pb) {
        (None, None) => return Equal,
        (None, _) => return Less,
        (_, None) => return Greater,
        (Some(x), Some(y)) => (x, y),
    };
    let sgn = |p: &(bool, Vec<u8>, i64)| -> i32 {
        if p.1.is_empty() {
            0
        } else if p.0 {
            -1
        } else {
            1
        }
    };
    let (sa, sb) = (sgn(&pa), sgn(&pb));
    if sa != sb {
        return sa.cmp(&sb);
    }
    if sa == 0 {
        return Equal;
    }
    // same sign, both nonzero: compare magnitudes
    let mag = if pa.2 != pb.2 { pa.2.cmp(&pb.2) } else { pa.1.cmp(&pb.1) };
    if sa > 0 {
        mag
    } else {
        mag.reverse()
    }
}

/// "[lo,hi]" with `d` digits, outward.
pub fn iv(x: &Interval, d: usize) -> String {
    x.to_decimal_string(d)
}
