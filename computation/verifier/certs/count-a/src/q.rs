//! Exact rationals on i128, used for every cell end, every trial point of a
//! bisection and every rational constant before it enters the interval layer.
//! All arithmetic is checked: an overflow is a hard stop (a panic naming the
//! operation), never a wrap-around. With the depths used here the largest
//! numerators and denominators stay below 2^80.

use std::cmp::Ordering;
use std::fmt;
use std::ops::{Add, Div, Mul, Neg, Sub};

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Q {
    n: i128,
    d: i128, // > 0, gcd(|n|, d) = 1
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

fn ck(x: Option<i128>, what: &str) -> i128 {
    match x {
        Some(v) => v,
        None => panic!("rational overflow in {}", what),
    }
}

impl Q {
    pub fn new(n: i128, d: i128) -> Q {
        assert!(d != 0, "rational with zero denominator");
        let g = gcd(n, d);
        let (mut n, mut d) = (n / g, d / g);
        if d < 0 {
            n = -n;
            d = -d;
        }
        Q { n, d }
    }
    pub fn int(n: i64) -> Q {
        Q { n: n as i128, d: 1 }
    }
    pub fn ratio(n: i64, d: i64) -> Q {
        Q::new(n as i128, d as i128)
    }
    pub fn num(&self) -> i128 {
        self.n
    }
    pub fn den(&self) -> i128 {
        self.d
    }
    pub fn is_zero(&self) -> bool {
        self.n == 0
    }
    pub fn half(self) -> Q {
        self / Q::int(2)
    }
    pub fn max(self, o: Q) -> Q {
        if self >= o {
            self
        } else {
            o
        }
    }
    /// Not used by the program; kept for diagnostics (never inside a
    /// certified quantity or a decision).
    pub fn to_f64(&self) -> f64 {
        (self.n as f64) / (self.d as f64)
    }
    /// Reads "p" or "p/q" (decimal integers, q != 0). Used by the tests and
    /// the reference data; None on anything else.
    pub fn parse(s: &str) -> Option<Q> {
        let mut it = s.trim().split('/');
        let n: i128 = it.next()?.trim().parse().ok()?;
        let d: i128 = match it.next() {
            Some(x) => x.trim().parse().ok()?,
            None => 1,
        };
        if it.next().is_some() || d == 0 {
            return None;
        }
        Some(Q::new(n, d))
    }
    /// The exact value as a finite decimal when the denominator divides
    /// 10^6 (e.g. 0.425, 3.05, 0.0625), otherwise as "p/q". Exact either way.
    pub fn exact_str(&self) -> String {
        let mut d = self.d;
        let mut k = 0u32;
        while d % 10 == 0 {
            d /= 10;
            k += 1;
        }
        let (mut twos, mut fives) = (0u32, 0u32);
        while d % 2 == 0 {
            d /= 2;
            twos += 1;
        }
        while d % 5 == 0 {
            d /= 5;
            fives += 1;
        }
        let places = k + twos.max(fives);
        if d != 1 || places > 6 {
            return format!("{}", self);
        }
        if places == 0 {
            return format!("{}", self.n);
        }
        let scale = 10i128.pow(places);
        let m = self.n * (scale / self.d);
        let neg = m < 0;
        let a = m.abs();
        let s = format!("{}.{:0w$}", a / scale, a % scale, w = places as usize);
        let s = s.trim_end_matches('0').to_string();
        if neg {
            format!("-{}", s)
        } else {
            s
        }
    }
}

impl Add for Q {
    type Output = Q;
    fn add(self, o: Q) -> Q {
        let a = ck(self.n.checked_mul(o.d), "add");
        let b = ck(o.n.checked_mul(self.d), "add");
        Q::new(ck(a.checked_add(b), "add"), ck(self.d.checked_mul(o.d), "add"))
    }
}
impl Sub for Q {
    type Output = Q;
    fn sub(self, o: Q) -> Q {
        self + (-o)
    }
}
impl Neg for Q {
    type Output = Q;
    fn neg(self) -> Q {
        Q { n: ck(self.n.checked_neg(), "neg"), d: self.d }
    }
}
impl Mul for Q {
    type Output = Q;
    fn mul(self, o: Q) -> Q {
        // cross-reduce first to keep the numbers small
        let g1 = gcd(self.n, o.d).max(1);
        let g2 = gcd(o.n, self.d).max(1);
        let n = ck((self.n / g1).checked_mul(o.n / g2), "mul");
        let d = ck((self.d / g2).checked_mul(o.d / g1), "mul");
        Q::new(n, d)
    }
}
impl Div for Q {
    type Output = Q;
    fn div(self, o: Q) -> Q {
        assert!(o.n != 0, "rational division by zero");
        self * Q::new(o.d, o.n)
    }
}

impl PartialOrd for Q {
    fn partial_cmp(&self, o: &Q) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}
impl Ord for Q {
    fn cmp(&self, o: &Q) -> Ordering {
        let a = ck(self.n.checked_mul(o.d), "cmp");
        let b = ck(o.n.checked_mul(self.d), "cmp");
        a.cmp(&b)
    }
}

impl fmt::Display for Q {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.d == 1 {
            write!(f, "{}", self.n)
        } else {
            write!(f, "{}/{}", self.n, self.d)
        }
    }
}
