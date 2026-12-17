//! Exact rationals on i128 for the bookkeeping of cells and constants.
//!
//! Every cell end, every constant of the copy (0.54, 33/200, 23/24, ...),
//! every bisection point is held here EXACTLY. An i128 overflow panics
//! (overflow-checks are on in the release profile); the panic is caught per
//! certificate (`main.rs` run_one), which prints that certificate's REFUSED
//! RESULT line, and the exit status is nonzero. A rational enters interval
//! arithmetic only through `Q::iv`, which rounds outward.

use ivl::Interval;
use std::cmp::Ordering;
use std::fmt;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Q {
    pub n: i128,
    pub d: i128, // > 0, gcd(n, d) = 1
}

fn gcd(mut a: i128, mut b: i128) -> i128 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

impl Q {
    pub fn new(n: i128, d: i128) -> Q {
        assert!(d != 0, "rational with zero denominator");
        let (mut n, mut d) = (n, d);
        if d < 0 {
            n = -n;
            d = -d;
        }
        let g = gcd(n, d);
        if g > 1 {
            n /= g;
            d /= g;
        }
        if n == 0 {
            d = 1;
        }
        Q { n, d }
    }
    pub fn int(n: i64) -> Q {
        Q { n: n as i128, d: 1 }
    }
    pub fn r(n: i64, d: i64) -> Q {
        Q::new(n as i128, d as i128)
    }
    /// The decimal string `s` (digits and at most one '.'), exactly.
    pub fn dec(s: &str) -> Q {
        let (ip, fp) = match s.find('.') {
            Some(k) => (&s[..k], &s[k + 1..]),
            None => (s, ""),
        };
        let mut n: i128 = 0;
        let mut d: i128 = 1;
        for ch in ip.chars().chain(fp.chars()) {
            let v = ch.to_digit(10).expect("decimal digit") as i128;
            n = n * 10 + v;
        }
        for _ in fp.chars() {
            d *= 10;
        }
        Q::new(n, d)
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
        assert!(o.n != 0, "rational division by zero");
        Q::new(self.n * o.d, self.d * o.n)
    }
    pub fn half(self) -> Q {
        Q::new(self.n, self.d * 2)
    }
    pub fn mid(self, o: Q) -> Q {
        self.add(o).half()
    }
    pub fn is_zero(self) -> bool {
        self.n == 0
    }
    pub fn is_pos(self) -> bool {
        self.n > 0
    }
    pub fn max(self, o: Q) -> Q {
        if self.cmp(&o) == Ordering::Less {
            o
        } else {
            self
        }
    }
    pub fn powi(self, e: u32) -> Q {
        let mut r = Q::int(1);
        for _ in 0..e {
            r = r.mul(self);
        }
        r
    }
    /// Outward-rounded enclosure [q D, q U] at `prec` bits.
    pub fn iv(self, prec: u32) -> Interval {
        if let (Ok(n), Ok(d)) = (i64::try_from(self.n), i64::try_from(self.d)) {
            Interval::from_ratio(n, d, prec)
        } else {
            // Integers below 2^127 are read exactly at prec >= 127; at any
            // precision both reads and the division are outward.
            let p = prec.max(128);
            let a = Interval::from_decimal(&self.n.to_string(), p).expect("integer decimal");
            let b = Interval::from_decimal(&self.d.to_string(), p).expect("integer decimal");
            &a / &b
        }
    }
}

impl PartialOrd for Q {
    fn partial_cmp(&self, o: &Q) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}

impl Ord for Q {
    fn cmp(&self, o: &Q) -> Ordering {
        (self.n * o.d).cmp(&(o.n * self.d))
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
