//! Exact rationals for the cover: cell coordinates, logits of the saddle
//! search, the exact cover check and command-line arguments. Only i128
//! arithmetic; every value the programs form stays far inside the range
//! (denominators at most a few times 2^40), and the release profile keeps
//! overflow checks on, so an overflow is a panic, never a wrap. A panic in a
//! worker thread or in the cover check refuses the run (src/cover.rs).

use std::cmp::Ordering;
use std::fmt;

fn gcd(a: i128, b: i128) -> i128 {
    let (mut a, mut b) = (a.abs(), b.abs());
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

/// A rational n/d in lowest terms with d > 0.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Q {
    pub n: i128,
    pub d: i128,
}

impl Q {
    pub fn new(n: i128, d: i128) -> Q {
        assert!(d != 0, "zero denominator");
        let s = if d < 0 { -1 } else { 1 };
        let g = gcd(n, d).max(1);
        Q { n: s * n / g, d: s * d / g }
    }
    pub fn int(n: i128) -> Q {
        Q { n, d: 1 }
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
    #[allow(dead_code)]
    pub fn neg(self) -> Q {
        Q { n: -self.n, d: self.d }
    }
    /// (self + o) / 2, exactly.
    pub fn mid(self, o: Q) -> Q {
        let s = self.add(o);
        Q::new(s.n, s.d * 2)
    }
    pub fn is_zero(self) -> bool {
        self.n == 0
    }
    /// The largest integer <= self.
    pub fn floor(self) -> i128 {
        self.n.div_euclid(self.d)
    }
    pub fn max(self, o: Q) -> Q {
        if self >= o {
            self
        } else {
            o
        }
    }
    pub fn min(self, o: Q) -> Q {
        if self <= o {
            self
        } else {
            o
        }
    }
    /// Parses "389", "-2", "7.5", "2.83", "-.5", "15/2". Decimals are read
    /// exactly (2.83 is 283/100).
    pub fn parse(s: &str) -> Option<Q> {
        let s = s.trim();
        if let Some((a, b)) = s.split_once('/') {
            let n: i128 = a.trim().parse().ok()?;
            let d: i128 = b.trim().parse().ok()?;
            if d == 0 {
                return None;
            }
            return Some(Q::new(n, d));
        }
        let (neg, body) = match s.strip_prefix('-') {
            Some(r) => (true, r),
            None => (false, s.strip_prefix('+').unwrap_or(s)),
        };
        let (ip, fp) = match body.split_once('.') {
            Some((a, b)) => (a, b),
            None => (body, ""),
        };
        if ip.is_empty() && fp.is_empty() {
            return None;
        }
        if !ip.chars().all(|c| c.is_ascii_digit()) || !fp.chars().all(|c| c.is_ascii_digit()) {
            return None;
        }
        if fp.len() > 18 {
            return None;
        }
        let mut n: i128 = if ip.is_empty() { 0 } else { ip.parse().ok()? };
        let mut d: i128 = 1;
        for ch in fp.chars() {
            n = n * 10 + i128::from(ch as u8 - b'0');
            d *= 10;
        }
        Some(Q::new(if neg { -n } else { n }, d))
    }
}

impl Ord for Q {
    fn cmp(&self, o: &Q) -> Ordering {
        (self.n * o.d).cmp(&(o.n * self.d))
    }
}

impl PartialOrd for Q {
    fn partial_cmp(&self, o: &Q) -> Option<Ordering> {
        Some(self.cmp(o))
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

// The unit tests of this module are in tests/units.rs (q_* tests) and the
// stored exact cases of tests/data/q_cases.txt (tests/functions.rs).
