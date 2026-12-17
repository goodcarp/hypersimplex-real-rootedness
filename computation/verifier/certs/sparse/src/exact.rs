//! Exact nonnegative decimal rationals, for the cover check and for printing.
//!
//! A `Dec` is N / 10^s with N a natural number of any size (`Nat`, base 2^32
//! limbs) and s >= 0. Every number the cover check meets is of this form:
//! ratio-slab ends are hundredths, ranks are integers, omega-cell ends are
//! i/128 = i * 78125 / 10^7, and a w-cell end is an MPFR number (a dyadic
//! rational, whose decimal expansion is finite). Nothing here rounds: sums,
//! differences and comparisons are exact. This module does not use the
//! interval layer's arithmetic; it reads an MPFR number only through
//! `float_to_dec`, which returns the number's exact decimal expansion and
//! checks that it is exact (the expansion rounded down and rounded up agree).

use ivl::{Float, Interval, Rnd};
use std::cmp::Ordering;

/// A natural number, little-endian base 2^32, with no high zero limbs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Nat {
    limbs: Vec<u32>,
}

impl Nat {
    pub fn zero() -> Nat {
        Nat { limbs: Vec::new() }
    }

    fn trim(mut self) -> Nat {
        while let Some(&0) = self.limbs.last() {
            self.limbs.pop();
        }
        self
    }

    pub fn from_u128(mut v: u128) -> Nat {
        let mut limbs = Vec::new();
        while v > 0 {
            limbs.push((v & 0xffff_ffff) as u32);
            v >>= 32;
        }
        Nat { limbs }
    }

    pub fn is_zero(&self) -> bool {
        self.limbs.is_empty()
    }

    /// The natural number written in decimal digits (no sign, no point).
    /// None if `s` is empty or has a character other than 0-9.
    pub fn from_decimal_digits(s: &str) -> Option<Nat> {
        if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) {
            return None;
        }
        let mut n = Nat::zero();
        for chunk in s.as_bytes().chunks(9) {
            let mut v: u32 = 0;
            for &b in chunk {
                v = v * 10 + (b - b'0') as u32;
            }
            n = n.mul_small(10u32.pow(chunk.len() as u32)).add(&Nat::from_u128(v as u128));
        }
        Some(n)
    }

    pub fn add(&self, o: &Nat) -> Nat {
        let n = self.limbs.len().max(o.limbs.len());
        let mut out = Vec::with_capacity(n + 1);
        let mut carry: u64 = 0;
        for i in 0..n {
            let a = *self.limbs.get(i).unwrap_or(&0) as u64;
            let b = *o.limbs.get(i).unwrap_or(&0) as u64;
            let s = a + b + carry;
            out.push((s & 0xffff_ffff) as u32);
            carry = s >> 32;
        }
        if carry > 0 {
            out.push(carry as u32);
        }
        Nat { limbs: out }.trim()
    }

    /// self - o, or None if o > self.
    pub fn sub(&self, o: &Nat) -> Option<Nat> {
        if self.cmp_nat(o) == Ordering::Less {
            return None;
        }
        let mut out = Vec::with_capacity(self.limbs.len());
        let mut borrow: i64 = 0;
        for i in 0..self.limbs.len() {
            let a = self.limbs[i] as i64;
            let b = *o.limbs.get(i).unwrap_or(&0) as i64;
            let mut d = a - b - borrow;
            if d < 0 {
                d += 1 << 32;
                borrow = 1;
            } else {
                borrow = 0;
            }
            out.push(d as u32);
        }
        debug_assert!(borrow == 0);
        Some(Nat { limbs: out }.trim())
    }

    pub fn mul_small(&self, m: u32) -> Nat {
        let mut out = Vec::with_capacity(self.limbs.len() + 1);
        let mut carry: u64 = 0;
        for &l in &self.limbs {
            let p = l as u64 * m as u64 + carry;
            out.push((p & 0xffff_ffff) as u32);
            carry = p >> 32;
        }
        if carry > 0 {
            out.push(carry as u32);
        }
        Nat { limbs: out }.trim()
    }

    /// self * 10^k.
    pub fn mul_pow10(&self, mut k: u32) -> Nat {
        let mut r = self.clone();
        while k >= 9 {
            r = r.mul_small(1_000_000_000);
            k -= 9;
        }
        if k > 0 {
            r = r.mul_small(10u32.pow(k));
        }
        r
    }

    /// (self / m, self % m) for a small divisor m > 0.
    pub fn divrem_small(&self, m: u32) -> (Nat, u32) {
        assert!(m > 0);
        let mut out = vec![0u32; self.limbs.len()];
        let mut rem: u64 = 0;
        for i in (0..self.limbs.len()).rev() {
            let cur = (rem << 32) | self.limbs[i] as u64;
            out[i] = (cur / m as u64) as u32;
            rem = cur % m as u64;
        }
        (Nat { limbs: out }.trim(), rem as u32)
    }

    pub fn cmp_nat(&self, o: &Nat) -> Ordering {
        if self.limbs.len() != o.limbs.len() {
            return self.limbs.len().cmp(&o.limbs.len());
        }
        for i in (0..self.limbs.len()).rev() {
            if self.limbs[i] != o.limbs[i] {
                return self.limbs[i].cmp(&o.limbs[i]);
            }
        }
        Ordering::Equal
    }

    /// Decimal digits, "0" for zero.
    pub fn to_decimal(&self) -> String {
        if self.is_zero() {
            return "0".to_string();
        }
        let mut parts: Vec<u32> = Vec::new();
        let mut n = self.clone();
        while !n.is_zero() {
            let (q, r) = n.divrem_small(1_000_000_000);
            parts.push(r);
            n = q;
        }
        let mut s = format!("{}", parts[parts.len() - 1]);
        for p in parts.iter().rev().skip(1) {
            s.push_str(&format!("{:09}", p));
        }
        s
    }
}

/// An exact nonnegative decimal rational n / 10^s.
#[derive(Clone, Debug)]
pub struct Dec {
    n: Nat,
    s: u32,
}

impl Dec {
    pub fn zero() -> Dec {
        Dec { n: Nat::zero(), s: 0 }
    }

    pub fn from_u128(v: u128) -> Dec {
        Dec { n: Nat::from_u128(v), s: 0 }
    }

    /// v / 10^s.
    pub fn from_scaled(v: u128, s: u32) -> Dec {
        Dec { n: Nat::from_u128(v), s }
    }

    /// An exact decimal "123", "123.456", ".5" (no sign, no exponent).
    pub fn parse(t: &str) -> Option<Dec> {
        let (ip, fp) = match t.split_once('.') {
            Some((a, b)) => (a, b),
            None => (t, ""),
        };
        if ip.is_empty() && fp.is_empty() {
            return None;
        }
        let digits = format!("{}{}", ip, fp);
        let n = Nat::from_decimal_digits(if digits.is_empty() { "0" } else { &digits })?;
        Some(Dec { n, s: fp.len() as u32 })
    }

    fn scaled_to(&self, s: u32) -> Nat {
        debug_assert!(s >= self.s);
        self.n.mul_pow10(s - self.s)
    }

    pub fn add(&self, o: &Dec) -> Dec {
        let s = self.s.max(o.s);
        Dec { n: self.scaled_to(s).add(&o.scaled_to(s)), s }
    }

    /// self - o, or None if o > self.
    pub fn sub(&self, o: &Dec) -> Option<Dec> {
        let s = self.s.max(o.s);
        Some(Dec { n: self.scaled_to(s).sub(&o.scaled_to(s))?, s })
    }

    /// |self - o|.
    pub fn abs_diff(&self, o: &Dec) -> Dec {
        match self.sub(o) {
            Some(d) => d,
            None => o.sub(self).expect("one of the two differences is nonnegative"),
        }
    }

    /// self * 10^k.
    pub fn mul_pow10(&self, k: u32) -> Dec {
        Dec { n: self.n.mul_pow10(k), s: self.s }
    }

    /// self / 2, exact (n * 5 / 10^(s+1)).
    pub fn half(&self) -> Dec {
        Dec { n: self.n.mul_small(5), s: self.s + 1 }
    }

    pub fn cmp_dec(&self, o: &Dec) -> Ordering {
        let s = self.s.max(o.s);
        self.scaled_to(s).cmp_nat(&o.scaled_to(s))
    }

    pub fn eq_dec(&self, o: &Dec) -> bool {
        self.cmp_dec(o) == Ordering::Equal
    }

    pub fn lt_dec(&self, o: &Dec) -> bool {
        self.cmp_dec(o) == Ordering::Less
    }

    pub fn le_dec(&self, o: &Dec) -> bool {
        self.cmp_dec(o) != Ordering::Greater
    }

    pub fn is_zero(&self) -> bool {
        self.n.is_zero()
    }

    /// The exact value as a plain decimal string ("12.5", "0.0625", "3").
    pub fn to_plain(&self) -> String {
        let d = self.n.to_decimal();
        if self.s == 0 {
            return d;
        }
        let s = self.s as usize;
        let (ip, fp) = if d.len() > s {
            (d[..d.len() - s].to_string(), d[d.len() - s..].to_string())
        } else {
            ("0".to_string(), format!("{}{}", "0".repeat(s - d.len()), d))
        };
        let fp = fp.trim_end_matches('0');
        if fp.is_empty() {
            ip
        } else {
            format!("{}.{}", ip, fp)
        }
    }

    /// `digits` significant digits in the form "d.ddd...e+E", rounded in the
    /// direction `dir`: Down gives a number <= self, Up a number >= self,
    /// Nearest (half up) the nearest. "0" for zero.
    pub fn to_sci(&self, digits: usize, dir: Round) -> String {
        if self.is_zero() {
            return "0".to_string();
        }
        let all = self.n.to_decimal();
        // value = all * 10^(-s); decimal exponent of the leading digit:
        let lead_exp = all.len() as i64 - 1 - self.s as i64;
        let digits = digits.max(1);
        let (mut keep, rest): (Vec<u8>, &str) = if all.len() > digits {
            (all[..digits].bytes().map(|b| b - b'0').collect(), &all[digits..])
        } else {
            let mut v: Vec<u8> = all.bytes().map(|b| b - b'0').collect();
            v.resize(digits, 0);
            (v, "")
        };
        let rest_nonzero = rest.bytes().any(|b| b != b'0');
        let bump = match dir {
            Round::Down => false,
            Round::Up => rest_nonzero,
            Round::Nearest => rest.as_bytes().first().map(|&b| b >= b'5').unwrap_or(false),
        };
        let mut e = lead_exp;
        if bump {
            let mut i = keep.len();
            loop {
                if i == 0 {
                    keep.insert(0, 1);
                    keep.pop();
                    e += 1;
                    break;
                }
                i -= 1;
                if keep[i] == 9 {
                    keep[i] = 0;
                } else {
                    keep[i] += 1;
                    break;
                }
            }
        }
        let mut out = String::new();
        out.push((b'0' + keep[0]) as char);
        if keep.len() > 1 {
            out.push('.');
            for &d in &keep[1..] {
                out.push((b'0' + d) as char);
            }
        }
        out.push_str(&format!("e{:+}", e));
        out
    }
}

/// Reads back a nonnegative "d.ddd...e+E" or "0" (the output of `to_sci`) as
/// an exact Dec. None for anything else.
pub fn parse_sci(t: &str) -> Option<Dec> {
    if t == "0" {
        return Some(Dec::zero());
    }
    let (mant, ex) = t.split_once('e')?;
    let e: i64 = ex.parse().ok()?;
    let (ip, fp) = match mant.split_once('.') {
        Some((a, b)) => (a, b),
        None => (mant, ""),
    };
    if ip.len() != 1 {
        return None;
    }
    let nat = Nat::from_decimal_digits(&format!("{}{}", ip, fp))?;
    // value = (ip.fp) * 10^e = nat * 10^(e - len(fp))
    let shift = e - fp.len() as i64;
    Some(if shift >= 0 {
        Dec { n: nat.mul_pow10(shift as u32), s: 0 }
    } else {
        Dec { n: nat, s: (-shift) as u32 }
    })
}

/// Rounding direction for `Dec::to_sci`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Round {
    Down,
    Up,
    Nearest,
}

/// Largest number of significant digits `float_to_dec` will request.
pub const MAX_EXACT_DIGITS: usize = 200_000;

/// The exact decimal value of a finite nonnegative MPFR number, or None if
/// it is negative, NaN, infinite, or needs more than MAX_EXACT_DIGITS
/// significant digits. The expansion is read with mpfr_get_str rounded down
/// and rounded up; when the two agree, the number equals that decimal
/// exactly. The digit count starts at prec + 40 and doubles until they agree.
pub fn float_to_dec(x: &Float) -> Option<Dec> {
    if !x.is_finite() {
        return None;
    }
    if x.is_zero() {
        return Some(Dec::zero());
    }
    if x.sign() != Some(Ordering::Greater) {
        return None;
    }
    let mut n = x.prec() as usize + 40;
    while n <= MAX_EXACT_DIGITS {
        let a = x.to_decimal_parts(n, Rnd::Down)?;
        let b = x.to_decimal_parts(n, Rnd::Up)?;
        if a == b {
            let (neg, digits, e) = a;
            if neg {
                return None;
            }
            // value = 0.DIGITS * 10^e = DIGITS * 10^(e - len)
            let nat = Nat::from_decimal_digits(&digits)?;
            let shift = e - digits.len() as i64;
            return Some(if shift >= 0 {
                Dec { n: nat.mul_pow10(shift as u32), s: 0 }
            } else {
                Dec { n: nat, s: (-shift) as u32 }
            });
        }
        n *= 2;
    }
    None
}

/// The exact value of a point interval (see `float_to_dec`); None if the
/// interval is not a point or the value is not convertible.
pub fn point_to_dec(x: &Interval) -> Option<Dec> {
    if !x.is_point() {
        return None;
    }
    let (l, _) = x.endpoints()?;
    float_to_dec(l)
}

/// The exact lower and upper ends of a defined interval with nonnegative ends.
pub fn ends_to_dec(x: &Interval) -> Option<(Dec, Dec)> {
    let (l, h) = x.endpoints()?;
    Some((float_to_dec(l)?, float_to_dec(h)?))
}
