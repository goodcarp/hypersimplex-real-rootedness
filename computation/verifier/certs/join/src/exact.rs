//! Exact arithmetic for the join: no floating point anywhere in this module.
//!
//! * `Nat`     an unsigned integer of any size (base 10^9 limbs), with add, sub, compare,
//!             multiplication by a small factor and by a power of ten. Enough for decimals.
//! * `Dec`     an exact decimal number  (-1)^neg * mant * 10^exp.  Every number printed in a
//!             transcript (ball midpoints and radii, the CSV margins) and every threshold the
//!             copy states is a decimal, so comparisons between them are exact.
//! * `Ball`    a printed Arb ball [mid +/- rad], read as the closed set [mid - rad, mid + rad]
//!             of exact decimals.  `Ball::below(t)` is true iff mid + rad < t, `above(t)` iff
//!             mid - rad > t: the certain comparisons of the copy (L.14, "for Arb balls, x<y
//!             ... true only when they hold for every pair of points").
//! * `Rat`     an exact rational on i128, always reduced, denominator > 0.  Every operation is
//!             checked: an overflow is a refusal, never a wrong answer.  Used for ratio bands,
//!             radii and the cover arithmetic (all small numbers).

use std::cmp::Ordering;
use std::fmt;

/// A refusal: the program stops with a nonzero exit and this message.
#[derive(Debug, Clone)]
pub struct Refuse(pub String);

pub type R<T> = Result<T, Refuse>;

pub fn refuse<T>(msg: impl Into<String>) -> R<T> {
    Err(Refuse(msg.into()))
}

pub fn need(ok: bool, msg: impl FnOnce() -> String) -> R<()> {
    if ok {
        Ok(())
    } else {
        Err(Refuse(msg()))
    }
}

// ----------------------------------------------------------------------------------------------
// Nat
// ----------------------------------------------------------------------------------------------

const BASE: u64 = 1_000_000_000;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Nat {
    limbs: Vec<u32>, // little endian, base 10^9, no high zero limbs (zero = empty)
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
    pub fn is_zero(&self) -> bool {
        self.limbs.is_empty()
    }
    /// From a nonempty string of ASCII digits.
    pub fn from_digits(s: &str) -> Option<Nat> {
        if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) {
            return None;
        }
        let bytes = s.as_bytes();
        let mut limbs = Vec::new();
        let mut end = bytes.len();
        while end > 0 {
            let start = end.saturating_sub(9);
            let mut v: u32 = 0;
            for &b in &bytes[start..end] {
                v = v * 10 + (b - b'0') as u32;
            }
            limbs.push(v);
            end = start;
        }
        Some(Nat { limbs }.trim())
    }
    pub fn from_u64(mut v: u64) -> Nat {
        let mut limbs = Vec::new();
        while v > 0 {
            limbs.push((v % BASE) as u32);
            v /= BASE;
        }
        Nat { limbs }
    }
    pub fn cmp_nat(&self, o: &Nat) -> Ordering {
        if self.limbs.len() != o.limbs.len() {
            return self.limbs.len().cmp(&o.limbs.len());
        }
        for i in (0..self.limbs.len()).rev() {
            match self.limbs[i].cmp(&o.limbs[i]) {
                Ordering::Equal => continue,
                x => return x,
            }
        }
        Ordering::Equal
    }
    pub fn add(&self, o: &Nat) -> Nat {
        let n = self.limbs.len().max(o.limbs.len());
        let mut out = Vec::with_capacity(n + 1);
        let mut carry = 0u64;
        for i in 0..n {
            let a = *self.limbs.get(i).unwrap_or(&0) as u64;
            let b = *o.limbs.get(i).unwrap_or(&0) as u64;
            let s = a + b + carry;
            out.push((s % BASE) as u32);
            carry = s / BASE;
        }
        if carry > 0 {
            out.push(carry as u32);
        }
        Nat { limbs: out }.trim()
    }
    /// self - o, requires self >= o.
    pub fn sub(&self, o: &Nat) -> Nat {
        assert!(self.cmp_nat(o) != Ordering::Less, "Nat::sub underflow");
        let mut out = Vec::with_capacity(self.limbs.len());
        let mut borrow = 0i64;
        for i in 0..self.limbs.len() {
            let a = self.limbs[i] as i64;
            let b = *o.limbs.get(i).unwrap_or(&0) as i64;
            let mut d = a - b - borrow;
            if d < 0 {
                d += BASE as i64;
                borrow = 1;
            } else {
                borrow = 0;
            }
            out.push(d as u32);
        }
        assert!(borrow == 0);
        Nat { limbs: out }.trim()
    }
    pub fn mul_small(&self, m: u32) -> Nat {
        let mut out = Vec::with_capacity(self.limbs.len() + 1);
        let mut carry = 0u64;
        for &l in &self.limbs {
            let p = l as u64 * m as u64 + carry;
            out.push((p % BASE) as u32);
            carry = p / BASE;
        }
        while carry > 0 {
            out.push((carry % BASE) as u32);
            carry /= BASE;
        }
        Nat { limbs: out }.trim()
    }
    pub fn mul_pow10(&self, e: u32) -> Nat {
        if self.is_zero() {
            return Nat::zero();
        }
        let whole = (e / 9) as usize;
        let rest = e % 9;
        let mut limbs = vec![0u32; whole];
        limbs.extend_from_slice(&self.limbs);
        let n = Nat { limbs };
        n.mul_small(10u32.pow(rest))
    }
    pub fn to_digits(&self) -> String {
        if self.is_zero() {
            return "0".to_string();
        }
        let mut s = format!("{}", self.limbs[self.limbs.len() - 1]);
        for i in (0..self.limbs.len() - 1).rev() {
            s.push_str(&format!("{:09}", self.limbs[i]));
        }
        s
    }
}

// ----------------------------------------------------------------------------------------------
// Dec
// ----------------------------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct Dec {
    neg: bool, // never true when mant is zero
    mant: Nat,
    exp: i64,
}

impl Dec {
    pub fn zero() -> Dec {
        Dec { neg: false, mant: Nat::zero(), exp: 0 }
    }
    pub fn from_i64(v: i64) -> Dec {
        Dec { neg: v < 0, mant: Nat::from_u64(v.unsigned_abs()), exp: 0 }
    }
    fn norm(mut self) -> Dec {
        if self.mant.is_zero() {
            self.neg = false;
            self.exp = 0;
        }
        self
    }
    /// Strict grammar:  -? ( D+ ( '.' D* )? | '.' D+ ) ( [eE] [+-]? D{1,6} )?
    /// No blanks, no '+' sign on the number, no inf/nan.  Exact.
    pub fn parse(s: &str) -> Option<Dec> {
        let (neg, body) = match s.strip_prefix('-') {
            Some(r) => (true, r),
            None => (false, s),
        };
        let (num, ex) = match body.find(|c| c == 'e' || c == 'E') {
            Some(i) => (&body[..i], Some(&body[i + 1..])),
            None => (body, None),
        };
        let mut exp: i64 = 0;
        if let Some(e) = ex {
            let (esign, edigits) = if let Some(r) = e.strip_prefix('-') {
                (-1i64, r)
            } else if let Some(r) = e.strip_prefix('+') {
                (1, r)
            } else {
                (1, e)
            };
            if edigits.is_empty() || edigits.len() > 6 || !edigits.bytes().all(|b| b.is_ascii_digit()) {
                return None;
            }
            exp = esign * edigits.parse::<i64>().ok()?;
        }
        let (ip, fp) = match num.find('.') {
            Some(i) => (&num[..i], &num[i + 1..]),
            None => (num, ""),
        };
        if ip.is_empty() && fp.is_empty() {
            return None;
        }
        if !ip.bytes().all(|b| b.is_ascii_digit()) || !fp.bytes().all(|b| b.is_ascii_digit()) {
            return None;
        }
        if num.matches('.').count() > 1 {
            return None;
        }
        let digits = format!("{}{}", ip, fp);
        let mant = Nat::from_digits(&digits)?;
        exp -= fp.len() as i64;
        Some(Dec { neg, mant, exp }.norm())
    }
    pub fn is_zero(&self) -> bool {
        self.mant.is_zero()
    }
    pub fn is_neg(&self) -> bool {
        self.neg
    }
    pub fn is_pos(&self) -> bool {
        !self.neg && !self.mant.is_zero()
    }
    /// The two mantissas brought to the common (smaller) exponent.
    fn align(&self, o: &Dec) -> (Nat, Nat, i64) {
        let e = self.exp.min(o.exp);
        let a = self.mant.mul_pow10((self.exp - e) as u32);
        let b = o.mant.mul_pow10((o.exp - e) as u32);
        (a, b, e)
    }
    pub fn neg(&self) -> Dec {
        Dec { neg: !self.neg, mant: self.mant.clone(), exp: self.exp }.norm()
    }
    pub fn add(&self, o: &Dec) -> Dec {
        if self.is_zero() {
            return o.clone();
        }
        if o.is_zero() {
            return self.clone();
        }
        let (a, b, e) = self.align(o);
        if self.neg == o.neg {
            return Dec { neg: self.neg, mant: a.add(&b), exp: e }.norm();
        }
        match a.cmp_nat(&b) {
            Ordering::Equal => Dec::zero(),
            Ordering::Greater => Dec { neg: self.neg, mant: a.sub(&b), exp: e }.norm(),
            Ordering::Less => Dec { neg: o.neg, mant: b.sub(&a), exp: e }.norm(),
        }
    }
    pub fn sub(&self, o: &Dec) -> Dec {
        self.add(&o.neg())
    }
    pub fn cmp_dec(&self, o: &Dec) -> Ordering {
        let d = self.sub(o);
        if d.is_zero() {
            Ordering::Equal
        } else if d.neg {
            Ordering::Less
        } else {
            Ordering::Greater
        }
    }
    pub fn lt(&self, o: &Dec) -> bool {
        self.cmp_dec(o) == Ordering::Less
    }
    pub fn gt(&self, o: &Dec) -> bool {
        self.cmp_dec(o) == Ordering::Greater
    }
    /// Exact decimal text (no exponent), e.g. "0.00039966" or "-0.19468".
    pub fn exact_string(&self) -> String {
        let digits = self.mant.to_digits();
        let sign = if self.neg { "-" } else { "" };
        if self.exp >= 0 {
            if self.is_zero() {
                return "0".into();
            }
            return format!("{}{}{}", sign, digits, "0".repeat(self.exp as usize));
        }
        let fl = (-self.exp) as usize;
        if digits.len() > fl {
            let (a, b) = digits.split_at(digits.len() - fl);
            format!("{}{}.{}", sign, a, b)
        } else {
            format!("{}0.{}{}", sign, "0".repeat(fl - digits.len()), digits)
        }
    }
    /// For display only: the number truncated toward zero to `sig` significant digits,
    /// in scientific notation. Never used in a decision.
    pub fn approx(&self, sig: usize) -> String {
        if self.is_zero() {
            return "0".into();
        }
        let digits = self.mant.to_digits();
        let e10 = digits.len() as i64 - 1 + self.exp;
        let take: String = digits.chars().take(sig).collect();
        let (a, b) = take.split_at(1);
        let sign = if self.neg { "-" } else { "" };
        if b.is_empty() {
            format!("{}{}e{}", sign, a, e10)
        } else {
            format!("{}{}.{}e{}", sign, a, b, e10)
        }
    }
}

impl fmt::Display for Dec {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.exact_string())
    }
}

/// A threshold typed in this program from the copy (always a valid decimal).
pub fn d(s: &str) -> Dec {
    Dec::parse(s).unwrap_or_else(|| panic!("bad typed decimal {:?}", s))
}

// ----------------------------------------------------------------------------------------------
// Ball
// ----------------------------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct Ball {
    pub text: String,
    pub mid: Dec,
    pub rad: Dec,
}

impl Ball {
    /// Parse the text between and including the brackets: "[mid +/- rad]" or "[+/- rad]".
    /// Both numbers must be finite decimals (inf and nan are refused by the grammar), rad >= 0.
    pub fn parse(s: &str) -> Option<Ball> {
        let inner = s.strip_prefix('[')?.strip_suffix(']')?;
        let (mid_s, rad_s) = if let Some(r) = inner.strip_prefix("+/- ") {
            ("0", r)
        } else {
            let i = inner.find(" +/- ")?;
            (&inner[..i], &inner[i + 5..])
        };
        let mid = Dec::parse(mid_s)?;
        let rad = Dec::parse(rad_s)?;
        if rad.is_neg() {
            return None;
        }
        Some(Ball { text: s.to_string(), mid, rad })
    }
    pub fn lo(&self) -> Dec {
        self.mid.sub(&self.rad)
    }
    pub fn hi(&self) -> Dec {
        self.mid.add(&self.rad)
    }
    /// Certainly below t: every point of the ball is < t.
    pub fn below(&self, t: &Dec) -> bool {
        self.hi().lt(t)
    }
    /// Certainly above t: every point of the ball is > t.
    pub fn above(&self, t: &Dec) -> bool {
        self.lo().gt(t)
    }
}

/// Every bracketed ball "[...]" in a piece of text, in order. A '[' without its ']' or a
/// bracketed text that is not a finite ball is a refusal.
pub fn balls_in(text: &str, what: &str) -> R<Vec<Ball>> {
    let mut out = Vec::new();
    let mut rest = text;
    while let Some(i) = rest.find('[') {
        let after = &rest[i..];
        let j = match after.find(']') {
            Some(j) => j,
            None => return refuse(format!("{}: unclosed '[' in {:?}", what, text)),
        };
        let piece = &after[..=j];
        if piece[1..].contains('[') {
            return refuse(format!("{}: nested '[' in {:?}", what, piece));
        }
        match Ball::parse(piece) {
            Some(b) => out.push(b),
            None => return refuse(format!("{}: {:?} is not a finite ball", what, piece)),
        }
        rest = &after[j + 1..];
    }
    if rest.contains(']') {
        return refuse(format!("{}: stray ']' in {:?}", what, text));
    }
    Ok(out)
}

// ----------------------------------------------------------------------------------------------
// Rat (i128, checked)
// ----------------------------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rat {
    num: i128,
    den: i128, // > 0, gcd(num, den) = 1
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

fn ovf<T>(x: Option<T>, what: &str) -> R<T> {
    match x {
        Some(v) => Ok(v),
        None => refuse(format!("exact rational overflow in {}", what)),
    }
}

impl Rat {
    pub fn new(num: i128, den: i128) -> R<Rat> {
        need(den != 0, || "rational with zero denominator".into())?;
        let g = gcd(num, den);
        let (mut n, mut q) = (num / g, den / g);
        if q < 0 {
            n = ovf(n.checked_neg(), "new")?;
            q = ovf(q.checked_neg(), "new")?;
        }
        Ok(Rat { num: n, den: q })
    }
    pub fn int(v: i64) -> Rat {
        Rat { num: v as i128, den: 1 }
    }
    pub fn num(&self) -> i128 {
        self.num
    }
    pub fn den(&self) -> i128 {
        self.den
    }
    pub fn add(&self, o: &Rat) -> R<Rat> {
        let a = ovf(self.num.checked_mul(o.den), "add")?;
        let b = ovf(o.num.checked_mul(self.den), "add")?;
        Rat::new(ovf(a.checked_add(b), "add")?, ovf(self.den.checked_mul(o.den), "add")?)
    }
    pub fn sub(&self, o: &Rat) -> R<Rat> {
        let a = ovf(self.num.checked_mul(o.den), "sub")?;
        let b = ovf(o.num.checked_mul(self.den), "sub")?;
        Rat::new(ovf(a.checked_sub(b), "sub")?, ovf(self.den.checked_mul(o.den), "sub")?)
    }
    pub fn mul(&self, o: &Rat) -> R<Rat> {
        Rat::new(ovf(self.num.checked_mul(o.num), "mul")?, ovf(self.den.checked_mul(o.den), "mul")?)
    }
    pub fn cmp_rat(&self, o: &Rat) -> R<Ordering> {
        let a = ovf(self.num.checked_mul(o.den), "cmp")?;
        let b = ovf(o.num.checked_mul(self.den), "cmp")?;
        Ok(a.cmp(&b))
    }
    pub fn lt(&self, o: &Rat) -> R<bool> {
        Ok(self.cmp_rat(o)? == Ordering::Less)
    }
    pub fn le(&self, o: &Rat) -> R<bool> {
        Ok(self.cmp_rat(o)? != Ordering::Greater)
    }
    pub fn is_zero(&self) -> bool {
        self.num == 0
    }
    pub fn is_neg(&self) -> bool {
        self.num < 0
    }
    /// floor(k * self) for an integer k >= 0, exactly.
    pub fn floor_times(&self, k: i64) -> R<i64> {
        let p = ovf(self.num.checked_mul(k as i128), "floor")?;
        let f = p.div_euclid(self.den);
        ovf(i64::try_from(f).ok(), "floor")
    }
    /// ceil(k * self) for an integer k >= 0, exactly.
    pub fn ceil_times(&self, k: i64) -> R<i64> {
        let p = ovf(self.num.checked_mul(k as i128), "ceil")?;
        let f = -((-p).div_euclid(self.den));
        ovf(i64::try_from(f).ok(), "ceil")
    }
    /// Strict canonical text:  -?P  or  -?P/Q  with P, Q decimal digit strings without
    /// leading zeros (P may be "0"), Q >= 2 and gcd(P, Q) = 1.  This is the form in which the
    /// transcripts print ratio bands and radii (Python's Fraction).
    pub fn parse_canonical(s: &str) -> Option<Rat> {
        let (neg, body) = match s.strip_prefix('-') {
            Some(r) => (true, r),
            None => (false, s),
        };
        let digits_ok = |t: &str| {
            !t.is_empty() && t.len() <= 18 && t.bytes().all(|b| b.is_ascii_digit()) && (t == "0" || !t.starts_with('0'))
        };
        let (ps, qs) = match body.find('/') {
            Some(i) => (&body[..i], Some(&body[i + 1..])),
            None => (body, None),
        };
        if !digits_ok(ps) {
            return None;
        }
        let p: i128 = ps.parse().ok()?;
        if neg && p == 0 {
            return None; // "-0" is not canonical
        }
        let p = if neg { -p } else { p };
        match qs {
            None => Some(Rat { num: p, den: 1 }),
            Some(qs) => {
                if !digits_ok(qs) {
                    return None;
                }
                let q: i128 = qs.parse().ok()?;
                if q < 2 || gcd(p, q) != 1 {
                    return None;
                }
                Some(Rat { num: p, den: q })
            }
        }
    }
}

impl fmt::Display for Rat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.den == 1 {
            write!(f, "{}", self.num)
        } else {
            write!(f, "{}/{}", self.num, self.den)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn decimals() {
        let a = d("0.419107339260124453008308361");
        let r = d("4.49e-28");
        let hi = a.add(&r);
        assert_eq!(hi.exact_string(), "0.419107339260124453008308361449");
        assert_eq!(a.sub(&r).exact_string(), "0.419107339260124453008308360551");
        assert!(hi.lt(&d("0.425")));
        assert!(d("8.49642061e-5").gt(&d(".0000849642")));
        assert!(!d("8.49642061e-5").gt(&d(".0000849642061")));
        assert!(d("-0.194685479576469124008829539873").lt(&d("-.19468")));
        assert!(Dec::parse("inf").is_none());
        assert!(Dec::parse("nan").is_none());
        assert!(Dec::parse("1e").is_none());
        assert!(Dec::parse(".").is_none());
        assert!(Dec::parse("1.2.3").is_none());
        assert!(Dec::parse("+1").is_none());
        assert_eq!(d("1.318000e-34").exact_string(), "0.0000000000000000000000000000000001318000");
        assert!(d("0e5").is_zero());
        assert!(!d("-0.0").is_neg());
    }
    #[test]
    fn balls() {
        let b = Ball::parse("[0.000399666196 +/- 7.22e-14]").unwrap();
        assert!(b.above(&d(".00039966")));
        assert!(!b.above(&d("0.000399666196")));
        assert!(Ball::parse("[inf +/- 1]").is_none());
        assert!(Ball::parse("[1 +/- inf]").is_none());
        assert!(Ball::parse("[1 +/- -1]").is_none());
        assert!(Ball::parse("[+/- 1.5e-3]").unwrap().lo().lt(&Dec::zero()));
        let v = balls_in("a [1 +/- 0.1] b [2 +/- 0.2]", "t").unwrap();
        assert_eq!(v.len(), 2);
        assert!(balls_in("a [inf] b", "t").is_err());
        assert!(balls_in("a [1 +/- 0.1", "t").is_err());
    }
    #[test]
    fn rationals() {
        let r = Rat::parse_canonical("283/100").unwrap();
        assert_eq!(r.mul(&r).unwrap(), Rat::new(80089, 10000).unwrap());
        assert!(Rat::parse_canonical("4/2").is_none());
        assert!(Rat::parse_canonical("02").is_none());
        assert!(Rat::parse_canonical("-0").is_none());
        assert_eq!(Rat::parse_canonical("-56/25").unwrap(), Rat::new(-56, 25).unwrap());
        let h = Rat::parse_canonical("11/2").unwrap();
        assert_eq!(h.floor_times(129).unwrap(), 709);
        assert_eq!(h.ceil_times(129).unwrap(), 710);
        assert_eq!(h.ceil_times(130).unwrap(), 715);
        assert_eq!(h.floor_times(130).unwrap(), 715);
    }
}
