//! Small helpers over the `ivl` layer: exact rational constants, the four
//! certified comparisons, certified margins, the refusal value, and outward
//! printing (including the plain decimal of the RESULT line).
//!
//! Nothing here computes a certified quantity in f64. Every number that enters
//! a comparison is an `ivl::Interval` with outward rounding.

use ivl::Interval;
use std::fmt;

/// Working precision, carried explicitly to every constructor.
#[derive(Clone, Copy, Debug)]
pub struct Ctx {
    pub prec: u32,
}

impl Ctx {
    /// The integer n (a point interval at any precision >= 64; at lower
    /// precision an outward enclosure).
    pub fn int(&self, n: i64) -> Interval {
        Interval::from_i64(n, self.prec)
    }

    /// The rational p/d, outward rounded (p and d held exactly by the layer).
    pub fn q(&self, p: i64, d: i64) -> Interval {
        Interval::from_ratio(p, d, self.prec)
    }

    /// pi, outward rounded (mpfr_const_pi through the layer).
    pub fn pi(&self) -> Interval {
        Interval::pi(self.prec)
    }

    /// e = exp(1), outward rounded (the layer's exp of the point 1).
    pub fn e(&self) -> Interval {
        Interval::one(self.prec).exp()
    }
}

/// The relation a check certifies between its two sides.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rel {
    Lt,
    Gt,
    Le,
    Ge,
}

impl Rel {
    pub fn symbol(self) -> &'static str {
        match self {
            Rel::Lt => "<",
            Rel::Gt => ">",
            Rel::Le => "<=",
            Rel::Ge => ">=",
        }
    }
}

/// Certified comparison: true only if `lhs rel rhs` holds for EVERY real in
/// `lhs` and EVERY real in `rhs`. False if either side is UNDEFINED.
///
/// Lt, Gt: the layer's definite comparisons (lhs.hi < rhs.lo, lhs.lo > rhs.hi).
/// Le: lhs.hi <= rhs.lo, decided as NOT (rhs.lo < lhs.hi) on the exact
///     endpoint points `rhs.lower()` and `lhs.upper()` (the layer's `lt` on two
///     point intervals is an exact comparison of the two MPFR numbers).
/// Ge: lhs.lo >= rhs.hi, by the mirror argument.
pub fn holds(lhs: &Interval, rel: Rel, rhs: &Interval) -> bool {
    if !lhs.is_finite() || !rhs.is_finite() {
        return false;
    }
    match rel {
        Rel::Lt => lhs.lt(rhs),
        Rel::Gt => lhs.gt(rhs),
        Rel::Le => !rhs.lower().lt(&lhs.upper()),
        Rel::Ge => !lhs.lower().lt(&rhs.upper()),
    }
}

/// Exact equality of two enclosures: both defined, and both ends equal as
/// MPFR numbers. Used only by the closing checks, to compare a value the run
/// used with the value the statement of the domain gives.
pub fn same(a: &Interval, b: &Interval) -> bool {
    match (a.endpoints(), b.endpoints()) {
        (Some((al, ah)), Some((bl, bh))) => {
            al.cmp_f(bl) == Some(std::cmp::Ordering::Equal) && ah.cmp_f(bh) == Some(std::cmp::Ordering::Equal)
        }
        _ => false,
    }
}

/// An enclosure whose LOWER end is a certified lower bound, over the whole
/// input, of the slack of the relation: rhs - lhs for Lt/Le, lhs - rhs for
/// Gt/Ge. It is computed from the extreme endpoints (rhs.lo - lhs.hi, or
/// lhs.lo - rhs.hi) by the layer's outward subtraction, so its lower end is
/// rounded down. A positive lower end is the same statement as `holds` for
/// the strict relations.
pub fn margin(lhs: &Interval, rel: Rel, rhs: &Interval) -> Interval {
    match rel {
        Rel::Lt | Rel::Le => &rhs.lower() - &lhs.upper(),
        Rel::Gt | Rel::Ge => &lhs.lower() - &rhs.upper(),
    }
}

/// One named inequality on one cell (or one evaluation).
#[derive(Clone)]
pub struct Check {
    /// short label, e.g. "(S8)" or "line 57"
    pub label: String,
    /// the quantity in words, e.g. "loss3 = c^2 eta3 (1+eta3)"
    pub quantity: String,
    pub lhs: Interval,
    pub rel: Rel,
    pub rhs: Interval,
    /// the threshold as written in the copy, e.g. "1/4"
    pub rhs_text: String,
}

impl Check {
    pub fn new(label: &str, quantity: &str, lhs: Interval, rel: Rel, rhs: Interval, rhs_text: &str) -> Check {
        Check {
            label: label.to_string(),
            quantity: quantity.to_string(),
            lhs,
            rel,
            rhs,
            rhs_text: rhs_text.to_string(),
        }
    }

    pub fn holds(&self) -> bool {
        holds(&self.lhs, self.rel, &self.rhs)
    }

    pub fn margin(&self) -> Interval {
        margin(&self.lhs, self.rel, &self.rhs)
    }
}

/// A failed certification: the program prints this and exits nonzero.
#[derive(Debug, Clone)]
pub struct Refusal {
    pub cell: String,
    pub label: String,
    pub quantity: String,
    pub value: String,
    pub relation: String,
    pub bound: String,
    pub note: String,
}

impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.relation.is_empty() {
            // not about one inequality: the cover, the time limit, a worker
            return write!(
                f,
                "REFUSED: on {}: {}{}",
                self.cell,
                self.quantity,
                if self.note.is_empty() { String::new() } else { format!(" ({})", self.note) }
            );
        }
        write!(
            f,
            "REFUSED: on {}, {} {} is not certified {} {}: its enclosure is {}{}",
            self.cell,
            self.label,
            self.quantity,
            self.relation,
            self.bound,
            self.value,
            if self.note.is_empty() { String::new() } else { format!(" ({})", self.note) }
        )
    }
}

impl Refusal {
    /// The refusal as one line of plain words with no double quote, for the
    /// reason field of the RESULT line.
    pub fn reason(&self) -> String {
        one_line(&format!("{}", self))
    }

    /// A refusal that is not about one inequality (the cover, the time limit,
    /// a worker that stopped).
    pub fn plain(cell: &str, what: &str) -> Refusal {
        Refusal {
            cell: cell.to_string(),
            label: String::new(),
            quantity: what.to_string(),
            value: String::new(),
            relation: String::new(),
            bound: String::new(),
            note: String::new(),
        }
    }
}

/// Replace double quotes by single quotes and line breaks by spaces.
pub fn one_line(s: &str) -> String {
    s.replace('"', "'").replace(['\n', '\r'], " ")
}

/// Require a check; on failure produce a refusal naming the cell and the
/// quantity, with the enclosure printed outward.
pub fn require(cell: &str, ck: &Check) -> Result<(), Refusal> {
    if ck.holds() {
        Ok(())
    } else {
        Err(Refusal {
            cell: cell.to_string(),
            label: ck.label.clone(),
            quantity: ck.quantity.clone(),
            value: show(&ck.lhs, 20),
            relation: ck.rel.symbol().to_string(),
            bound: ck.rhs_text.clone(),
            note: String::new(),
        })
    }
}

/// Outward decimal printing of an enclosure: "[lo,hi]" with lo rounded down and
/// hi rounded up, `digits` significant digits.
pub fn show(x: &Interval, digits: usize) -> String {
    x.to_decimal_string(digits)
}

/// The upper end of an enclosure, printed rounded up.
pub fn show_hi(x: &Interval, digits: usize) -> String {
    let s = x.upper().to_decimal_string(digits);
    // a point prints as "[a,b]" with a <= b; keep the upward-rounded end b
    match s.strip_prefix('[').and_then(|t| t.strip_suffix(']')) {
        Some(t) => match t.split_once(',') {
            Some((_, b)) => b.to_string(),
            None => s,
        },
        None => s,
    }
}

/// The lower end of an enclosure, printed rounded down.
pub fn show_lo(x: &Interval, digits: usize) -> String {
    let s = x.lower().to_decimal_string(digits);
    match s.strip_prefix('[').and_then(|t| t.strip_suffix(']')) {
        Some(t) => match t.split_once(',') {
            Some((a, _)) => a.to_string(),
            None => s,
        },
        None => s,
    }
}

/// Rewrite a number in the layer's scientific form ("0", or "[-]d[.ddd]e[+-]E")
/// as a plain decimal ("0.000ddd", "ddd.ddd"), by moving the decimal point
/// only: the value is exactly the same rational. Trailing zeros after the
/// point are dropped. None if the input is not in that form.
pub fn plain_decimal(sci: &str) -> Option<String> {
    if sci == "0" {
        return Some("0".to_string());
    }
    let (neg, body) = match sci.strip_prefix('-') {
        Some(b) => (true, b),
        None => (false, sci),
    };
    let (mant, exp) = body.split_once('e')?;
    let e: i64 = exp.parse().ok()?;
    let (first, rest) = match mant.split_once('.') {
        Some((f, r)) => (f, r),
        None => (mant, ""),
    };
    if first.len() != 1 || !first.bytes().all(|b| b.is_ascii_digit()) || !rest.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    if first == "0" {
        return None; // the layer never prints a leading zero digit
    }
    // value = 0.DIGITS * 10^(e+1)
    let digits = format!("{}{}", first, rest);
    let point = e + 1; // number of digits before the decimal point
    let n = digits.len() as i64;
    let (int_part, frac_part) = if point <= 0 {
        ("0".to_string(), format!("{}{}", "0".repeat((-point) as usize), digits))
    } else if point >= n {
        (format!("{}{}", digits, "0".repeat((point - n) as usize)), String::new())
    } else {
        (digits[..point as usize].to_string(), digits[point as usize..].to_string())
    };
    let frac = frac_part.trim_end_matches('0');
    let mut out = String::new();
    if neg {
        out.push('-');
    }
    out.push_str(&int_part);
    if !frac.is_empty() {
        out.push('.');
        out.push_str(frac);
    }
    Some(out)
}

/// The lower end of an enclosure, rounded down to `digits` significant digits,
/// as a plain decimal (for the RESULT line). Never above the lower end.
pub fn plain_lo(x: &Interval, digits: usize) -> String {
    let s = show_lo(x, digits);
    plain_decimal(&s).unwrap_or(s)
}
