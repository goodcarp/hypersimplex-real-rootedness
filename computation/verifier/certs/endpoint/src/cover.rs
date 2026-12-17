//! The cover check, in exact rational arithmetic (no MPFR, no floating point).
//!
//! The slab certificate accepts cells [lo/DEN, hi/DEN] with integer lo < hi and
//! DEN = 2^(5 + MAX_EXTRA_DEPTH) = 512: the 1344 slabs [i/32, (i+1)/32] are
//! [16 i/512, 16 (i+1)/512], and each bisection halves the integer width. Every
//! accepted cell is recorded here as two integers, at the moment it is
//! accepted. After the cover loop, and before anything is printed, the program
//! calls `verify_cover` on the recorded cells. It checks, with exact rationals:
//!
//! 1. every cell has lo < hi and lies inside the domain [22, 64];
//! 2. sorted by their lower ends, each cell ends exactly where the next one
//!    begins (so the cells are pairwise interior-disjoint and leave no gap);
//! 3. the first cell starts at 22 and the last ends at 64;
//! 4. the lengths of the cells sum to 64 - 22 = 42.
//!
//! Any failure is a refusal. (1) to (3) already imply that the union is the
//! whole domain; (4) is checked as well, as an independent count of measure.

use std::cmp::Ordering;
use std::fmt;

/// Width of a slab is 1/2^SLAB_DEN_LOG2 = 1/32.
pub const SLAB_DEN_LOG2: u32 = 5;
/// The bisection fallback may split a slab this many times (the author: 0).
pub const MAX_EXTRA_DEPTH: u32 = 4;
/// Cells are [lo/DEN, hi/DEN] with integers lo < hi.
pub const DEN_LOG2: u32 = SLAB_DEN_LOG2 + MAX_EXTRA_DEPTH;
pub const DEN: i64 = 1 << DEN_LOG2;

/// An exact rational num/den with den > 0, in lowest terms. All arithmetic is
/// checked: an overflow gives None, never a wrong value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Q {
    num: i128,
    den: i128,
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
    /// num/den in lowest terms; None if den = 0.
    pub fn new(num: i128, den: i128) -> Option<Q> {
        if den == 0 {
            return None;
        }
        let (mut n, mut d) = (num, den);
        if d < 0 {
            n = n.checked_neg()?;
            d = d.checked_neg()?;
        }
        let g = gcd(n, d);
        if g > 1 {
            n /= g;
            d /= g;
        }
        Some(Q { num: n, den: d })
    }

    pub fn int(n: i128) -> Q {
        Q { num: n, den: 1 }
    }

    pub fn num(&self) -> i128 {
        self.num
    }

    pub fn den(&self) -> i128 {
        self.den
    }

    pub fn add(self, o: Q) -> Option<Q> {
        let n = self.num.checked_mul(o.den)?.checked_add(o.num.checked_mul(self.den)?)?;
        Q::new(n, self.den.checked_mul(o.den)?)
    }

    pub fn sub(self, o: Q) -> Option<Q> {
        self.add(Q { num: o.num.checked_neg()?, den: o.den })
    }

    /// Exact order (cross-multiplication; denominators are positive).
    pub fn cmp_q(self, o: Q) -> Option<Ordering> {
        Some(self.num.checked_mul(o.den)?.cmp(&o.num.checked_mul(self.den)?))
    }
}

impl fmt::Display for Q {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.den == 1 {
            write!(f, "{}", self.num)
        } else {
            write!(f, "{}/{}", self.num, self.den)
        }
    }
}

/// One accepted (or candidate) cell [lo/DEN, hi/DEN] of the cover.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Cell {
    pub lo: i64,
    pub hi: i64,
    pub depth: u32,
}

impl Cell {
    /// The slab [i/32, (i+1)/32] at depth 0.
    pub fn slab(i: i64) -> Cell {
        let w = 1i64 << MAX_EXTRA_DEPTH;
        Cell { lo: i * w, hi: (i + 1) * w, depth: 0 }
    }

    pub fn lo_q(&self) -> Option<Q> {
        Q::new(self.lo as i128, DEN as i128)
    }

    pub fn hi_q(&self) -> Option<Q> {
        Q::new(self.hi as i128, DEN as i128)
    }

    /// The two halves, split at the exact midpoint; None if the midpoint is
    /// not an integer multiple of 1/DEN (it always is below the depth limit).
    pub fn halves(&self) -> Option<(Cell, Cell)> {
        let s = self.lo.checked_add(self.hi)?;
        if s % 2 != 0 {
            return None;
        }
        let m = s / 2;
        if !(self.lo < m && m < self.hi) {
            return None;
        }
        let d = self.depth + 1;
        Some((Cell { lo: self.lo, hi: m, depth: d }, Cell { lo: m, hi: self.hi, depth: d }))
    }
}

/// What the exact check established.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoverCheck {
    pub cells: usize,
    pub domain_lo: Q,
    pub domain_hi: Q,
    /// sum of the cell lengths, exact
    pub total_length: Q,
    /// the cells this check verified, as given to it, in the order given
    /// (`cert::close` requires them equal to the record of accepted cells)
    pub verified: Vec<(Q, Q)>,
}

impl CoverCheck {
    /// The transcript line (no line of the transcript begins with RESULT).
    pub fn line(&self) -> String {
        format!(
            "cover check (exact rational arithmetic, before the result line): {} accepted cells [n/{}, m/{}], each inside [{}, {}]; sorted, each ends exactly where the next begins (pairwise interior-disjoint, no gap); first starts at {}, last ends at {}; total length {} = {} - {}: PASS",
            self.cells,
            DEN,
            DEN,
            self.domain_lo,
            self.domain_hi,
            self.domain_lo,
            self.domain_hi,
            self.total_length,
            self.domain_hi,
            self.domain_lo
        )
    }
}

/// The exact cover check of the module comment. `cells` are (lo, hi) pairs of
/// exact rationals. Returns what was established, or the reason for refusing.
pub fn verify_cover(cells: &[(Q, Q)], domain_lo: Q, domain_hi: Q) -> Result<CoverCheck, String> {
    let ovf = || "overflow in exact arithmetic".to_string();
    if cells.is_empty() {
        return Err("no accepted cell".to_string());
    }
    if domain_lo.cmp_q(domain_hi).ok_or_else(ovf)? != Ordering::Less {
        return Err(format!("empty domain [{}, {}]", domain_lo, domain_hi));
    }
    for (a, b) in cells {
        if a.cmp_q(*b).ok_or_else(ovf)? != Ordering::Less {
            return Err(format!("cell [{}, {}] is empty or reversed", a, b));
        }
        if a.cmp_q(domain_lo).ok_or_else(ovf)? == Ordering::Less || b.cmp_q(domain_hi).ok_or_else(ovf)? == Ordering::Greater {
            return Err(format!("cell [{}, {}] is not inside [{}, {}]", a, b, domain_lo, domain_hi));
        }
    }
    let mut sorted: Vec<(Q, Q)> = cells.to_vec();
    // Exact sort by lower end (cmp_q cannot overflow here: every value was
    // compared above without overflow against the domain ends, and all
    // denominators are bounded by the same products).
    sorted.sort_by(|x, y| x.0.cmp_q(y.0).unwrap_or(Ordering::Equal));
    for w in sorted.windows(2) {
        let (prev, next) = (w[0], w[1]);
        match prev.1.cmp_q(next.0).ok_or_else(ovf)? {
            Ordering::Greater => {
                return Err(format!(
                    "cells [{}, {}] and [{}, {}] overlap (not interior-disjoint)",
                    prev.0, prev.1, next.0, next.1
                ))
            }
            Ordering::Less => return Err(format!("gap ({}, {}) between two cells", prev.1, next.0)),
            Ordering::Equal => {}
        }
    }
    if sorted[0].0.cmp_q(domain_lo).ok_or_else(ovf)? != Ordering::Equal {
        return Err(format!("the first cell starts at {}, not at {}", sorted[0].0, domain_lo));
    }
    let last = sorted[sorted.len() - 1].1;
    if last.cmp_q(domain_hi).ok_or_else(ovf)? != Ordering::Equal {
        return Err(format!("the last cell ends at {}, not at {}", last, domain_hi));
    }
    let mut total = Q::int(0);
    for (a, b) in &sorted {
        total = total.add(b.sub(*a).ok_or_else(ovf)?).ok_or_else(ovf)?;
    }
    let want = domain_hi.sub(domain_lo).ok_or_else(ovf)?;
    if total.cmp_q(want).ok_or_else(ovf)? != Ordering::Equal {
        return Err(format!("the cell lengths sum to {}, not to {}", total, want));
    }
    Ok(CoverCheck { cells: cells.len(), domain_lo, domain_hi, total_length: total, verified: cells.to_vec() })
}

/// `verify_cover` for cells given as integer pairs over DEN.
pub fn verify_cells(cells: &[Cell], domain_lo: Q, domain_hi: Q) -> Result<CoverCheck, String> {
    let mut qs = Vec::with_capacity(cells.len());
    for c in cells {
        let (a, b) = match (c.lo_q(), c.hi_q()) {
            (Some(a), Some(b)) => (a, b),
            _ => return Err("cell end not a rational".to_string()),
        };
        qs.push((a, b));
    }
    verify_cover(&qs, domain_lo, domain_hi)
}
