//! The bisection cover of the closed interval 0 <= X_r <= 1 (copy step K.25,
//! items 2 and 4). Cells are [a/2^d, (a+1)/2^d] with integer a and depth d,
//! held exactly as integers; their ends enter the arithmetic as exact points.
//! The cover is checked independently, in exact rationals, by check.rs.

use crate::cell::{eval, DMode, OrientConsts, Outcome, RankConsts};
use ivl::Interval;

/// An accepted cell.
pub struct Leaf {
    pub a: u64,
    pub d: u32,
    /// The two ends as they entered the evaluation (exact points a/2^d and
    /// (a+1)/2^d; check.rs verifies that they are).
    pub xlo: Interval,
    pub xhi: Interval,
    pub sum0: Interval,
    pub sump: Interval,
    /// Sum_0 + Sum_+ (an interval; its upper end is below 999/1000).
    pub total: Interval,
}

pub struct CoverReport {
    /// Accepted cells sorted by position.
    pub leaves: Vec<Leaf>,
    /// Splits because the cell was refused (D_low or g not definitely > 0).
    pub split_refused: u64,
    /// Splits because Sum_0 + Sum_+ was not definitely below 999/1000.
    pub split_over: u64,
    /// Greatest depth of an accepted cell.
    pub max_depth: u32,
    /// Greatest upper end of Sum_0 + Sum_+ over the accepted cells (a point).
    pub worst: Interval,
    /// Index in `leaves` of the cell attaining `worst`.
    pub worst_idx: usize,
    /// The accepted cells, sorted, are contiguous from 0 to 1 (integers on
    /// the 2^-60 grid; the exact rational check of check.rs is separate).
    pub contiguous: bool,
    /// Cells evaluated in all.
    pub evaluated: u64,
    /// Diagnostics (not part of any gate): the least lo(Sum) - hi(999/1000)
    /// over the cells split because their sum was not below 999/1000.
    pub over_excess_min: Option<Interval>,
    /// Diagnostics: the greatest lower end of the failing quantity (D_low or
    /// g) over the refused cells, and how many refusals had a failing
    /// interval that straddles 0 or is UNDEFINED.
    pub refusal_lo_max: Option<Interval>,
    pub refusal_straddle: u64,
    /// Diagnostics: the least lower end of D_low and the least g over all
    /// roots of all accepted cells.
    pub acc_min_dlow: Option<Interval>,
    pub acc_min_g: Option<Interval>,
}

fn keep_min(cur: Option<Interval>, x: Interval) -> Option<Interval> {
    Some(match cur {
        None => x,
        Some(m) => m.min(&x),
    })
}

fn keep_max(cur: Option<Interval>, x: Interval) -> Option<Interval> {
    Some(match cur {
        None => x,
        Some(m) => m.max(&x),
    })
}

/// A cover that did not close: the cell, and why.
pub struct CoverFailure {
    pub a: u64,
    pub d: u32,
    pub reason: String,
}

/// The dyadic point a / 2^d: exact at every precision >= 64 for d <= 62.
pub fn point(a: u64, d: u32, prec: u32) -> Interval {
    Interval::from_ratio(a as i64, 1i64 << d, prec)
}

/// The acceptance test of K.25 item 2: up(Sum_0 + Sum_+) < lo(999/1000).
pub fn accepts(rc: &RankConsts, total: &Interval) -> bool {
    total.lt(&rc.thr)
}

/// Bisect [0,1]: accept a cell when it is not refused and
/// up(Sum_0 + Sum_+) < lo(999/1000); otherwise split it if its depth is below
/// `max_depth`, else stop with the cell and the quantity that failed.
pub fn cover(rc: &RankConsts, oc: &OrientConsts, max_depth: u32, dmode: DMode) -> Result<CoverReport, CoverFailure> {
    assert!(max_depth <= 60);
    let prec = rc.prec;
    let mut stack: Vec<(u64, u32)> = vec![(0, 0)];
    let mut leaves: Vec<Leaf> = Vec::new();
    let mut split_refused = 0u64;
    let mut split_over = 0u64;
    let mut evaluated = 0u64;
    let mut over_excess_min: Option<Interval> = None;
    let mut refusal_lo_max: Option<Interval> = None;
    let mut refusal_straddle = 0u64;
    let mut acc_min_dlow: Option<Interval> = None;
    let mut acc_min_g: Option<Interval> = None;
    while let Some((a, d)) = stack.pop() {
        evaluated += 1;
        let xlo = point(a, d, prec);
        let xhi = point(a + 1, d, prec);
        let why: String;
        match eval(rc, oc, &xlo, &xhi, dmode, None) {
            Outcome::Sums {
                sum0,
                sump,
                min_dlow,
                min_g,
            } => {
                let total = &sum0 + &sump;
                if accepts(rc, &total) {
                    acc_min_dlow = keep_min(acc_min_dlow, min_dlow);
                    acc_min_g = keep_min(acc_min_g, min_g);
                    leaves.push(Leaf { a, d, xlo, xhi, sum0, sump, total });
                    continue;
                }
                split_over += 1;
                over_excess_min = keep_min(over_excess_min, (&total.lower() - &rc.thr.upper()).lower());
                why = format!(
                    "Sum_0 + Sum_+ = {} not definitely below 999/1000 (Sum_0 = {}, Sum_+ = {})",
                    total.to_decimal_string(12),
                    sum0.to_decimal_string(12),
                    sump.to_decimal_string(12)
                );
            }
            Outcome::Refused { q, h, what, value } => {
                split_refused += 1;
                if value.is_finite() && !value.upper().gt(&rc.zero) {
                    refusal_lo_max = keep_max(refusal_lo_max, value.lower());
                } else {
                    refusal_straddle += 1;
                }
                why = format!(
                    "refused: {} = {} not definitely > 0 at root (q,h) = ({},{})",
                    what,
                    value.to_decimal_string(12),
                    q,
                    h
                );
            }
        }
        if d < max_depth {
            // closed halves [a/2^d, mid] and [mid, (a+1)/2^d]
            stack.push((2 * a + 1, d + 1));
            stack.push((2 * a, d + 1));
        } else {
            // The split counter above counted a rejection that is not a split.
            return Err(CoverFailure { a, d, reason: why });
        }
    }
    // Sort by left end a/2^d (compare a * 2^(60-d)).
    leaves.sort_by_key(|l| (l.a as u128) << (60 - l.d));
    // Contiguity in integers, scale 2^60.
    let mut contiguous = !leaves.is_empty();
    let mut pos: u128 = 0;
    for l in &leaves {
        let lo = (l.a as u128) << (60 - l.d);
        let hi = ((l.a + 1) as u128) << (60 - l.d);
        if lo != pos {
            contiguous = false;
        }
        pos = hi;
    }
    if pos != 1u128 << 60 {
        contiguous = false;
    }
    let mut worst = rc.zero.clone();
    let mut worst_idx = 0usize;
    let mut max_depth_seen = 0u32;
    for (idx, l) in leaves.iter().enumerate() {
        let u = l.total.upper();
        if u.gt(&worst) {
            worst_idx = idx;
        }
        worst = worst.max(&u);
        max_depth_seen = max_depth_seen.max(l.d);
    }
    Ok(CoverReport {
        leaves,
        split_refused,
        split_over,
        max_depth: max_depth_seen,
        worst,
        worst_idx,
        contiguous,
        evaluated,
        over_excess_min,
        refusal_lo_max,
        refusal_straddle,
        acc_min_dlow,
        acc_min_g,
    })
}
