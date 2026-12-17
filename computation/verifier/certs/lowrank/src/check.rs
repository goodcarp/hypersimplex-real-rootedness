//! The closing checks of a rank, independent of the bisection that made the
//! cover.
//!
//! 1. THE COVER, in exact rational arithmetic: the accepted cells of one
//!    orientation lie in [0,1], are pairwise interior-disjoint, and their
//!    lengths sum to 1, the length of [0,1]. A finite union of closed
//!    intervals inside [0,1] whose interiors are disjoint and whose lengths
//!    sum to 1 is [0,1] itself: its complement in [0,1] is relatively open
//!    and has measure 1 - 1 = 0, so it is empty.
//! 2. THE ENDS: each accepted cell was evaluated at the exact points a/2^d and
//!    (a+1)/2^d (checked by exact multiplication by 2^d in the interval layer).
//! 3. THE SUMS: every accepted cell has up(Sum_0 + Sum_+) < lo(999/1000), with
//!    999/1000 built here from literals, not taken from cell.rs.
//!
//! 4. THE RECORDS: every accepted cell, evaluated again at its
//!    stored ends, gives the stored sums (one source for a leaf's record and
//!    for the box that was evaluated); the constants the evaluation used
//!    (U_min, eta, the floor 22 k r, the prefactor exponents, the threshold)
//!    are the ones stated in domain.rs; and, for a certificate, the ranks
//!    reported are exactly the ranks of its domain, each once.
//!
//! A rank closes only if all of these hold in both orientations (driver.rs).
//! None of these functions changes a computed value: they only compare.

use crate::cell::{self, CellTrace, DMode, OrientConsts, Outcome, RankConsts};
use crate::cover::{self, Leaf};
use crate::domain;
use ivl::Interval;
use std::cmp::Ordering;

/// A nonnegative rational n/d in lowest terms (d > 0), on u128. Every
/// operation is checked: an overflow gives None, and the check that needed
/// it fails.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Q {
    n: u128,
    d: u128,
}

fn gcd(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

impl Q {
    pub fn new(n: u128, d: u128) -> Option<Q> {
        if d == 0 {
            return None;
        }
        let g = gcd(n, d);
        Some(Q { n: n / g, d: d / g })
    }
    pub fn int(n: u128) -> Q {
        Q { n, d: 1 }
    }
    /// a / 2^depth (depth <= 126).
    pub fn dyadic(a: u64, depth: u32) -> Option<Q> {
        if depth > 126 {
            return None;
        }
        Q::new(a as u128, 1u128 << depth)
    }
    pub fn num(&self) -> u128 {
        self.n
    }
    pub fn den(&self) -> u128 {
        self.d
    }
    pub fn add(self, o: Q) -> Option<Q> {
        let n = self.n.checked_mul(o.d)?.checked_add(o.n.checked_mul(self.d)?)?;
        Q::new(n, self.d.checked_mul(o.d)?)
    }
    /// self - o, or None if negative or on overflow.
    pub fn sub(self, o: Q) -> Option<Q> {
        let a = self.n.checked_mul(o.d)?;
        let b = o.n.checked_mul(self.d)?;
        if a < b {
            return None;
        }
        Q::new(a - b, self.d.checked_mul(o.d)?)
    }
    /// Exact comparison (None on overflow).
    pub fn cmp_q(&self, o: &Q) -> Option<Ordering> {
        Some(self.n.checked_mul(o.d)?.cmp(&o.n.checked_mul(self.d)?))
    }
}

/// The result of the exact cover check of one orientation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoverCheck {
    pub cells: usize,
    /// Every cell has 0 <= lo < hi <= 1.
    pub inside: bool,
    /// After sorting by the left end, each cell ends at or before the next
    /// one starts (so any two cells share at most an end point).
    pub disjoint: bool,
    /// The lengths sum to exactly 1.
    pub measure_one: bool,
    /// The sum of the lengths, as computed (for the transcript).
    pub measure: Option<Q>,
}

impl CoverCheck {
    pub fn ok(&self) -> bool {
        self.cells > 0 && self.inside && self.disjoint && self.measure_one
    }
}

/// The exact check of item 1 for cells given by their exact ends.
pub fn check_cover(cells: &[(Q, Q)]) -> CoverCheck {
    // the interval of X_r as the domain states it, [X_LO, X_HI] = [0, 1]
    let zero = Q::int(domain::X_LO);
    let one = Q::int(domain::X_HI);
    let mut inside = true;
    for (lo, hi) in cells {
        let a = lo.cmp_q(&zero);
        let b = lo.cmp_q(hi);
        let c = hi.cmp_q(&one);
        if !(matches!(a, Some(Ordering::Greater | Ordering::Equal))
            && matches!(b, Some(Ordering::Less))
            && matches!(c, Some(Ordering::Less | Ordering::Equal)))
        {
            inside = false;
        }
    }
    let mut sorted: Vec<(Q, Q)> = cells.to_vec();
    let mut overflow = false;
    sorted.sort_by(|x, y| match x.0.cmp_q(&y.0) {
        Some(o) => o,
        None => {
            overflow = true;
            Ordering::Equal
        }
    });
    let mut disjoint = !overflow;
    for w in sorted.windows(2) {
        match w[0].1.cmp_q(&w[1].0) {
            Some(Ordering::Less | Ordering::Equal) => {}
            _ => disjoint = false,
        }
    }
    let mut measure: Option<Q> = Some(zero);
    for (lo, hi) in cells {
        measure = match (measure, hi.sub(*lo)) {
            (Some(m), Some(len)) => m.add(len),
            _ => None,
        };
    }
    let measure_one = matches!(measure.map(|m| m == one), Some(true));
    CoverCheck {
        cells: cells.len(),
        inside,
        disjoint,
        measure_one,
        measure,
    }
}

/// The exact ends of the accepted cells, a/2^d and (a+1)/2^d.
pub fn leaf_ends(leaves: &[Leaf]) -> Option<Vec<(Q, Q)>> {
    leaves.iter().map(|l| Some((Q::dyadic(l.a, l.d)?, Q::dyadic(l.a.checked_add(1)?, l.d)?))).collect()
}

/// True iff x is the exact point a / 2^d: x is a point, and x * 2^d (exact
/// in binary floating point) is the point a.
pub fn is_exact_dyadic(x: &Interval, a: u64, d: u32) -> bool {
    if d > 62 || !x.is_point() {
        return false;
    }
    let p = x.prec();
    let scaled = x * &Interval::from_u64(1u64 << d, p);
    let target = Interval::from_u64(a, p);
    scaled.is_point() && target.is_point() && !scaled.lt(&target) && !scaled.gt(&target)
}

/// Item 2: every accepted cell was evaluated at its exact ends.
pub fn ends_exact(leaves: &[Leaf]) -> bool {
    leaves.iter().all(|l| match l.a.checked_add(1) {
        Some(a1) => is_exact_dyadic(&l.xlo, l.a, l.d) && is_exact_dyadic(&l.xhi, a1, l.d),
        None => false,
    })
}

/// Item 3: every accepted cell has up(Sum_0 + Sum_+) < lo(999/1000), with
/// the sum recomputed from the two groups and 999/1000 built here.
pub fn sums_below_999(leaves: &[Leaf], prec: u32) -> bool {
    let thr = Interval::from_ratio(domain::SUM_GATE.0, domain::SUM_GATE.1, prec);
    !leaves.is_empty() && leaves.iter().all(|l| (&l.sum0 + &l.sump).lt(&thr) && l.total.lt(&thr))
}

/// The closing margin of one gate: lo(num/den) - up(x), as an exact point
/// (its lower end), so that it is never larger than the true margin.
pub fn margin(num: i64, den: i64, x: &Interval, prec: u32) -> Interval {
    (&Interval::from_ratio(num, den, prec).lower() - &x.upper()).lower()
}

/// True iff x and y are both defined with the same two ends.
pub fn same(x: &Interval, y: &Interval) -> bool {
    x.encloses(y) && y.encloses(x)
}

/// Item 4: every accepted cell, evaluated again at its stored ends with the
/// same constants, gives exactly the stored Sum_0, Sum_+ and total. (The
/// layer is deterministic, so an honest record is reproduced end for end.)
pub fn leaves_reevaluate(rc: &RankConsts, oc: &OrientConsts, leaves: &[Leaf], dmode: DMode) -> bool {
    !leaves.is_empty()
        && leaves.iter().all(|l| match cell::eval(rc, oc, &l.xlo, &l.xhi, dmode, None) {
            Outcome::Sums { sum0, sump, .. } => same(&sum0, &l.sum0) && same(&sump, &l.sump) && same(&(&sum0 + &sump), &l.total),
            Outcome::Refused { .. } => false,
        })
}

/// Item 4: the orientation's U_min and eta, its prefactor exponents
/// (k-1)(eta k - l) q / l, the threshold the cover accepted against, and the
/// floor Z_min = lo max(22 k r_lo, k U_min (1 - r_hi)) that the cell
/// evaluation actually computed, equal the stated ones. The floor is read
/// from the evaluation's own trace on the cells [1/2, 1] (where it is
/// 22 k 2^-(k-1)) and [0, 1/2] (where it is k U_min (1 - 2^-(k-1))), both
/// exact at every precision >= 96. Returns the list of what differs.
pub fn constants_as_stated(rc: &RankConsts, oc: &OrientConsts, dmode: DMode) -> Vec<String> {
    let k = rc.k;
    let prec = rc.prec;
    let mut bad = Vec::new();
    let (u_st, eta_st) = match domain::u_min_eta(k, oc.o.rev) {
        Some(v) => v,
        None => return vec![format!("rank {} is outside the stated ranks", k)],
    };
    if (oc.o.u_min, oc.o.eta) != (u_st, eta_st) {
        bad.push(format!("U_min = {}, eta = {} used, U_min = {}, eta = {} stated", oc.o.u_min, oc.o.eta, u_st, eta_st));
    }
    if oc.e_pref.len() != k as usize {
        bad.push(format!("{} prefactor exponents, {} needed", oc.e_pref.len(), k));
    } else {
        for q in 0..k {
            let l = k - q;
            let want = Interval::from_ratio((k - 1) * (eta_st * k - l) * q, l, prec);
            if !same(&oc.e_pref[q as usize], &want) {
                bad.push(format!("the prefactor exponent at q = {} is not (k-1)(eta k - l) q / l with the stated eta = {}", q, eta_st));
                break;
            }
        }
    }
    if cell::SUM_THRESHOLD != domain::SUM_GATE || !same(&rc.thr, &Interval::from_ratio(domain::SUM_GATE.0, domain::SUM_GATE.1, prec)) {
        bad.push(format!("the acceptance threshold is not the stated {}/{}", domain::SUM_GATE.0, domain::SUM_GATE.1));
    }
    let half = Interval::from_ratio(1, 2, prec);
    let r_half = half.powi(k - 1);
    let one = Interval::one(prec);
    let probes = [
        // [1/2, 1]: r_lo = 2^-(k-1), r_hi = 1, so Z_min = 22 k 2^-(k-1)
        (cover::point(1, 1, prec), cover::point(1, 0, prec), &Interval::from_i64(domain::C_MIN * k, prec) * &r_half, "[1/2,1]"),
        // [0, 1/2]: r_lo = 0, r_hi = 2^-(k-1), so Z_min = k U_min (1 - 2^-(k-1))
        (cover::point(0, 1, prec), cover::point(1, 1, prec), &Interval::from_i64(k * u_st, prec) * &(&one - &r_half), "[0,1/2]"),
    ];
    for (xlo, xhi, want, tag) in probes.iter() {
        let mut tr = CellTrace::new(prec);
        let _ = cell::eval(rc, oc, xlo, xhi, dmode, Some(&mut tr));
        if !(want.is_point() && tr.z_min.is_point() && same(&tr.z_min, want)) {
            bad.push(format!(
                "the floor Z_min computed on {} is {}, the stated floor max({}k r, k U_min (1 - r)) gives {}",
                tag,
                tr.z_min.to_decimal_string(20),
                domain::C_MIN,
                want.to_decimal_string(20)
            ));
        }
    }
    bad
}

/// The least of a list of margins: the smallest lower end, or None if the
/// list is empty or a margin is undefined. Every `least` of this program, of
/// a rank and of a certificate, is this function of its margins.
pub fn least_of(margins: &[Interval]) -> Option<Interval> {
    let mut least: Option<Interval> = None;
    for m in margins {
        if !m.is_finite() {
            return None;
        }
        least = Some(match least {
            None => m.lower(),
            Some(c) => c.min(&m.lower()),
        });
    }
    least
}

/// The ranks reported are exactly a..=b, each once (in any order).
pub fn ranks_complete(a: i64, b: i64, got: &[i64]) -> Result<(), String> {
    let mut v = got.to_vec();
    v.sort_unstable();
    let want: Vec<i64> = if a <= b { (a..=b).collect() } else { Vec::new() };
    if a > b || v != want {
        let missing: Vec<String> = want.iter().filter(|k| !v.contains(k)).map(|k| k.to_string()).collect();
        let mut seen = std::collections::BTreeMap::new();
        for k in &v {
            *seen.entry(*k).or_insert(0usize) += 1;
        }
        let extra: Vec<String> = seen.iter().filter(|(k, n)| **n > 1 || **k < a || **k > b).map(|(k, n)| format!("{} ({} times)", k, n)).collect();
        return Err(format!(
            "the ranks reported are not exactly {} to {}: {} reported, missing [{}], extra or repeated [{}]",
            a,
            b,
            v.len(),
            missing.join(", "),
            extra.join(", ")
        ));
    }
    Ok(())
}
