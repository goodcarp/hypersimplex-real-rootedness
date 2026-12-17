//! E.3: the variance floor Var(v) > v_* V(v) on rectangles of c x iota,
//! iota = 1/v in [0, 1] (every real v >= 1 and v = infinity), one
//! orientation per cover.

use crate::cover::{self, CoverOut, Verdict};
use crate::fns::lo_str;
use crate::q::Q;
use crate::tilt::{Rect, Tilt};
use ivl::Interval;

/// E.3 steps 1-5: a lower bound for Var/V on the whole rectangle, or None
/// (refusal) when the lower bracket of th stayed at 0.
///   Var/V = 1 - c^2 (1 + B iota)(1 - 2/c + (B-1) iota) / ((1 + c iota)(e^th - 1))
/// with th replaced by its certified lower bracket th_lo <= th (the deficit
/// decreases in th; its numerator factors are >= 0, E.3).
pub fn lower(r: &Rect, rev: bool, prec: u32) -> Option<Interval> {
    let t = Tilt::new(r, rev, prec);
    let lo = t.lower_bracket();
    if lo.is_zero() {
        return None;
    }
    let one = &t.one;
    let two = Interval::from_i64(2, prec);
    let bm1 = &t.b - one;
    let f1 = one + &(&t.b * &t.io);
    let f2 = &(one - &(&two / &t.c)) + &(&bm1 * &t.io);
    let num = &(&t.c.sqr() * &f1) * &f2;
    let den = &(one + &(&t.c * &t.io)) * &lo.iv(prec).expm1();
    Some(one - &(&num / &den))
}

#[derive(Clone, Copy)]
pub struct VCell(pub Rect);

impl std::fmt::Debug for VCell {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{:?}", self.0)
    }
}

/// The rule of the cover of E.3 on one cell: accept when the lower bound is
/// certainly > v_*; otherwise halve c when (c1-c0)/ratio > i1-i0, else
/// require i1 - i0 > `limit` (hard failure) and halve iota.
pub fn decide(r: &Rect, vstar: Q, ratio: i64, limit: Q, rev: bool, prec: u32) -> Verdict<VCell> {
    let vs = vstar.iv(prec);
    if let Some(val) = lower(r, rev, prec) {
        if val.gt(&vs) {
            let m = &val.lower() - &vs;
            return Verdict::Accept { margin: lo_str(&m, 25), enclosure: lo_str(&val, 40) };
        }
    }
    let wc = r.c1.sub(r.c0);
    let wi = r.i1.sub(r.i0);
    if wc.div(Q::int(ratio)) > wi {
        Verdict::Split(r.halve_c().iter().map(|x| VCell(*x)).collect())
    } else {
        if !(wi > limit) {
            return Verdict::Fatal(format!(
                "variance: Var/V > {} not certified and iota width {} is at the limit {}",
                vstar, wi, limit
            ));
        }
        Verdict::Split(r.halve_i().iter().map(|x| VCell(*x)).collect())
    }
}

/// The cover of E.3. `ratio`: c is halved when (c1-c0)/ratio > i1-i0
/// (3 in `variance6.py`, 2 in `fivecount6.py`); otherwise iota is halved
/// after requiring i1 - i0 > `limit` (2^-16, resp. 1/8192; hard failure).
#[allow(clippy::too_many_arguments)]
pub fn cover(
    c0: Q,
    c1: Q,
    vstar: Q,
    ratio: i64,
    limit: Q,
    rev: bool,
    prec: u32,
    threads: usize,
) -> Result<CoverOut<VCell>, String> {
    let start = vec![VCell(Rect { c0, c1, i0: Q::int(0), i1: Q::int(1) })];
    cover::run(start, threads, |cell: &VCell, _depth| decide(&cell.0, vstar, ratio, limit, rev, prec))
}

/// The negative control of `variance6.py` line 87 (E.7):
/// the program's own E.3 lower bound on the point rectangle c = 3,
/// iota = 1 (v = 1), forward. The control requires it to be certainly
/// below 2/3. Returns that lower bound (None if E.3 gives no bound there).
pub fn control_c3_v1(prec: u32) -> Option<Interval> {
    let r = Rect { c0: Q::int(3), c1: Q::int(3), i0: Q::int(1), i1: Q::int(1) };
    lower(&r, false, prec)
}

/// The exact ratio Var/V at c = 3, v = 1, forward, for the same control
/// line: Lambda = 2, beta = 1/3, the two-point law with mean 1/3 has
/// Var = (1/3)(2/3) = 2/9 and V = beta(1 + beta) = 4/9, so the ratio is 1/2.
/// A fact about the true ratio; it is not the program's bound.
pub fn exact_ratio_c3_v1() -> Q {
    let beta = Q::r(1, 3);
    let var = beta.mul(Q::int(1).sub(beta));
    let vv = beta.mul(Q::int(1).add(beta));
    var.div(vv)
}
