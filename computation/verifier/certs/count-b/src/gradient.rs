//! D.11: the gradient certificate |Delta| < eps_row on closed rectangles of
//! c x iota, iota = 1/v in [0, 1/7] (every real v >= 7 and the limit
//! v = infinity), one orientation per cover.

use crate::cover::{self, CoverOut, Verdict};
use crate::fns::{lo_str, lq_range, tm_range};
use crate::q::Q;
use crate::tilt::{Rect, Tilt};
use ivl::Interval;

/// lq(c iota) over the rectangle. c iota ranges over [c0 i0, c1 i1] (both
/// factors are >= 0); lq decreases, so the hull of lq at the two exact corner
/// products contains it (D.11 item 7).
pub fn lq_on_rect(r: &Rect, prec: u32) -> Interval {
    let lq_hi_corner = lq_range(&r.c1.mul(r.i1).iv(prec));
    let lq_lo_corner = lq_range(&r.c0.mul(r.i0).iv(prec));
    lq_hi_corner.hull(&lq_lo_corner)
}

/// The enclosure of Delta of identity (1) on the rectangle (D.11 items 1-7).
/// Err: the hard failure of item 4 (R(32) < 0 not certified).
pub fn bound(r: &Rect, rev: bool, prec: u32) -> Result<Interval, String> {
    let t = Tilt::new(r, rev, prec);
    let zero = Interval::zero(prec);
    if !t.residual(Q::int(32)).lt(&zero) {
        return Err("gradient: residual R(32) < 0 not certified (hard failure, D.11 item 4)".into());
    }
    let lo = t.lower_bracket();
    let hi = t.upper_bracket(lo);
    // th ranges over a bracket containing the root at every point.
    let th = lo.iv(prec).hull(&hi.iv(prec));
    let lqr = lq_on_rect(r, prec);
    let one = &t.one;
    let pref = one + &(&t.c * &t.io);
    let term1 = &t.c * &lqr;
    let term2 = &t.b * &t.inv;
    let inner = &t.brho - &tm_range(&(&th * &t.tau));
    let term3 = &(&th * &inner) * &t.inv.sqr();
    let delta = &pref * &(&(&term1 - &term2) + &term3);
    Ok(delta)
}

#[derive(Clone, Copy)]
pub struct GCell(pub Rect);

impl std::fmt::Debug for GCell {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{:?}", self.0)
    }
}

/// The rule of the cover of D.11 on one cell: accept when |Delta| < eps
/// certainly; otherwise halve c if (c1-c0)/3 > 7 (i1-i0), else require
/// i1 - i0 > 1/65536 (hard failure otherwise) and halve iota. A failed
/// R(32) < 0 is a hard failure.
pub fn decide(r: &Rect, eps: Q, rev: bool, prec: u32) -> Verdict<GCell> {
    let limit = Q::r(1, 65536);
    let delta = match bound(r, rev, prec) {
        Ok(d) => d,
        Err(e) => return Verdict::Fatal(e),
    };
    let e = eps.iv(prec);
    let ne = -&e;
    if delta.lt(&e) && delta.gt(&ne) {
        // margin = eps - max|Delta| = min(eps - hi, lo + eps)
        let m1 = &e - &delta.upper();
        let m2 = &delta.lower() + &e;
        let m = m1.min(&m2);
        return Verdict::Accept { margin: lo_str(&m, 25), enclosure: delta.to_decimal_string(40) };
    }
    let wc = r.c1.sub(r.c0);
    let wi = r.i1.sub(r.i0);
    if wc.div(Q::int(3)) > wi.mul(Q::int(7)) {
        Verdict::Split(r.halve_c().iter().map(|x| GCell(*x)).collect())
    } else {
        if !(wi > limit) {
            return Verdict::Fatal(format!(
                "gradient: |Delta| < {} not certified and iota width {} is at the limit 1/65536; Delta = {}",
                eps,
                wi,
                delta.to_decimal_string(20)
            ));
        }
        Verdict::Split(r.halve_i().iter().map(|x| GCell(*x)).collect())
    }
}

/// The cover of D.11 for the rows other than [2,4] (`variance6.py cover`
/// with test = bound, span 1/7), one start rectangle [c0, c1] x [0, 1/7].
pub fn cover(c0: Q, c1: Q, eps: Q, rev: bool, prec: u32, threads: usize) -> Result<CoverOut<GCell>, String> {
    let start = vec![GCell(Rect { c0, c1, i0: Q::int(0), i1: Q::r(1, 7) })];
    cover::run(start, threads, |cell: &GCell, _depth| decide(&cell.0, eps, rev, prec))
}
