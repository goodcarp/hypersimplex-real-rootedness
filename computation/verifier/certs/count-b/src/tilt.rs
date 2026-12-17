//! The scale-free tilt on a closed rectangle [c0,c1] x [i0,i1] in (c, iota),
//! iota = 1/v (copy D.8, D.9; E.3 steps 1-3; D.11 items 1-3), one
//! orientation. Shared by the variance floor (E.3) and the gradient (D.11).

use crate::fns::{tm_pt, tm_range};
use crate::q::Q;
use ivl::Interval;

#[derive(Clone, Copy)]
pub struct Rect {
    pub c0: Q,
    pub c1: Q,
    pub i0: Q,
    pub i1: Q,
}

impl std::fmt::Debug for Rect {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "c in [{}, {}] x iota in [{}, {}]", self.c0, self.c1, self.i0, self.i1)
    }
}

impl Rect {
    pub fn halve_c(&self) -> [Rect; 2] {
        let m = self.c0.mid(self.c1);
        [Rect { c1: m, ..*self }, Rect { c0: m, ..*self }]
    }
    pub fn halve_i(&self) -> [Rect; 2] {
        let m = self.i0.mid(self.i1);
        [Rect { i1: m, ..*self }, Rect { i0: m, ..*self }]
    }
}

/// Every input of the residual R and of identity (1) as an interval that
/// contains its values at every point of the rectangle.
pub struct Tilt {
    pub prec: u32,
    pub one: Interval,
    /// c over [c0, c1]
    pub c: Interval,
    /// iota over [i0, i1]
    pub io: Interval,
    /// rho = 1/c
    pub rho: Interval,
    /// B = c - 1 (reversed) or 1 (forward)
    pub b: Interval,
    /// B rho = 1 - 1/c (reversed) or 1/c (forward)
    pub brho: Interval,
    /// 1/(1 + B iota)
    pub inv: Interval,
    /// tau = iota/(1 + B iota): increasing in iota, decreasing in B, so its
    /// range is between i0/(1+Bmax i0) and i1/(1+Bmin i1); both corners are
    /// exact rationals, each read outward.
    pub tau: Interval,
}

impl Tilt {
    pub fn new(r: &Rect, rev: bool, prec: u32) -> Tilt {
        let one = Interval::one(prec);
        let c = r.c0.iv(prec).hull(&r.c1.iv(prec));
        let io = r.i0.iv(prec).hull(&r.i1.iv(prec));
        let rho = &one / &c;
        let b = if rev { &c - &one } else { one.clone() };
        let brho = if rev { &one - &rho } else { rho.clone() };
        let inv = &one / &(&one + &(&b * &io));
        let (bmin, bmax) = if rev { (r.c0.sub(Q::int(1)), r.c1.sub(Q::int(1))) } else { (Q::int(1), Q::int(1)) };
        let t0 = r.i0.div(Q::int(1).add(bmax.mul(r.i0)));
        let t1 = r.i1.div(Q::int(1).add(bmin.mul(r.i1)));
        let tau = t0.iv(prec).hull(&t1.iv(prec));
        Tilt { prec, one, c, io, rho, b, brho, inv, tau }
    }

    /// R(th) = tm(th) - rho + tau (B rho - tm(th tau)) at the exact rational
    /// th, enclosed over the whole rectangle (D.9; E.3 step 3; D.11 item 3).
    pub fn residual(&self, th: Q) -> Interval {
        let t = th.iv(self.prec);
        let a = tm_pt(&t);
        let inner = &self.brho - &tm_range(&(&t * &self.tau));
        &(&a - &self.rho) + &(&self.tau * &inner)
    }

    /// The text's first bisection: 13 halvings of [0, 32]; the lower end
    /// moves only on a CERTIFIED positive residual (E.3 step 4, D.11 item 5).
    /// Since R decreases in th at every point (D.9), R(mid) > 0 certified on
    /// the rectangle puts the root above mid at every point.
    pub fn lower_bracket(&self) -> Q {
        let mut lo = Q::int(0);
        let mut hi = Q::int(32);
        for _ in 0..13 {
            let mid = lo.mid(hi);
            if self.residual(mid).gt(&Interval::zero(self.prec)) {
                lo = mid;
            } else {
                hi = mid;
            }
        }
        lo
    }

    /// The text's second bisection (D.11 item 6): start at [lo, 32]; the
    /// upper end moves only on a CERTIFIED negative residual.
    pub fn upper_bracket(&self, lo_start: Q) -> Q {
        let mut lo = lo_start;
        let mut hi = Q::int(32);
        for _ in 0..13 {
            let mid = lo.mid(hi);
            if self.residual(mid).lt(&Interval::zero(self.prec)) {
                hi = mid;
            } else {
                lo = mid;
            }
        }
        hi
    }
}
