//! DIAGNOSTIC ONLY (command `diag-ball`; no certificate uses this module).
//!
//! Hypothesis tested: the author's leaf counts are larger than this
//! program's because Arb's midpoint-radius balls are wider than inf-sup
//! intervals on WIDE cells (second-order terms: a product of two positive
//! balls loses 2 r1 r2 at its lower end, an inverse loses about 2 r^2/m^3,
//! a union is re-centred). Here a ball is (m, r) with m an interval (the
//! rounded midpoint, enclosed) and r an interval upper bound on the radius;
//! it stands for [m.lo - r.hi, m.hi + r.hi]. The propagation formulas are
//! those of midpoint-radius arithmetic as Arb documents them:
//!   add/sub: r = r1 + r2;  mul: r = |m1| r2 + |m2| r1 + r1 r2;
//!   div: r = (|m1| r2 + |m2| r1) / (|m2| (|m2| - r2));
//!   union: the smallest ball containing both.
//! Every ball still encloses its exact value (so decisions remain sound);
//! only the widths imitate Arb. The operations follow the order written in
//! the copy (E.3 steps 1-5; D.11 items 1-7).

use crate::cover::{self, CoverOut, Verdict};
use crate::fns::{lo_str, lq_pt, tm_pt};
use crate::q::Q;
use crate::tilt::Rect;
use ivl::Interval;

#[derive(Clone)]
struct Ball {
    m: Interval,
    r: Interval,
}

impl Ball {
    fn from_iv(x: &Interval) -> Ball {
        let m = x.midpoint();
        let r1 = &x.upper() - &m.lower();
        let r2 = &m.upper() - &x.lower();
        Ball { m, r: r1.max(&r2).upper() }
    }
    fn q(q: Q, p: u32) -> Ball {
        Ball::from_iv(&q.iv(p))
    }
    fn iv(&self) -> Interval {
        let lo = &self.m.lower() - &self.r.upper();
        let hi = &self.m.upper() + &self.r.upper();
        lo.lower().hull(&hi.upper())
    }
    fn add(&self, o: &Ball) -> Ball {
        Ball { m: &self.m + &o.m, r: &self.r + &o.r }
    }
    fn sub(&self, o: &Ball) -> Ball {
        Ball { m: &self.m - &o.m, r: &self.r + &o.r }
    }
    fn mul(&self, o: &Ball) -> Ball {
        let r = &(&(&self.m.abs() * &o.r) + &(&o.m.abs() * &self.r)) + &(&self.r * &o.r);
        Ball { m: &self.m * &o.m, r: r.upper() }
    }
    fn div(&self, o: &Ball) -> Ball {
        let am = o.m.abs();
        let num = &(&self.m.abs() * &o.r) + &(&am * &self.r);
        let den = &am * &(&am - &o.r);
        Ball { m: &self.m / &o.m, r: (&num / &den).upper() }
    }
    fn union(&self, o: &Ball) -> Ball {
        Ball::from_iv(&self.iv().hull(&o.iv()))
    }
    fn upper_pt(&self) -> Interval {
        self.iv().upper()
    }
    fn lower_pt(&self) -> Interval {
        self.iv().lower()
    }
}

fn tm_ball_range(y: &Ball) -> Ball {
    Ball::from_iv(&tm_pt(&y.upper_pt())).union(&Ball::from_iv(&tm_pt(&y.lower_pt())))
}

struct TiltB {
    p: u32,
    one: Ball,
    c: Ball,
    io: Ball,
    b: Ball,
    brho: Ball,
    tau: Ball,
}

impl TiltB {
    fn new(r: &Rect, rev: bool, p: u32) -> TiltB {
        let one = Ball::q(Q::int(1), p);
        let c = Ball::q(r.c0, p).union(&Ball::q(r.c1, p));
        let io = Ball::q(r.i0, p).union(&Ball::q(r.i1, p));
        let b = if rev { c.sub(&one) } else { one.clone() };
        let brho = if rev { one.sub(&one.div(&c)) } else { one.div(&c) };
        let (bmin, bmax) = if rev { (r.c0.sub(Q::int(1)), r.c1.sub(Q::int(1))) } else { (Q::int(1), Q::int(1)) };
        let t0 = r.i0.div(Q::int(1).add(bmax.mul(r.i0)));
        let t1 = r.i1.div(Q::int(1).add(bmin.mul(r.i1)));
        let tau = Ball::q(t0, p).union(&Ball::q(t1, p));
        TiltB { p, one, c, io, b, brho, tau }
    }
    fn residual(&self, th: Q) -> Interval {
        let t = Ball::q(th, self.p);
        let a = Ball::from_iv(&tm_pt(&th.iv(self.p)));
        let inner = self.brho.sub(&tm_ball_range(&t.mul(&self.tau)));
        a.sub(&self.one.div(&self.c)).add(&self.tau.mul(&inner)).iv()
    }
    fn lower_bracket(&self) -> Q {
        let (mut lo, mut hi) = (Q::int(0), Q::int(32));
        for _ in 0..13 {
            let mid = lo.mid(hi);
            if self.residual(mid).gt(&Interval::zero(self.p)) {
                lo = mid
            } else {
                hi = mid
            }
        }
        lo
    }
    fn upper_bracket(&self, lo0: Q) -> Q {
        let (mut lo, mut hi) = (lo0, Q::int(32));
        for _ in 0..13 {
            let mid = lo.mid(hi);
            if self.residual(mid).lt(&Interval::zero(self.p)) {
                hi = mid
            } else {
                lo = mid
            }
        }
        hi
    }
}

fn var_lower_ball(r: &Rect, rev: bool, p: u32) -> Option<Interval> {
    let t = TiltB::new(r, rev, p);
    let lo = t.lower_bracket();
    if lo.is_zero() {
        return None;
    }
    let one = &t.one;
    let two = Ball::q(Q::int(2), p);
    let f1 = one.add(&t.b.mul(&t.io));
    let f2 = one.sub(&two.div(&t.c)).add(&t.b.sub(one).mul(&t.io));
    let num = t.c.mul(&t.c).mul(&f1).mul(&f2);
    let den = one.add(&t.c.mul(&t.io)).mul(&Ball::from_iv(&lo.iv(p).expm1()));
    Some(one.sub(&num.div(&den)).iv())
}

fn grad_ball(r: &Rect, rev: bool, p: u32) -> Option<Interval> {
    let t = TiltB::new(r, rev, p);
    if !t.residual(Q::int(32)).lt(&Interval::zero(p)) {
        return None;
    }
    let lo = t.lower_bracket();
    let hi = t.upper_bracket(lo);
    let th = Ball::q(lo, p).union(&Ball::q(hi, p));
    let one = &t.one;
    let inv = one.div(&one.add(&t.b.mul(&t.io)));
    let l1 = Ball::from_iv(&lq_pt(&r.c1.mul(r.i1).iv(p)));
    let l0 = Ball::from_iv(&lq_pt(&r.c0.mul(r.i0).iv(p)));
    let lqr = l1.union(&l0);
    let inner = t.brho.sub(&tm_ball_range(&th.mul(&t.tau)));
    let br = t.c.mul(&lqr).sub(&t.b.mul(&inv)).add(&th.mul(&inner).mul(&inv.mul(&inv)));
    Some(one.add(&t.c.mul(&t.io)).mul(&br).iv())
}

#[derive(Clone, Copy)]
pub struct Cell(Rect);
impl std::fmt::Debug for Cell {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{:?}", self.0)
    }
}

pub fn var_cover(c0: Q, c1: Q, vstar: Q, ratio: i64, limit: Q, rev: bool, p: u32, threads: usize) -> Result<CoverOut<Cell>, String> {
    let start = vec![Cell(Rect { c0, c1, i0: Q::int(0), i1: Q::int(1) })];
    cover::run(start, threads, |cell: &Cell, _| {
        let r = cell.0;
        let vs = vstar.iv(p);
        if let Some(v) = var_lower_ball(&r, rev, p) {
            if v.gt(&vs) {
                return Verdict::Accept { margin: lo_str(&(&v.lower() - &vs), 25), enclosure: String::new() };
            }
        }
        let (wc, wi) = (r.c1.sub(r.c0), r.i1.sub(r.i0));
        if wc.div(Q::int(ratio)) > wi {
            Verdict::Split(r.halve_c().iter().map(|x| Cell(*x)).collect())
        } else if wi > limit {
            Verdict::Split(r.halve_i().iter().map(|x| Cell(*x)).collect())
        } else {
            Verdict::Fatal("ball-mode variance cell at the width limit".into())
        }
    })
}

pub fn grad_cover(c0: Q, c1: Q, eps: Q, rev: bool, p: u32, threads: usize) -> Result<CoverOut<Cell>, String> {
    let start = vec![Cell(Rect { c0, c1, i0: Q::int(0), i1: Q::r(1, 7) })];
    cover::run(start, threads, |cell: &Cell, _| {
        let r = cell.0;
        let e = eps.iv(p);
        match grad_ball(&r, rev, p) {
            None => return Verdict::Fatal("ball-mode R(32) < 0 not certified".into()),
            Some(d) => {
                if d.lt(&e) && d.gt(&-&e) {
                    return Verdict::Accept { margin: lo_str(&(&e - &d.abs().upper()), 25), enclosure: String::new() };
                }
            }
        }
        let (wc, wi) = (r.c1.sub(r.c0), r.i1.sub(r.i0));
        if wc.div(Q::int(3)) > wi.mul(Q::int(7)) {
            Verdict::Split(r.halve_c().iter().map(|x| Cell(*x)).collect())
        } else if wi > Q::r(1, 65536) {
            Verdict::Split(r.halve_i().iter().map(|x| Cell(*x)).collect())
        } else {
            Verdict::Fatal("ball-mode gradient cell at the width limit".into())
        }
    })
}

/// Runs the variance and gradient covers of the three rows in ball mode at
/// `p` bits and prints the leaf counts beside the transcripts' counts.
pub fn run(p: u32, threads: usize) {
    println!("diag-ball: midpoint-radius emulation at {} bits (diagnostic, not a certificate)", p);
    let rows: [(&str, Q, Q, Q, i64, Q, (u64, u64)); 3] = [
        ("variance [4,5.5] > 0.54", Q::int(4), Q::r(11, 2), Q::dec("0.54"), 2, Q::r(1, 8192), (172, 23)),
        ("variance [5.5,6] > 2/3", Q::r(11, 2), Q::int(6), Q::r(2, 3), 3, Q::r(1, 65536), (109, 5)),
        ("variance [6,9] > 2/3", Q::int(6), Q::int(9), Q::r(2, 3), 3, Q::r(1, 65536), (137, 11)),
    ];
    for (name, c0, c1, vs, ratio, lim, tr) in rows {
        let f = var_cover(c0, c1, vs, ratio, lim, false, p, threads).map(|s| s.leaves.len());
        let r = var_cover(c0, c1, vs, ratio, lim, true, p, threads).map(|s| s.leaves.len());
        println!("  {:<28} ball-mode forward {:?}, reversed {:?}; transcript {} / {}", name, f, r, tr.0, tr.1);
    }
    let grows: [(&str, Q, Q, Q, (u64, u64)); 3] = [
        ("gradient [4,5.5] < 0.165", Q::int(4), Q::r(11, 2), Q::dec("0.165"), (1423, 2220)),
        ("gradient [5.5,6] < 0.115", Q::r(11, 2), Q::int(6), Q::dec("0.115"), (985, 1551)),
        ("gradient [6,9] < 0.095", Q::int(6), Q::int(9), Q::dec("0.095"), (7765, 18690)),
    ];
    for (name, c0, c1, eps, tr) in grows {
        let f = grad_cover(c0, c1, eps, false, p, threads).map(|s| s.leaves.len());
        let r = grad_cover(c0, c1, eps, true, p, threads).map(|s| s.leaves.len());
        println!("  {:<28} ball-mode forward {:?}, reversed {:?}; transcript {} / {}", name, f, r, tr.0, tr.1);
    }
}
