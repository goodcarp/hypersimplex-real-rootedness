//! `count-b selftest`: evidence, not certification.
//!  1. tm, lq: the enclosures used by the certificates contain 1024-bit
//!     values of the closed forms.
//!  2. entropy: the bracket enclosure contains the entropy computed from a
//!     600-bit tilt solved by bisection in theta.
//!  3. Delta and Var/V: the rectangle enclosures contain the true values at
//!     sample points, computed from a 400-bit tilt.
//!  4. Negative controls: with a threshold moved past a true value, every
//!     check must REFUSE (Err / fatal), never pass.

use crate::fns::{approx, lq_pt, tm_pt};
use crate::q::Q;
use crate::tilt::Rect;
use crate::{budget, fourier, gradient, secant, variance};
use ivl::Interval;

fn tm_hp(y: &str) -> Interval {
    let p = 1024;
    let x = Interval::from_decimal(y, p).unwrap();
    let one = Interval::one(p);
    &(&one / &x) - &(&one / &x.expm1())
}

fn lq_hp(y: &str) -> Interval {
    let p = 1024;
    let x = Interval::from_decimal(y, p).unwrap();
    &(&x - &x.log1p()) / &x.sqr()
}

/// mean of the tilted law on {0..L-1} at theta (L real > 1): mu - L eta.
fn mean(theta: &Interval, l: &Interval) -> Interval {
    let one = Interval::one(theta.prec());
    let mu = &one / &theta.expm1();
    let eta = &one / &(theta * l).expm1();
    &mu - &(l * &eta)
}

/// theta with mean = beta, by bisection on [0, 64] at `p` bits (reference
/// values only).
fn solve_theta(l: &Interval, beta: &Interval, p: u32) -> Interval {
    let mut lo = Interval::zero(p);
    let mut hi = Interval::from_i64(64, p);
    let two = Interval::from_i64(2, p);
    for _ in 0..(p + 40) {
        let mid = (&(&lo + &hi) / &two).lower();
        if mean(&mid, l).gt(beta) {
            lo = mid; // the mean decreases in theta: the root is above mid
        } else {
            hi = mid;
        }
    }
    lo.hull(&hi)
}

/// (Delta, Var/V) at the point (c, v), orientation rev, from a 400-bit tilt.
fn truth(c: Q, v: Q, rev: bool) -> (Interval, Interval) {
    let p = 400;
    let ci = c.iv(p);
    let vi = v.iv(p);
    let one = Interval::one(p);
    let b = if rev { &ci - &one } else { one.clone() };
    let l = &vi + &b;
    let beta = &vi / &ci;
    let th = solve_theta(&l, &beta, p).lower();
    let mu = &one / &th.expm1();
    let eta = &one / &(&th * &l).expm1();
    let var = &(&mu * &(&one + &mu)) - &(&(&l * &l) * &(&eta * &(&one + &eta)));
    let vv = &beta * &(&one + &beta);
    let ratio = &var / &vv;
    let dphi = &th * &(&(&one / &ci) + &eta); // phi' = theta (rho + eta), C-K
    let dphi0 = &(&one + &(&ci / &vi)).log() / &ci;
    let delta = &(&vi * &(&vi + &ci)) * &(&dphi - &dphi0);
    (delta, ratio)
}

fn check(name: &str, ok: bool, fails: &mut u32) {
    println!("  {:<84} {}", name, if ok { "ok" } else { "FAIL" });
    if !ok {
        *fails += 1;
    }
}

fn ori(rev: bool) -> &'static str {
    if rev {
        "rev"
    } else {
        "fwd"
    }
}

pub fn run(prec: u32) -> u32 {
    let mut fails = 0;
    println!("[1] tm and lq enclosures against 1024-bit closed forms");
    for y in ["0.000000000000001", "0.000001", "0.03125", "0.5", "3", "16.0558", "-2", "-0.000000000000001"] {
        let mine = tm_pt(&Interval::from_decimal(y, prec).unwrap());
        check(&format!("tm({}) encloses", y), mine.encloses(&tm_hp(y)), &mut fails);
    }
    for y in ["0.000000000000001", "0.000001", "0.25", "1", "3.142857", "11"] {
        let mine = lq_pt(&Interval::from_decimal(y, prec).unwrap());
        check(&format!("lq({}) encloses", y), mine.encloses(&lq_hp(y)), &mut fails);
    }

    println!("[2] entropy enclosure against a 600-bit tilt");
    let cases: [(i64, Q); 6] =
        [(4, Q::r(1, 4)), (8, Q::r(7, 5)), (9, Q::r(3, 4)), (12, Q::r(10, 11)), (16, Q::r(9, 7)), (5, Q::r(1, 100))];
    for (l, beta) in cases {
        let p = 600;
        let li = Interval::from_i64(l, p);
        let bi = beta.iv(p);
        let th = solve_theta(&li, &bi, p).lower();
        let one = Interval::one(p);
        let z = &(&one - &(-&(&th * &li)).exp()) / &(&one - &(-&th).exp());
        let phi = &z.log() + &(&th * &bi);
        let mine = secant::entropy(l, beta, prec).unwrap();
        check(&format!("entropy(L={}, beta={}) = {:.12} encloses the 600-bit value", l, beta, approx(&phi)), mine.encloses(&phi.lower()), &mut fails);
    }

    println!("[3] Delta (identity (1)) and Var/V: rectangle enclosures contain true values");
    let pts: [(Q, Q, bool); 8] = [
        (Q::r(9, 2), Q::int(7), false),
        (Q::r(9, 2), Q::int(7), true),
        (Q::r(23, 4), Q::int(11), true),
        (Q::int(6), Q::int(7), false),
        (Q::r(17, 2), Q::int(40), true),
        (Q::r(21, 4), Q::r(7, 4), true),
        (Q::r(9, 2), Q::int(1), false),
        (Q::r(11, 2), Q::int(3), false),
    ];
    for (c, v, rev) in pts {
        let (delta, ratio) = truth(c, v, rev);
        let iota = Q::int(1).div(v);
        let h = Q::r(1, 4096);
        let r = Rect { c0: c.sub(h), c1: c.add(h), i0: iota.sub(h.mul(iota)), i1: iota.add(h.mul(iota)) };
        if v >= Q::int(7) {
            let bd = gradient::bound(&r, rev, prec).unwrap();
            check(&format!("Delta(c={}, v={}, {}) = {:.8} inside the rectangle bound", c, v, ori(rev), approx(&delta)), bd.encloses(&delta.lower()), &mut fails);
        }
        if let Some(lo) = variance::lower(&r, rev, prec) {
            check(&format!("Var/V(c={}, v={}, {}) = {:.8} >= the rectangle lower bound", c, v, ori(rev), approx(&ratio)), !ratio.lt(&lo.lower()), &mut fails);
        }
    }

    println!("[4] negative controls: a threshold moved past a true value must be refused");
    let threads = 6;
    let r = budget::row_budget(Q::int(4), Q::int(5), Q::dec("0.165"), Q::dec("1.57"), Q::dec("0.8517"), prec);
    check("row budget [4,5.5] with gate 0.8517 (value 0.85176) refused", r.is_err(), &mut fails);
    let r = budget::row_budget(Q::int(6), Q::int(4), Q::dec("0.095"), Q::dec("1.4"), Q::dec("0.7775"), prec);
    check("row budget [6,9] with gate 0.7775 (value 0.77757) refused", r.is_err(), &mut fails);
    let r = fourier::evaluate(
        &fourier::Row {
            name: "mutant",
            vstar: Q::r(2, 3),
            n_fl: 357,
            z_fl: Q::r(130, 3),
            smax_h: 300,
            floor: Q::dec("0.3876"),
            pstar: Q::dec("1.4"),
            sk: fourier::SkUpper::Beta(Q::r(1, 9)),
        },
        prec,
    );
    check("Fourier [5.5,6] with floor 0.3876 (low 0.38753) refused", r.is_err(), &mut fails);
    // variance: the true Var/V at (c, v) = (4, 1) forward, plus 0.001, as floor
    let (_, rat) = truth(Q::int(4), Q::int(1), false);
    let floor = Q::dec(&format!("{:.6}", approx(&rat) + 0.001));
    let r = variance::cover(Q::int(4), Q::r(11, 2), floor, 2, Q::r(1, 8192), false, prec, threads);
    check(&format!("variance floor {} on [4,5.5] fwd (true Var/V {:.6} at c=4, v=1) refused", floor, approx(&rat)), r.is_err(), &mut fails);
    // gradient: 0.999 times the true |Delta| at (11/2, 7) as epsilon
    for rev in [false, true] {
        let (d, _) = truth(Q::r(11, 2), Q::int(7), rev);
        let e = (approx(&d).abs() * 0.999 * 1e6).floor() / 1e6;
        let eps = Q::dec(&format!("{:.6}", e));
        let r = gradient::cover(Q::r(11, 2), Q::int(6), eps, rev, prec, threads);
        check(&format!("gradient eps {} on [5.5,6] {} (true |Delta| {:.6} at c=5.5, v=7) refused", eps, ori(rev), approx(&d).abs()), r.is_err(), &mut fails);
    }
    let cells = vec![secant::SCell { cl: Q::r(11, 2), ch: Q::int(6), m: 6, j: 7, root: 0 }];
    let r = secant::cover(cells, true, secant::Row { lambda0: Q::int(4), pstar: Q::int(40) }, prec, threads);
    check("secant [5.5,6] reversed j=7 with p_* = 40 refused", r.is_err(), &mut fails);
    let r = budget::eleven(prec);
    check("E.15 at its own gate passes (positive control)", r.is_ok(), &mut fails);
    fails
}
