//! The single evaluations: E.1/E.2 (universal point-mass bound and the row-one
//! prefactor), E.6 (the Fourier lower mean mass and the prefactor of a row),
//! E.11 (the row budget at the adverse corner). Each gate is a definite
//! interval comparison; a gate that is not certified is a refusal.
//!
//! Each evaluation is split into a `*_values` function (the enclosures, for
//! any parameters; tested against 60-digit reference values) and the gated
//! certificate function that applies the gates of the statement.

use crate::cover::{refuse, Refusal};
use crate::num::{iv, lo_str, Margin, Num};
use crate::q::Q;
use ivl::Interval;

pub struct Gate {
    pub name: String,
    pub value: Interval,
    pub rel: &'static str,
    pub thr: String,
    pub margin: Interval,
}

impl Gate {
    pub fn line(&self) -> String {
        format!(
            "  gate {:<44} {}  {} {}   certified margin >= {}",
            self.name,
            iv(&self.value, 32),
            self.rel,
            self.thr,
            lo_str(&self.margin, 6)
        )
    }
}

/// value < thr (definite), else refusal.
pub fn gate_lt(name: &str, value: &Interval, thr: &Interval, thr_s: &str, cell: &str) -> Result<Gate, Refusal> {
    if !value.lt(thr) {
        return Err(refuse(cell, name, format!("not certified: {} < {}", iv(value, 32), thr_s)));
    }
    Ok(Gate { name: name.into(), value: value.clone(), rel: "<", thr: thr_s.into(), margin: thr - value })
}

/// value > thr (definite), else refusal.
pub fn gate_gt(name: &str, value: &Interval, thr: &Interval, thr_s: &str, cell: &str) -> Result<Gate, Refusal> {
    if !value.gt(thr) {
        return Err(refuse(cell, name, format!("not certified: {} > {}", iv(value, 32), thr_s)));
    }
    Ok(Gate { name: name.into(), value: value.clone(), rel: ">", thr: thr_s.into(), margin: value - thr })
}

pub struct Single {
    pub gates: Vec<Gate>,
    pub shown: Vec<(String, Interval)>,
}

impl Single {
    /// The least certified gate margin (rounded down), by `num::least_of`.
    pub fn least(&self) -> Option<(Margin, String)> {
        crate::num::least_of(self.gates.iter().map(|g| (Margin::of(&g.margin), g.name.clone())))
    }
}

/// E.1/E.2 enclosures at an even n and a rational z:
/// d* = 4 sin(1/2)^2; lhs = (n-1) d* z;
/// core = sqrt(n) exp(lgamma((n-1)/2) - lgamma(n/2)) / (2 sqrt(pi) 23/24);
/// far = sqrt(z) (1 + d* z/n)^(-n/2); total = core + far;
/// root = sqrt(6 pi e (1 + 1/780)); pref = total root.
pub struct E1Vals {
    pub dstar: Interval,
    pub lhs: Interval,
    pub core: Interval,
    pub far: Interval,
    pub total: Interval,
    pub root: Interval,
    pub pref: Interval,
}

pub fn e1_values(num: &Num, n_even: i64, z: Q) -> E1Vals {
    assert!(n_even >= 4 && n_even % 2 == 0, "E.1 values: n must be even and >= 4");
    let n = num.i(n_even);
    let z = num.q(z);
    let one = num.i(1);
    let dstar = &num.i(4) * &num.r(1, 2).sin().sqr();
    let lhs = &(&(&n - &one) * &dstar) * &z;
    let lg = &num.q(Q::ratio(n_even - 1, 2)).lgamma() - &num.q(Q::ratio(n_even, 2)).lgamma();
    let core = &(&n.sqrt() * &lg.exp()) / &(&(&num.i(2) * &num.pi().sqrt()) * &num.r(23, 24));
    let far = &z.sqrt() * &(&one + &(&(&dstar * &z) / &n)).powi(-(n_even / 2));
    let total = &core + &far;
    let e = one.exp();
    let c780 = &one + &num.r(1, 780);
    let root = (&(&(&num.i(6) * &num.pi()) * &e) * &c780).sqrt();
    let pref = &total * &root;
    E1Vals { dstar, lhs, core, far, total, root, pref }
}

/// E.1 and E.2 at n = 132, z = 65/3 (count-low-6.txt line 1), with the gates
/// (n-1) d* z > n, core + far < pm_thr and the prefactor < pref_thr.
pub fn e1_e2(num: &Num, n_even: i64, z: Q, pm_thr: Q, pref_thr: Q) -> Result<Single, Refusal> {
    let cell = format!("E.1/E.2 single point n={}, z={}", n_even, z);
    let cell = cell.as_str();
    let v = e1_values(num, n_even, z);
    let n = num.i(n_even);
    let mut gates = Vec::new();
    let mut shown = Vec::new();
    // far decreases from z on: (n-1) d* z > n
    gates.push(gate_gt("(n-1) d* z > n", &v.lhs, &n, &format!("{}", n_even), cell)?);
    shown.push(("d* = 4 sin(1/2)^2".into(), v.dstar.clone()));
    shown.push(("core".into(), v.core.clone()));
    shown.push((format!("far({})", z), v.far.clone()));
    gates.push(gate_lt("point-mass upper core+far < .425", &v.total, &num.q(pm_thr), &pm_thr.exact_str(), cell)?);
    shown.push(("sqrt(6 pi e (1+1/780))".into(), v.root.clone()));
    gates.push(gate_lt("row-one prefactor (core+far)sqrt(6pi e(1+1/780)) < 3.05", &v.pref, &num.q(pref_thr), &pref_thr.exact_str(), cell)?);
    Ok(Single { gates, shown })
}

/// E.6 for one row: rectangles of width 1/100 up to smax, the tangent tail,
/// the far term at (nfl, zfl); low and the prefactor .425/(low sqrt(v*)).
#[derive(Clone, Debug)]
pub struct RowE6 {
    pub nfl: i64,
    pub zfl: Q,
    pub vstar: Q,
    pub beta_lo: Q,
    pub smax_hundredths: i64,
    pub low_floor: Q,
    pub pstar: Q,
}

pub struct E6Vals {
    pub kk: Interval,
    pub last_x: Interval,
    pub last_ph: Interval,
    pub rect: Interval,
    pub tail: Interval,
    pub lhs: Interval,
    pub far: Interval,
    pub low: Interval,
    pub pref: Interval,
}

/// The E.6 enclosures of a row. The rectangle gates s^2/(2 nfl) < 1 and
/// ph(s) < pi/2 are checked at every s here (the formula needs them).
pub fn e6_values(num: &Num, row: &RowE6, cell: &str) -> Result<E6Vals, Refusal> {
    let one = num.i(1);
    let nfl = num.i(row.nfl);
    let vstar = num.q(row.vstar);
    let b = row.beta_lo;
    // (sk/sqrt n)_upper = sqrt(9 + 1/(b(1+b))) / (v* sqrt(nfl))
    let inner = Q::int(9) + Q::int(1) / (b * (Q::int(1) + b));
    let kk = &num.q(inner).sqrt() / &(&vstar * &nfl.sqrt());
    let ach = num.q(Q::ratio(23, 24) * Q::ratio(23, 24));
    let half_pi = &num.pi() / &num.i(2);
    let mut rect = num.i(0);
    let mut last_ph = num.i(0);
    let mut last_x = num.i(0);
    for i in 1..=row.smax_hundredths {
        let s = Q::ratio(i, 100);
        // x = s^2/(2 nfl) exactly as a rational
        let xq = s * s / Q::int(2 * row.nfl);
        let x = num.q(xq);
        if !x.lt(&one) {
            return Err(refuse(cell, format!("s^2/(2nfl) < 1 at s={}", s), iv(&x, 20)));
        }
        let om = num.q(Q::int(1) - xq);
        let ph = &(&kk * &num.q(s * s * s)) / &(&num.i(6) * &om);
        if !ph.lt(&half_pi) {
            return Err(refuse(cell, format!("ph(s) < pi/2 at s={}", s), iv(&ph, 20)));
        }
        let g = &om.powi(row.nfl) * &ph.cos();
        rect = &rect + &(&g / &num.i(100));
        last_ph = ph;
        last_x = x;
    }
    let smax = Q::ratio(row.smax_hundredths, 100);
    // tail = A^(1-nfl/2) nfl / (2 ach smax (nfl/2 - 1)), A = 1 + ach smax^2/nfl
    let a = &one + &(&(&ach * &num.q(smax * smax)) / &nfl);
    let e1 = num.q(Q::int(1) - Q::ratio(row.nfl, 2));
    let tail = &(&a.powr(&e1) * &nfl) / &(&(&(&num.i(2) * &ach) * &num.q(smax)) * &num.q(Q::ratio(row.nfl, 2) - Q::int(1)));
    let dstar = &num.i(4) * &num.r(1, 2).sin().sqr();
    let zfl = num.q(row.zfl);
    let lhs = &(&zfl * &(&nfl - &one)) * &dstar;
    let far = &zfl.sqrt() * &(&one + &(&(&dstar * &zfl) / &nfl)).powr(&num.q(Q::ratio(-row.nfl, 2)));
    let pi = num.pi();
    let low = &(&(&rect - &tail) / &pi) - &far;
    let pref = &num.r(17, 40) / &(&low * &vstar.sqrt());
    Ok(E6Vals { kk, last_x, last_ph, rect, tail, lhs, far, low, pref })
}

pub fn e6(num: &Num, row: &RowE6, label: &str) -> Result<Single, Refusal> {
    let cell = format!("E.6 single evaluation, row {}", label);
    let cell = cell.as_str();
    let v = e6_values(num, row, cell)?;
    let nfl = num.i(row.nfl);
    let pi = num.pi();
    let mut gates = Vec::new();
    gates.push(gate_gt("zfl (nfl-1) d* > nfl", &v.lhs, &nfl, &format!("{}", row.nfl), cell)?);
    let mut shown = Vec::new();
    shown.push(("(sk/sqrt n)_upper".into(), v.kk.clone()));
    shown.push((format!("largest s^2/(2nfl) (s = smax), gated < 1"), v.last_x.clone()));
    shown.push((format!("ph(smax), gated < pi/2 at every s"), v.last_ph.clone()));
    shown.push(("rect/pi".into(), &v.rect / &pi));
    shown.push(("tail/pi".into(), &v.tail / &pi));
    shown.push(("far term".into(), v.far.clone()));
    gates.push(gate_gt("mean lower `low` > floor", &v.low, &num.q(row.low_floor), &row.low_floor.exact_str(), cell)?);
    gates.push(gate_lt("prefactor .425/(low sqrt v*) < p*", &v.pref, &num.q(row.pstar), &row.pstar.exact_str(), cell)?);
    Ok(Single { gates, shown })
}

/// E.10/E.11 parameters of one row budget at the corner u = 8, k = 65.
#[derive(Clone, Debug)]
pub struct E11Params {
    pub c0: Q,
    pub lam0: i64,
    pub eps: Q,
    pub pstar: Q,
    pub loose: bool,
}

pub struct E11Vals {
    pub sinarg: Interval,
    pub trig: Interval,
    pub uc: Interval,
    pub vc: Interval,
    pub rp: Interval,
    pub rm: Interval,
    pub t1: Interval,
    pub t2: Interval,
    pub upper_part: Interval,
    pub lower_part: Interval,
    pub zero_t: Interval,
    pub total: Interval,
}

pub fn e11_values(num: &Num, p: &E11Params) -> E11Vals {
    let (c0, lam0, eps, pstar, loose) = (p.c0, p.lam0, p.eps, p.pstar, p.loose);
    let one = num.i(1);
    let l0 = Q::int(lam0);
    let pi = num.pi();
    let sinarg = &pi * &num.q(Q::int(1) / (c0 * l0) + Q::ratio(1, 65));
    let trig = if loose {
        num.q(Q::ratio(5, 2) / l0 * (Q::int(2) / (c0 * l0) + Q::ratio(1, 65)))
    } else {
        &(&pi.sqr() / &num.q(Q::int(4) * l0)) * &num.q(Q::ratio(1, 65) + Q::int(2) / (l0 * (Q::int(8) + c0)))
    };
    let ufac = (Q::ratio(1, 2) - eps) * Q::ratio(16, 17) * (Q::int(8) + c0) / (Q::ratio(17, 2) + c0);
    let uc = &num.q(ufac) - &trig;
    let vq = Q::ratio(1, 2) - eps / Q::int(2) * (Q::int(1) + Q::ratio(8, 7) * (Q::int(8) + c0) / (Q::int(7) + c0));
    let vc = num.q(vq);
    let lam = num.i(lam0);
    let rp = (-(&lam * &uc)).exp();
    let rm = (-(&lam * &vc)).exp();
    let t1 = &(&num.i(7) * &vc) - &num.q(Q::int(1) / (Q::int(2) * l0));
    let t2 = &(&lam * &vc) - &num.q(Q::ratio(1, 8) + Q::int(1) / (Q::int(8) + c0));
    let rm2 = rm.sqr();
    let om = &one - &rm2;
    let up = &rp / &(&one - &rp.sqr());
    let lowfirst = &num.r(8, 7) * &rm;
    let low3 = &(&num.i(4) * &rm.powi(3)) / &om;
    let low5 = &(&num.i(2) * &rm.powi(5)) / &om.sqr();
    let bracket = &(&(&up + &lowfirst) + &low3) + &low5;
    let zero_t = &(&(&num.i(5) * &lam.sqrt()) * &num.q(Q::int(8) * (Q::int(1) + Q::int(8) / c0))) * &(-(&num.i(7 * lam0) * &vc)).exp();
    let total = &(&num.q(pstar) * &bracket) + &zero_t;
    let upper_part = &num.q(pstar) * &up;
    let lower_part = &num.q(pstar) * &(&(&lowfirst + &low3) + &low5);
    E11Vals { sinarg, trig, uc, vc, rp, rm, t1, t2, upper_part, lower_part, zero_t, total }
}

/// E.11 row budget at the corner u = 8, c = c0, lambda = lambda0, k = 65,
/// with every gate of E.10/E.11 and the budget < thr.
pub fn e11(num: &Num, p: &E11Params, thr: Q, label: &str) -> Result<Single, Refusal> {
    let cell = format!("E.11 single corner, {}", label);
    let cell = cell.as_str();
    let one = num.i(1);
    let zero = num.i(0);
    let v = e11_values(num, p);
    let mut gates = Vec::new();
    let mut shown = Vec::new();
    gates.push(gate_lt("sine argument pi(1/(c0 l0)+1/65) < 1", &v.sinarg, &one, "1", cell)?);
    shown.push((if p.loose { "trig (looser form)".into() } else { "trig".into() }, v.trig.clone()));
    gates.push(gate_gt("U_c > 0", &v.uc, &zero, "0", cell)?);
    gates.push(gate_gt("V_c > 0", &v.vc, &zero, "0", cell)?);
    gates.push(gate_lt("r+ = exp(-l0 U_c) < 1", &v.rp, &one, "1", cell)?);
    gates.push(gate_lt("r- = exp(-l0 V_c) < 1", &v.rm, &one, "1", cell)?);
    gates.push(gate_gt("derivative test 7V_c - 1/(2 l0) > 0", &v.t1, &zero, "0", cell)?);
    gates.push(gate_gt("derivative test l0 V_c - 1/8 - 1/(8+c0) > 0", &v.t2, &zero, "0", cell)?);
    shown.push(("U_c".into(), v.uc.clone()));
    shown.push(("V_c".into(), v.vc.clone()));
    shown.push(("upper odd p* r+/(1-r+^2)".into(), v.upper_part.clone()));
    shown.push(("lower odd p*[(8/7)r- + ...]".into(), v.lower_part.clone()));
    shown.push(("zero term".into(), v.zero_t.clone()));
    gates.push(gate_lt("row budget (E.11.1)", &v.total, &num.q(thr), &thr.exact_str(), cell)?);
    Ok(Single { gates, shown })
}
