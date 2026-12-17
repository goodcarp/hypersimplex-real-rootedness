//! The skip decision for the first root of a section, computed one-sided.
//!
//! To skip a whole section (h0 = 0) the program needs only an UPPER bound of
//! log T(theta_0) (and, for the tail rule, upper bounds of a few related
//! numbers). This module computes such upper bounds with single correctly
//! rounded MPFR operations (`ivl::Float`), each rounded in the direction that
//! keeps it a lower bound ("_lo") or an upper bound ("_hi") of the exact
//! quantity named, from the endpoints of the interval enclosures built by
//! `eval`. It works at FP bits: only the tightness, not the validity, depends
//! on that.
//!
//! Every function returns None (no skip) if an intermediate is NaN or
//! infinite or a sign it relies on is not proved; the caller then uses the
//! interval path. A returned bound is only ever used through a strict
//! comparison with log tau rounded down, so a NaN can never lead to a skip
//! (`Float::cmp_f` returns None for NaN, which is read as "not below").
//! SOUNDNESS.md section 3 repeats the argument line by line.

use crate::eval::{Angle, Bound, NodeLogs, Tables, TailBranch, TailProof};
use ivl::{Float, Rnd, Interval};
use ivl::mpfr::{Fn1, Fn2};
use std::cmp::Ordering;

use Rnd::{Down, Up};

/// Working precision of the one-sided bounds.
pub const FP: u32 = 64;

fn lo(x: &Interval) -> Option<&Float> {
    x.endpoints().map(|e| e.0)
}

fn hi(x: &Interval) -> Option<&Float> {
    x.endpoints().map(|e| e.1)
}

fn add(a: &Float, b: &Float, r: Rnd) -> Float {
    Float::apply2(Fn2::Add, a, b, FP, r)
}

fn sub(a: &Float, b: &Float, r: Rnd) -> Float {
    Float::apply2(Fn2::Sub, a, b, FP, r)
}

fn mul(a: &Float, b: &Float, r: Rnd) -> Float {
    Float::apply2(Fn2::Mul, a, b, FP, r)
}

fn finite(xs: &[&Float]) -> bool {
    xs.iter().all(|x| x.is_finite())
}

/// a < b, proved (false if either is NaN).
pub fn below(a: &Float, b: &Float) -> bool {
    a.cmp_f(b) == Some(Ordering::Less)
}

fn positive(a: &Float) -> bool {
    a.sign() == Some(Ordering::Greater)
}

/// Per-node one-sided data. Exists only when the sign of log r_j is proved
/// (x_j < 1 or x_j > 1).
pub struct NodeFast {
    pub x_lt1: bool,
    /// log r_j in [lr_lo, lr_hi]
    pub lr_lo: Float,
    pub lr_hi: Float,
    /// log ref_j >= logref_lo
    pub logref_lo: Float,
    /// log x_j = k log r_j: an upper bound if x < 1 (then < 0), a lower bound if x > 1 (then > 0)
    pub logx_b: Float,
}

pub fn node_fast(t: &Tables, nl: &NodeLogs) -> Option<NodeFast> {
    if !(nl.x_lt1 || nl.x_gt1) {
        return None;
    }
    let (lr_lo, lr_hi) = nl.log_r.endpoints()?;
    let k = Float::from_i64(i64::from(t.k), 64, Down); // exact
    // x < 1: log x = k log r <= k lr_hi (k > 0), rounded Up.
    // x > 1: log x = k log r >= k lr_lo, rounded Down.
    let logx_b = if nl.x_lt1 { mul(&k, lr_hi, Up) } else { mul(&k, lr_lo, Down) };
    let nf = NodeFast {
        x_lt1: nl.x_lt1,
        lr_lo: lr_lo.clone(),
        lr_hi: lr_hi.clone(),
        logref_lo: lo(&nl.log_ref)?.clone(),
        logx_b,
    };
    if finite(&[&nf.lr_lo, &nf.lr_hi, &nf.logref_lo, &nf.logx_b]) {
        Some(nf)
    } else {
        None
    }
}

/// One-sided bounds of one section at one node.
pub struct SecFast {
    /// lambda = (k/l) log r >= lam_lo
    pub lam_lo: Float,
    /// rho = exp(lambda) in [rho_lo, rho_hi]
    pub rho_lo: Float,
    pub rho_hi: Float,
    /// g = log(C(n,q)/l) + q lambda - log ref_j <= g_hi
    pub g_hi: Float,
    /// log T(theta_0) <= lt_hi
    pub lt_hi: Float,
}

/// Upper bound of log T(theta_0) of section q at the node. `a0` is the angle
/// data of root group 0 of the section (theta_0 = pi/l).
pub fn first_root(t: &Tables, q: u32, nf: &NodeFast, a0: &Angle) -> Option<SecFast> {
    let sec = &t.sections[q as usize];
    let (a_lo, a_hi) = sec.k_over_l.endpoints()?; // k/l in [a_lo, a_hi], a_lo > 0
    if !positive(a_lo) {
        return None;
    }
    // lambda = (k/l) log r. For log r < 0 the least product is a_hi * lr_lo and
    // the greatest a_lo * lr_hi; for log r > 0, a_lo * lr_lo and a_hi * lr_hi.
    let (lam_lo, lam_hi) = if nf.x_lt1 {
        (mul(a_hi, &nf.lr_lo, Down), mul(a_lo, &nf.lr_hi, Up))
    } else {
        (mul(a_lo, &nf.lr_lo, Down), mul(a_hi, &nf.lr_hi, Up))
    };
    // exp is increasing.
    let rho_lo = Float::apply1(Fn1::Exp, &lam_lo, FP, Down);
    let rho_hi = Float::apply1(Fn1::Exp, &lam_hi, FP, Up);
    let one = Float::from_i64(1, 64, Down); // exact
    let zero = Float::from_i64(0, 64, Down);
    // |1 - rho| >= e_lo >= 0: for x < 1 (rho <= rho_hi), 1 - rho >= 1 - rho_hi;
    // for x > 1 (rho >= rho_lo), rho - 1 >= rho_lo - 1; a negative value is
    // replaced by 0 (|1 - rho| >= 0), so that squaring keeps the direction.
    let e = if nf.x_lt1 { sub(&one, &rho_hi, Down) } else { sub(&rho_lo, &one, Down) };
    let e_lo = if positive(&e) { e } else { zero };
    let e2_lo = mul(&e_lo, &e_lo, Down); // (1 - rho)^2 >= e_lo^2, both factors >= 0
    // 2 rho (1 - cos theta_0) >= 2 rho_lo c_lo with rho >= rho_lo > 0 and
    // c = 1 - cos theta_0 >= c_lo > 0.
    let c_lo = lo(&a0.c)?;
    if !positive(c_lo) || !positive(&rho_lo) {
        return None;
    }
    let u_lo = mul(&rho_lo, c_lo, Down);
    let g2_lo = add(&e2_lo, &add(&u_lo, &u_lo, Down), Down); // |1 - v_0|^2 >= g2_lo > 0
    if !positive(&g2_lo) {
        return None;
    }
    let lg_lo = Float::apply1(Fn1::Log, &g2_lo, FP, Down); // log is increasing
    let nhalf = lo(&t.n_half)?; // n/2, exact
    let nl_lo = mul(nhalf, &lg_lo, Down); // (n/2) log|1 - v_0|^2 >= this
    // q lambda <= q lam_hi (q >= 0 exact)
    let qf = Float::from_i64(i64::from(q), 64, Down);
    let qlam_hi = mul(&qf, &lam_hi, Up);
    // g = w + q lambda - log ref <= w_hi - logref_lo + q lam_hi
    let w_hi = hi(&sec.w)?;
    let g_hi = add(&sub(w_hi, &nf.logref_lo, Up), &qlam_hi, Up);
    // log T(theta_0) = g - (n/2) log|1 - v_0|^2 <= g_hi - nl_lo
    let lt_hi = sub(&g_hi, &nl_lo, Up);
    if !finite(&[&lam_lo, &lam_hi, &rho_lo, &rho_hi, &g_hi, &lt_hi]) {
        return None;
    }
    Some(SecFast { lam_lo, rho_lo, rho_hi, g_hi, lt_hi })
}

/// log tau rounded down (a lower bound of log tau).
pub fn log_tau_lo(t: &Tables) -> Option<&Float> {
    lo(&t.log_tau)
}

/// The per-section rule with h0 = 0: returns (count, b) with count = l, the
/// number of roots of the section, and b = lt_hi + log(count) rounded Up, an
/// upper bound of log(l T(theta_0)). None if log(count) has no enclosure.
pub fn section_bound(t: &Tables, q: u32, sf: &SecFast) -> Option<(u32, Float)> {
    let count = t.sections[q as usize].l;
    let lc = hi(&t.log_count[count as usize])?;
    let b = add(&sf.lt_hi, lc, Up);
    if b.is_finite() {
        Some((count, b))
    } else {
        None
    }
}

/// b < log tau, proved (b compared exactly with the lower end of log tau).
pub fn below_log_tau(t: &Tables, b: &Float) -> bool {
    match log_tau_lo(t) {
        Some(ltau) => below(b, ltau),
        None => false,
    }
}

/// Is l T(theta_0) < tau proved? (The per-section rule with h0 = 0.)
pub fn section_below_tau(t: &Tables, q: u32, sf: &SecFast) -> bool {
    match section_bound(t, q, sf) {
        Some((_, b)) => below_log_tau(t, &b),
        None => false,
    }
}

/// The tail rule (see `eval::tail_below_tau` and SOUNDNESS.md section 4),
/// one-sided: is the sum over all roots of the sections q..k-1 proved to be
/// below tau? Returns what was proved, or None.
pub fn tail_below_tau(t: &Tables, q: u32, nf: &NodeFast, sf: &SecFast, a0: &Angle) -> Option<TailProof> {
    let sec = &t.sections[q as usize];
    let td = sec.tail.as_ref()?;
    let (cos_l, n_log_sin) = a0.tail.as_ref()?;
    let ltau = log_tau_lo(t)?;
    let (Some(lr_hi), Some(kql_hi), Some(nls_lo), Some(cos_lo)) = (hi(&td.log_ratio), hi(&td.log_kql), lo(n_log_sin), lo(cos_l)) else {
        return None;
    };
    // (i) delta < 0.
    //  x < 1: delta = log((n-q)/(q+1)) + log x * k/(l(l-1)) with log x <= logx_b < 0
    //         and coef >= coef_lo > 0, so log x * coef <= logx_b * coef_lo (Up).
    //  x > 1: delta = log((n-q)/(q+1)) - log x * (n-k)/(l(l-1)) with
    //         log x >= logx_b > 0 and coef >= coef_lo > 0, so
    //         log x * coef >= logx_b * coef_lo (Down), subtracted (Up).
    let delta_hi = if nf.x_lt1 {
        let c_lo = lo(&td.coef_lt)?;
        if !positive(c_lo) || positive(&nf.logx_b) {
            return None;
        }
        add(lr_hi, &mul(&nf.logx_b, c_lo, Up), Up)
    } else {
        let c_lo = lo(&td.coef_gt)?;
        if !positive(c_lo) || !positive(&nf.logx_b) {
            return None;
        }
        sub(lr_hi, &mul(&nf.logx_b, c_lo, Down), Up)
    };
    let zero = Float::from_i64(0, 64, Down);
    if !below(&delta_hi, &zero) {
        return None;
    }
    // (c): x < 1 and rho <= rho_hi < cos(pi/l)_lo, or x > 1 and
    // rho cos(pi/l) >= rho_lo cos_lo (Down) > 1 (cos_lo > 0). Bound (k-q) l T(theta_0).
    let one = Float::from_i64(1, 64, Down);
    let c_holds = if nf.x_lt1 {
        below(&sf.rho_hi, cos_lo)
    } else {
        positive(cos_lo) && below(&one, &mul(&sf.rho_lo, cos_lo, Down))
    };
    if c_holds {
        let b = add(&sf.lt_hi, kql_hi, Up);
        if below(&b, ltau) {
            return Some(TailProof { branch: TailBranch::C, log_bound: Bound::Up(b), delta: Bound::Up(delta_hi), x_lt1: nf.x_lt1 });
        }
    }
    // (c'): log((k-q) l) + g - n log sin(pi/l) [ - n lambda if x > 1 ], all as
    // upper bounds: g <= g_hi; -n log sin <= -nls_lo; -n lambda <= -n lam_lo.
    let mut b = sub(&add(&sf.g_hi, kql_hi, Up), nls_lo, Up);
    if !nf.x_lt1 {
        let n = Float::from_i64(i64::from(t.n), 64, Down); // exact
        b = sub(&b, &mul(&n, &sf.lam_lo, Down), Up);
    }
    if b.is_finite() && below(&b, ltau) {
        Some(TailProof { branch: TailBranch::CPrime, log_bound: Bound::Up(b), delta: Bound::Up(delta_hi), x_lt1: nf.x_lt1 })
    } else {
        None
    }
}
