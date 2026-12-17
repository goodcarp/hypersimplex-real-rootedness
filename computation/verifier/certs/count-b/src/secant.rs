//! E.13: the secant certificate (E.12.2) < 0.99 on ratio slabs, for the
//! active indices j_act = 3..7, one orientation per cover.

use crate::cover::{self, CoverOut, Verdict};
use crate::fns::lo_str;
use crate::q::Q;
use ivl::Interval;
use std::cell::RefCell;
use std::collections::HashMap;

/// Number of bisection steps on r_theta in [0, 1] (E.13 MACHINE (a)).
pub const ENTROPY_STEPS: u32 = 38;

thread_local! {
    static ENTROPY_CACHE: RefCell<HashMap<(i64, i128, i128, u32), Interval>> = RefCell::new(HashMap::new());
}

/// The EXACT sign of av_L(r) - beta at the dyadic r = p / 2^s in (0, 1),
/// av_L(r) = r/(1-r) - L r^L/(1-r^L) (E.13). Multiplying by
/// (1-r)(1-r^L) b > 0 (beta = a/b, b > 0) gives the polynomial
///   T(r) = b r (1 - r^L) - b L r^L (1 - r) - a (1 - r)(1 - r^L),
/// whose value is a dyadic rational. It is evaluated at a precision large
/// enough for every operation to be exact (checked: the result must be a
/// point interval), so its sign is decided exactly.
pub fn exact_sign(l: i64, r: Q, beta: Q) -> std::cmp::Ordering {
    assert!(r.is_pos() && r < Q::int(1));
    // r = p / 2^s with s <= ENTROPY_STEPS; all terms have denominators
    // dividing 2^(s (L+1)); numerators are below 2^(s (L+1)) b L a.
    let bits = (ENTROPY_STEPS as i64 + 2) * (l + 2) + 3 * 128 + 64;
    let p = bits as u32;
    let rr = r.iv(p);
    let one = Interval::one(p);
    let a = Q::new(beta.n, 1).iv(p);
    let b = Q::new(beta.d, 1).iv(p);
    let ll = Interval::from_i64(l, p);
    let rl = rr.powi(l);
    let one_m_r = &one - &rr;
    let one_m_rl = &one - &rl;
    let t1 = &(&b * &rr) * &one_m_rl;
    let t2 = &(&(&b * &ll) * &rl) * &one_m_r;
    let t3 = &(&a * &one_m_r) * &one_m_rl;
    let t = &(&t1 - &t2) - &t3;
    assert!(t.is_point(), "exact sign evaluation was not exact (precision {} bits)", p);
    let z = Interval::zero(p);
    if t.gt(&z) {
        std::cmp::Ordering::Greater
    } else if t.lt(&z) {
        std::cmp::Ordering::Less
    } else {
        std::cmp::Ordering::Equal
    }
}

/// log Zp(r), Zp(r) = (1 - r^L)/(1 - r) = sum_{i<L} r^i, Zp(1) = L.
pub fn log_zp(l: i64, r: Q, prec: u32) -> Interval {
    if r == Q::int(1) {
        return Interval::from_i64(l, prec).log();
    }
    let one = Interval::one(prec);
    let rr = r.iv(prec);
    (&(&one - &rr.powi(l)) / &(&one - &rr)).log()
}

/// The tilted entropy Phi_L(beta) = min_{theta >= 0} [log Zp(e^-theta) + theta beta]
/// at the exact rational beta, enclosed (E.13 "One entropy value",
/// MACHINE (a)). Err on a failed requirement (fail closed).
pub fn entropy(l: i64, beta: Q, prec: u32) -> Result<Interval, String> {
    let key = (l, beta.n, beta.d, prec);
    if let Some(v) = ENTROPY_CACHE.with(|c| c.borrow().get(&key).cloned()) {
        return Ok(v);
    }
    let v = entropy_uncached(l, beta, prec)?;
    ENTROPY_CACHE.with(|c| c.borrow_mut().insert(key, v.clone()));
    Ok(v)
}

fn entropy_uncached(l: i64, beta: Q, prec: u32) -> Result<Interval, String> {
    if beta.is_zero() {
        return Ok(Interval::zero(prec));
    }
    let two_beta = beta.mul(Q::int(2));
    if two_beta == Q::int(l - 1) {
        return Ok(Interval::from_i64(l, prec).log());
    }
    if !(two_beta.is_pos() && two_beta < Q::int(l - 1)) {
        return Err(format!("entropy: requirement 0 < 2 beta < L - 1 fails at L = {}, beta = {}", l, beta));
    }
    let mut lo = Q::int(0);
    let mut hi = Q::int(1);
    for _ in 0..ENTROPY_STEPS {
        let mid = lo.mid(hi);
        match exact_sign(l, mid, beta) {
            // av(mid) < beta: av increases in r, so the root is above mid.
            std::cmp::Ordering::Less => lo = mid,
            std::cmp::Ordering::Greater => hi = mid,
            std::cmp::Ordering::Equal => {
                lo = mid;
                hi = mid;
                break;
            }
        }
    }
    if !lo.is_pos() {
        return Err(format!("entropy: lower bracket r_lo = 0 at L = {}, beta = {}", l, beta));
    }
    // On [r_lo, r_hi], log Zp increases and -beta log r decreases in r.
    let b = beta.iv(prec);
    let log_hi = if hi == Q::int(1) { Interval::zero(prec) } else { hi.iv(prec).log() };
    let log_lo = lo.iv(prec).log();
    let lower = &log_zp(l, lo, prec) - &(&b * &log_hi);
    let upper = &log_zp(l, hi, prec) - &(&b * &log_lo);
    Ok(lower.hull(&upper))
}

/// One secant slab cell: c in [cl, ch] (cl = ch for a singleton), with
/// m = ceil(c) fixed on the slab. `root` is the index of the start cell it
/// descends from (for the cover check; it is not printed).
#[derive(Clone, Copy)]
pub struct SCell {
    pub cl: Q,
    pub ch: Q,
    pub m: i64,
    pub j: i64,
    pub root: usize,
}

impl std::fmt::Debug for SCell {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "c in [{}, {}], m = {}, j_act = {}", self.cl, self.ch, self.m, self.j)
    }
}

pub struct Row {
    pub lambda0: Q,
    pub pstar: Q,
}

pub fn v_at(i: i64, c: Q, m: i64, rev: bool) -> Q {
    if rev {
        Q::int(i + m).sub(c)
    } else {
        Q::int(i)
    }
}

pub fn lam_at(i: i64, m: i64, rev: bool) -> i64 {
    if rev {
        i + m - 1
    } else {
        i + 1
    }
}

/// phi(v_i) enclosed on the whole slab: the hull of the two slab-end
/// entropies (the mean v_i/c decreases in c and stays at or below the
/// uniform mean, where the entropy is nondecreasing in the mean; E.13).
pub fn phi_slab(i: i64, s: &SCell, rev: bool, prec: u32) -> Result<Interval, String> {
    let l = lam_at(i, s.m, rev);
    let bh = v_at(i, s.ch, s.m, rev).div(s.ch);
    let bl = v_at(i, s.cl, s.m, rev).div(s.cl);
    Ok(entropy(l, bh, prec)?.hull(&entropy(l, bl, prec)?))
}

pub enum Val {
    Value(Interval),
    Refused(&'static str),
}

/// The adverse-end quantities of E.13 MACHINE (b) on one slab, each an
/// exact rational or an interval enclosing its range on the whole slab.
pub struct Parts {
    /// u_min = v_j(c_max), u_max = v_j(c_min) (exact)
    pub umin: Q,
    pub umax: Q,
    /// k0 = max(65, lambda0 u_min (1 + u_min/c_max)) (exact)
    pub k0q: Q,
    /// log(1 + c_min/u_max) <= log(1 + c/u) <= log(1 + c_max/u_min)
    pub a_lo: Interval,
    pub a_hi: Interval,
    /// pi^2 (1 + 2 u_max/c_min)/(4 k0^2), the largest sine term on the slab
    pub sine: Interval,
    pub u_sec: Interval,
    pub v_sec: Interval,
    pub z_sec: Interval,
}

/// The parts of (E.12.2) on the slab (E.13 MACHINE (b)).
pub fn parts(s: &SCell, rev: bool, row: &Row, prec: u32) -> Result<Parts, String> {
    let j = s.j;
    let phi0 = phi_slab(0, s, rev, prec)?;
    let phim = phi_slab(j - 1, s, rev, prec)?;
    let phij = phi_slab(j, s, rev, prec)?;
    let phip = phi_slab(j + 1, s, rev, prec)?;
    let umin = v_at(j, s.ch, s.m, rev);
    let umax = v_at(j, s.cl, s.m, rev);
    // k0 = max(65, lambda0 u_min (1 + u_min/c_max)), an exact rational.
    let k0q = Q::int(65).max(row.lambda0.mul(umin).mul(Q::int(1).add(umin.div(s.ch))));
    let k0 = k0q.iv(prec);
    let cball = s.cl.iv(prec).hull(&s.ch.iv(prec));
    let a_lo = s.cl.div(umax).iv(prec).log1p(); // log(1 + c_min/u_max)
    let a_hi = s.ch.div(umin).iv(prec).log1p(); // log(1 + c_max/u_min)
    let pi = Interval::pi(prec);
    let sine_num = Q::int(1).add(Q::int(2).mul(umax).div(s.cl)).iv(prec);
    let sine = &(&(&pi * &pi) * &sine_num) / &(&Interval::from_i64(4, prec) * &k0.sqr());
    let u_sec = &(&a_lo - &sine) - &(&cball * &(&phip - &phij));
    let v_sec = &(&cball * &(&phij - &phim)) - &a_hi;
    let z_sec = &(&cball * &(&phij - &phi0)) - &(&Interval::from_i64(j, prec) * &a_hi);
    Ok(Parts { umin, umax, k0q, a_lo, a_hi, sine, u_sec, v_sec, z_sec })
}

/// (E.12.2) at the adverse ends of the slab, k at the exponent floor k0
/// (E.13 MACHINE (b)).
pub fn val(s: &SCell, rev: bool, row: &Row, prec: u32) -> Result<Val, String> {
    let j = s.j;
    let one = Interval::one(prec);
    let zero = Interval::zero(prec);
    let Parts { umin: _, umax, k0q, a_lo: _, a_hi: _, sine: _, u_sec, v_sec, z_sec } = parts(s, rev, row, prec)?;
    let k0 = k0q.iv(prec);
    if !u_sec.gt(&zero) {
        return Ok(Val::Refused("U_sec > 0 not certified"));
    }
    if !v_sec.gt(&zero) {
        return Ok(Val::Refused("V_sec > 0 not certified"));
    }
    if !(&k0 * &z_sec).gt(&one) {
        return Ok(Val::Refused("k0 Z_sec > 1 not certified"));
    }
    let r = (-&(&k0 * &u_sec)).exp();
    if !r.lt(&one) {
        return Ok(Val::Refused("r_sec < 1 not certified"));
    }
    let up = &r / &(&one - &r.sqr());
    let mut low = Interval::zero(prec);
    let mut h = 1;
    while h < j {
        let vmin = v_at(j - h, s.ch, s.m, rev);
        let ratio = umax.mul(umax.add(s.ch)).div(vmin.mul(vmin.add(s.cl)));
        let term = &ratio.iv(prec).sqrt() * &(-&(&(&Interval::from_i64(h, prec) * &k0) * &v_sec)).exp();
        low = &low + &term;
        h += 2;
    }
    let zpref = k0q.mul(umax).mul(Q::int(1).add(umax.div(s.cl))).iv(prec).sqrt();
    let zero_term = &(&Interval::from_i64(5, prec) * &zpref) * &(-&(&k0 * &z_sec)).exp();
    let value = &(&row.pstar.iv(prec) * &(&up + &low)) + &zero_term;
    Ok(Val::Value(value))
}

/// The rule of the cover of one slab for one j_act (E.13 MACHINE (b),
/// `cover`): accept if the value is certainly < 0.99; otherwise require
/// c_max - c_min > 2^-16 (hard failure) and halve the slab.
pub fn decide(s: &SCell, rev: bool, row: &Row, prec: u32) -> Verdict<SCell> {
    let gate = Q::r(99, 100);
    let limit = Q::r(1, 65536);
    let res = match val(s, rev, row, prec) {
        Ok(v) => v,
        Err(e) => return Verdict::Fatal(e),
    };
    let why = match res {
        Val::Value(v) => {
            let g = gate.iv(prec);
            if v.lt(&g) {
                let m = &g - &v.upper();
                return Verdict::Accept { margin: lo_str(&m, 25), enclosure: v.to_decimal_string(40) };
            }
            format!("value {} not certainly < 0.99", v.to_decimal_string(20))
        }
        Val::Refused(w) => w.to_string(),
    };
    if !(s.ch.sub(s.cl) > limit) {
        return Verdict::Fatal(format!("secant: {} and the slab width {} is at the limit 2^-16", why, s.ch.sub(s.cl)));
    }
    let mid = s.cl.mid(s.ch);
    Verdict::Split(vec![SCell { ch: mid, ..*s }, SCell { cl: mid, ..*s }])
}

/// The covers of the start cells (one cover per start cell, j_act and
/// orientation; the caller passes the cells of one orientation).
pub fn cover(cells: Vec<SCell>, rev: bool, row: Row, prec: u32, threads: usize) -> Result<CoverOut<SCell>, String> {
    cover::run(cells, threads, |s: &SCell, _depth| decide(s, rev, &row, prec))
}
