//! E.12 to E.14: the secant bound (E.12.2) < 0.99 on ratio slabs [m-1, m]
//! (and the singleton {2}), with the entropy enclosure of E.13 (a).
//! `first_two = false`: indices j_act = 3..7 (E.13 (b)); `true`: j_act = 1, 2
//! (E.13 (c), E.14).
//!
//! The slab value is computed in two stages so that each can be tested on
//! its own: `pieces` (the adverse-end quantities of the slab: the entropy
//! hulls, the two logarithms, the sine term, k0, the ratio and zero-term
//! prefactors) and `value` (the arithmetic of (E.12.2) on those pieces).

use crate::cover::{refuse, CellDesc, Leaf, Refusal, Step};
use crate::num::{iv, Margin, Num};
use crate::q::Q;
use ivl::Interval;
use std::cmp::Ordering;
use std::collections::HashSet;
use std::sync::Mutex;

/// The bisection steps of the entropy bracket that the exact rational
/// fallback decided, as distinct (L, beta, trial r, sign) records. A set, so
/// the printed count does not depend on the thread schedule (a value computed
/// by two threads is recorded once).
static FALLBACKS: Mutex<Option<HashSet<(i64, Q, Q, i8)>>> = Mutex::new(None);

fn record_fallback(lam: i64, beta: Q, r: Q, sign: Ordering) {
    let mut g = FALLBACKS.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
    g.get_or_insert_with(HashSet::new).insert((lam, beta, r, sign as i8));
}

/// (distinct fallback decisions, of which exact roots) since the last reset.
pub fn fallback_counts() -> (usize, usize) {
    let g = FALLBACKS.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
    match g.as_ref() {
        Some(s) => (s.len(), s.iter().filter(|x| x.3 == 0).count()),
        None => (0, 0),
    }
}

pub fn reset_fallback_counts() {
    let mut g = FALLBACKS.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
    *g = None;
}

#[derive(Clone, Copy, Debug)]
pub struct Sec {
    pub cl: Q,
    pub ch: Q,
    pub m: i64,
    pub j: i64,
    pub rev: bool,
    pub lam0: i64,
    pub pref: Q,
    pub first_two: bool,
    pub depth: u32,
}

impl CellDesc for Sec {
    fn desc(&self) -> String {
        Sec::desc(self)
    }
    fn depth(&self) -> u32 {
        self.depth
    }
}

impl Sec {
    pub fn desc(&self) -> String {
        format!(
            "slab [{} .. {}] m={} j_act={} {} depth {}",
            self.cl,
            self.ch,
            self.m,
            self.j,
            if self.rev { "reversed" } else { "forward" },
            self.depth
        )
    }
    /// count variable at index i: i + m - c reversed, i forward
    pub fn v_at(&self, i: i64, c: Q) -> Q {
        if self.rev {
            Q::int(i + self.m) - c
        } else {
            Q::int(i)
        }
    }
    /// alphabet length at index i: i + m - 1 reversed, i + 1 forward
    pub fn lam_of(&self, i: i64) -> i64 {
        if self.rev {
            i + self.m - 1
        } else {
            i + 1
        }
    }
}

/// Exact sign of av_L(r) - beta for rational r = a/b in (0, 1) and rational
/// beta = p/q, where av_L(r) = r/(1-r) - L r^L/(1-r^L). Multiplying by the
/// positive (1-r)(1-r^L) b^(L+1) q gives the integer
///     q [a (b^L - a^L) - L a^L (b - a)] - p (b - a)(b^L - a^L),
/// evaluated with MPFR integers at 4096 bits; every intermediate result is
/// required to be a point interval (so it is the exact integer).
pub fn exact_sign(lam: i64, r: Q, beta: Q) -> Result<Ordering, Refusal> {
    let p = 4096u32;
    let z = |x: i128| Interval::from_decimal(&x.to_string(), p).expect("int");
    let a = z(r.num());
    let b = z(r.den());
    let bp = z(beta.num());
    let bq = z(beta.den());
    let l = Interval::from_i64(lam, p);
    let bl = b.powi(lam);
    let al = a.powi(lam);
    let d1 = &bl - &al;
    let d2 = &b - &a;
    let lal = &l * &al;
    let t1 = &a * &d1;
    let t2 = &lal * &d2;
    let bpd2 = &bp * &d2;
    let t3 = &bpd2 * &d1;
    let t12 = &t1 - &t2;
    let qt = &bq * &t12;
    let s = &qt - &t3;
    for x in [&a, &b, &bp, &bq, &l, &bl, &al, &d1, &d2, &lal, &t1, &t2, &bpd2, &t3, &t12, &qt, &s] {
        if !x.is_point() {
            return Err(refuse(
                format!("entropy L={} beta={} trial r={}", lam, beta, r),
                "exact rational sign of the alphabet mean",
                "integer evaluation not exact at 4096 bits",
            ));
        }
    }
    let zero = Interval::from_i64(0, p);
    Ok(if s.gt(&zero) {
        Ordering::Greater
    } else if s.lt(&zero) {
        Ordering::Less
    } else {
        Ordering::Equal
    })
}

/// The bracket [r_lo, r_hi] of the root r* of av_L(r) = beta in (0, 1) (E.13
/// (a)): 38 bisection steps on [0, 1] at exact rational midpoints; an end
/// moves only on a certified sign (interval sign, or the exact rational sign
/// when the interval sign is undecided); an exact zero sets both ends to the
/// midpoint and stops. Requires 0 < 2 beta < L - 1 and refuses r_lo = 0.
pub fn entropy_bracket(num: &mut Num, lam: i64, beta: Q) -> Result<(Q, Q), Refusal> {
    let lq = Q::int(lam - 1);
    if !(beta > Q::int(0) && beta * Q::int(2) < lq) {
        return Err(refuse(
            format!("entropy L={} beta={}", lam, beta),
            "0 < 2 beta < L - 1",
            "mean outside the open range of the tilted law",
        ));
    }
    let one = num.i(1);
    let li = num.i(lam);
    let bi = num.q(beta);
    let zero = num.i(0);
    let (mut lo, mut hi) = (Q::int(0), Q::int(1));
    for _ in 0..38 {
        let mid = (lo + hi).half();
        let r = num.q(mid);
        let rl = r.powi(lam);
        let av = &(&r / &(&one - &r)) - &(&(&li * &rl) / &(&one - &rl));
        let s = &av - &bi;
        if s.gt(&zero) {
            hi = mid;
        } else if s.lt(&zero) {
            lo = mid;
        } else {
            let sign = exact_sign(lam, mid, beta)?;
            record_fallback(lam, beta, mid, sign);
            match sign {
                Ordering::Greater => hi = mid,
                Ordering::Less => lo = mid,
                Ordering::Equal => {
                    lo = mid;
                    hi = mid;
                    break;
                }
            }
        }
    }
    if !(lo > Q::int(0)) {
        return Err(refuse(format!("entropy L={} beta={}", lam, beta), "r_lo > 0", "lower bracket of r stayed 0"));
    }
    Ok((lo, hi))
}

/// Enclosure of the tilted entropy Phi_L(beta) (E.13 (a)).
pub fn entropy(num: &mut Num, lam: i64, beta: Q) -> Result<Interval, Refusal> {
    if let Some(v) = num.ent_cache.get(&(lam, beta)) {
        return Ok(v.clone());
    }
    let lq = Q::int(lam - 1);
    let out = if beta.is_zero() {
        num.i(0)
    } else if beta * Q::int(2) == lq {
        num.i(lam).log()
    } else {
        let (lo, hi) = entropy_bracket(num, lam, beta)?;
        let one = num.i(1);
        let bi = num.q(beta);
        let logzp = |num: &Num, r: Q| -> Interval {
            if r == Q::int(1) {
                num.i(lam).log()
            } else {
                let ri = num.q(r);
                (&(&one - &ri.powi(lam)) / &(&one - &ri)).log()
            }
        };
        let lower = &logzp(num, lo) - &(&bi * &num.q(hi).log());
        let upper = &logzp(num, hi) - &(&bi * &num.q(lo).log());
        lower.hull(&upper)
    };
    num.ent_cache.insert((lam, beta), out.clone());
    Ok(out)
}

/// The adverse-end quantities of (E.12.2) on one slab (E.13 (b), (c)). Each
/// is a bound for the pointwise quantity at EVERY c of the closed slab, at
/// the slab's k0:
///   phi[i]  encloses Phi_{L_i}(v_i(c)/c)              (two-sided)
///   a_lo    <= log(1 + c/u(c))      a_hi >= log(1 + c/u(c))
///   sine    >= pi^2 (1 + 2u(c)/c) / (4 k0^2)
///   k0      <= max(65, lambda0 u(c)(1 + u(c)/c))  (65 for the first two)
///   ratios  (h, q) with q >= u(c)(u(c)+c) / (v(v+c)), v = v_{j-h}(c)
///   zq      >= k0 u(c)(1 + u(c)/c)
pub struct Pieces {
    pub phi: Vec<Interval>,
    pub umin: Q,
    pub umax: Q,
    pub k0: Q,
    pub cb: Interval,
    pub a_lo: Interval,
    pub a_hi: Interval,
    pub sine: Interval,
    pub ratios: Vec<(i64, Q)>,
    pub zq: Q,
}

pub fn pieces(num: &mut Num, s: &Sec) -> Result<Pieces, Refusal> {
    let j = s.j;
    let mut phi = Vec::with_capacity((j + 2) as usize);
    for i in 0..=j + 1 {
        let lam = s.lam_of(i);
        let e_hi = entropy(num, lam, s.v_at(i, s.ch) / s.ch)?;
        let e_lo = entropy(num, lam, s.v_at(i, s.cl) / s.cl)?;
        phi.push(e_hi.hull(&e_lo));
    }
    let umin = s.v_at(j, s.ch);
    let umax = s.v_at(j, s.cl);
    let k0 = if s.first_two {
        Q::int(65)
    } else {
        let kk = Q::int(s.lam0) * umin * (Q::int(1) + umin / s.ch);
        Q::int(65).max(kk)
    };
    let cb = num.q(s.cl).hull(&num.q(s.ch));
    let a_lo = num.q(Q::int(1) + s.cl / umax).log();
    let a_hi = num.q(Q::int(1) + s.ch / umin).log();
    let k0i = num.q(k0);
    let sine = &(&num.pi().sqr() * &num.q(Q::int(1) + Q::int(2) * umax / s.cl)) / &(&num.i(4) * &k0i.sqr());
    let mut ratios = Vec::new();
    let mut h = 1;
    while h < j {
        let vmin = s.v_at(j - h, s.ch);
        ratios.push((h, umax * (umax + s.ch) / (vmin * (vmin + s.cl))));
        h += if s.first_two { 1 } else { 2 };
    }
    let zq = k0 * umax * (Q::int(1) + umax / s.cl);
    Ok(Pieces { phi, umin, umax, k0, cb, a_lo, a_hi, sine, ratios, zq })
}

/// The value of (E.12.2) at the slab's adverse ends and k0, or Ok(None) when
/// the slab is refused (a gap not certified positive, k0 Z <= 1 not excluded,
/// or r_sec < 1 not certified).
pub fn value(num: &mut Num, s: &Sec) -> Result<Option<(Interval, Vec<(String, Interval)>)>, Refusal> {
    let p = pieces(num, s)?;
    let j = s.j;
    let one = num.i(1);
    let zero = num.i(0);
    let k0i = num.q(p.k0);
    let ju = j as usize;
    let phi = &p.phi;
    let u_gap = &(&p.a_lo - &p.sine) - &(&p.cb * &(&phi[ju + 1] - &phi[ju]));
    let v_gap = &(&p.cb * &(&phi[ju] - &phi[ju - 1])) - &p.a_hi;
    let z_gap = &(&p.cb * &(&phi[ju] - &phi[0])) - &(&num.i(j) * &p.a_hi);
    let need_v = !s.first_two || j >= 2;
    if !u_gap.gt(&zero) || (need_v && !v_gap.gt(&zero)) || !(&k0i * &z_gap).gt(&one) {
        return Ok(None);
    }
    let r = (-(&k0i * &u_gap)).exp();
    if !r.lt(&one) {
        return Ok(None);
    }
    let upper = if s.first_two { &r / &(&one - &r) } else { &r / &(&one - &r.sqr()) };
    let mut lower = num.i(0);
    for &(h, ratio) in &p.ratios {
        let term = &num.q(ratio).sqrt() * &(-(&(&num.i(h) * &k0i) * &v_gap)).exp();
        lower = &lower + &term;
    }
    let zero_t = &(&num.i(5) * &num.q(p.zq).sqrt()) * &(-(&k0i * &z_gap)).exp();
    let total = &(&num.q(s.pref) * &(&upper + &lower)) + &zero_t;
    let parts = vec![
        ("k0".to_string(), k0i),
        ("U_sec".to_string(), u_gap),
        ("V_sec".to_string(), v_gap),
        ("Z_sec".to_string(), z_gap),
        ("upper".to_string(), upper),
        ("lower".to_string(), lower),
        ("zero".to_string(), zero_t),
    ];
    Ok(Some((total, parts)))
}

/// One step of a secant cover: accept when (E.12.2) < thr is certified;
/// otherwise a singleton refuses at once, a first-two slab refuses at the
/// depth limit, any other slab refuses at width 2^-16; else halve.
pub fn sec_step(num: &mut Num, s: Sec, thr: Q, max_depth_first_two: u32) -> Result<Step<Sec>, Refusal> {
    let thri = num.q(thr);
    let v = value(num, &s)?;
    if let Some((val, _)) = &v {
        if val.lt(&thri) {
            let m = &thri - val;
            return Ok(Step::Accept(Leaf {
                margin: Margin::of(&m),
                value_s: iv(val, 12),
                depth: s.depth,
                desc: s.desc(),
            }));
        }
    }
    let shown = match &v {
        Some((val, _)) => format!("value {}", iv(val, 16)),
        None => "refused (a gap or k0 Z > 1 not certified)".to_string(),
    };
    if s.cl == s.ch {
        return Err(refuse(s.desc(), format!("(E.12.2) < {}", thr), format!("singleton cell not accepted; {}", shown)));
    }
    if s.first_two {
        if s.depth >= max_depth_first_two {
            return Err(refuse(s.desc(), format!("(E.12.2) < {}", thr), format!("not accepted at the depth limit {}; {}", max_depth_first_two, shown)));
        }
    } else if !(s.ch - s.cl > Q::ratio(1, 65536)) {
        return Err(refuse(s.desc(), format!("(E.12.2) < {}", thr), format!("slab width limit 2^-16 reached; {}", shown)));
    }
    let mid = (s.cl + s.ch).half();
    Ok(Step::Split(vec![
        Sec { ch: mid, depth: s.depth + 1, ..s },
        Sec { cl: mid, depth: s.depth + 1, ..s },
    ]))
}
