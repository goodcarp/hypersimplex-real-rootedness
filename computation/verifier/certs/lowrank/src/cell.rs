//! One closed cell [X_lo, X_hi] of X_r = r^(1/(k-1)) (copy steps K.16 to
//! K.24, complete specification K.25 item 3). The cell either is refused
//! (D_low or g not definitely positive for some root) or returns the two
//! charge groups Sum_0 (q = 0) and Sum_+ (q >= 1) as outward intervals.

use crate::count::j_k;
use ivl::Interval;

/// The acceptance threshold of a cell sum, 999/1000 (K.25 item 2), as an
/// exact ratio of integers. The closing checks of the driver rebuild 999/1000
/// from their own literals (driver.rs), so a change here is visible there.
pub const SUM_THRESHOLD: (i64, i64) = (999, 1000);

/// Per-rank constants, computed once per rank and precision.
pub struct RankConsts {
    pub k: i64,
    pub prec: u32,
    pub one: Interval,
    pub two: Interval,
    pub zero: Interval,
    /// cos(pi/k), the first entry of the angle list of l = k.
    pub cpk: Interval,
    /// cos((2h+1) pi / l), indexed [l][h], h = 0..floor((l-1)/2).
    pub cos_th: Vec<Vec<Interval>>,
    /// k/l, indexed by q (l = k - q).
    pub k_over_l: Vec<Interval>,
    /// q!, indexed by q.
    pub fact: Vec<Interval>,
    /// (k-1) q / l, the exponent of b, indexed by q.
    pub e_b: Vec<Interval>,
    /// The acceptance threshold 999/1000 (an enclosure of SUM_THRESHOLD).
    pub thr: Interval,
}

impl RankConsts {
    pub fn new(k: i64, prec: u32) -> RankConsts {
        let pi = Interval::pi(prec);
        let mut cos_th: Vec<Vec<Interval>> = vec![Vec::new(); (k + 1) as usize];
        for l in 1..=k {
            let mut v = Vec::new();
            let mut h = 0;
            while 2 * h + 1 <= l {
                // theta = (2h+1) pi / l: pi times one exact ratio, then cos.
                let th = &pi * &Interval::from_ratio(2 * h + 1, l, prec);
                v.push(th.cos());
                h += 1;
            }
            cos_th[l as usize] = v;
        }
        let cpk = cos_th[k as usize][0].clone();
        let mut k_over_l = Vec::new();
        let mut fact = Vec::new();
        let mut e_b = Vec::new();
        for q in 0..k {
            let l = k - q;
            k_over_l.push(Interval::from_ratio(k, l, prec));
            fact.push(Interval::factorial(q as u64, prec));
            e_b.push(Interval::from_ratio((k - 1) * q, l, prec));
        }
        RankConsts {
            k,
            prec,
            one: Interval::one(prec),
            two: Interval::from_i64(2, prec),
            zero: Interval::zero(prec),
            cpk,
            cos_th,
            k_over_l,
            fact,
            e_b,
            thr: Interval::from_ratio(SUM_THRESHOLD.0, SUM_THRESHOLD.1, prec),
        }
    }
}

/// What a cell evaluation gives.
pub enum Outcome {
    /// The two charge groups (intervals containing the cell charges), and,
    /// for the diagnostics only, the least lower end of D_low and the least g
    /// over the roots of the cell.
    Sums {
        sum0: Interval,
        sump: Interval,
        min_dlow: Interval,
        min_g: Interval,
    },
    /// The cell is refused at root (q, h) because `what` is not definitely
    /// positive; `value` is the interval that failed.
    Refused {
        q: i64,
        h: i64,
        what: &'static str,
        value: Interval,
    },
}

/// How D^(2) chooses the end of b (K.22).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DMode {
    /// The interval test "C >= 0 definitely" (lower end of C >= 0) picks b_hi,
    /// else b_lo, as in the copy's K.25 item 3.
    Branch,
    /// The branch-free minimum of the two products (the copy's alternative).
    Min,
}

/// Orientation data of K.25 item 1. The program builds it only by
/// `Orient::forward` and `Orient::reverse`; the fields are public, so this
/// is not enforced by the compiler, but the closing check
/// check::constants_as_stated refuses a rank whose orientation (and whose
/// prefactor exponents and floor Z_min) differ from domain.rs. The exponent
/// of the prefactor is computed from the field `eta`, and the transcript
/// prints the same field.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Orient {
    pub rev: bool,
    /// U_min: J_k + 1 forward, 1 reversed (K.5).
    pub u_min: i64,
    /// eta_or: 1 forward, 21 reversed (K.14, K.15).
    pub eta: i64,
}

impl Orient {
    /// The forward orientation of rank k: U_min = J_k + 1, eta = 1.
    pub fn forward(k: i64) -> Orient {
        Orient { rev: false, u_min: j_k(k) + 1, eta: 1 }
    }
    /// The reversed orientation: U_min = 1, eta = 21.
    pub fn reverse(_k: i64) -> Orient {
        Orient { rev: true, u_min: 1, eta: 21 }
    }
    /// Both orientations of rank k, forward first.
    pub fn both(k: i64) -> [Orient; 2] {
        [Orient::forward(k), Orient::reverse(k)]
    }
    pub fn name(&self) -> &'static str {
        if self.rev {
            "reverse"
        } else {
            "forward"
        }
    }
    pub fn short(&self) -> &'static str {
        if self.rev {
            "rev"
        } else {
            "fwd"
        }
    }
}

/// Constants of one rank and one orientation: the exponent of X_hi in the
/// prefactor, (k-1)(eta k - l) q / l, indexed by q (K.20), built from the
/// orientation's own `eta`.
pub struct OrientConsts {
    pub o: Orient,
    pub e_pref: Vec<Interval>,
}

impl OrientConsts {
    pub fn new(rc: &RankConsts, o: Orient) -> OrientConsts {
        let k = rc.k;
        let mut e_pref = Vec::new();
        for q in 0..k {
            let l = k - q;
            e_pref.push(Interval::from_ratio((k - 1) * (o.eta * k - l) * q, l, rc.prec));
        }
        OrientConsts { o, e_pref }
    }
}

/// True iff x is defined and its lower end is >= 0 (the Arb test `x >= 0`).
pub fn nonneg_definitely(x: &Interval, zero: &Interval) -> bool {
    x.is_finite() && !x.lower().lt(zero)
}

/// The second term of D^(2), C (1 - b*), K.22. Only its lower end is used.
/// Branch: C (1 - b_hi) if lo(C) >= 0, else C (1 - b_lo). Min: the smaller
/// of the two products. In every case the lower end is at most C (1 - b) for
/// every C in the interval of C and every b in [b_lo, b_hi]: if C >= 0 the product
/// decreases in b, if C < 0 it increases, and the branch on lo(C) < 0 <= hi(C)
/// is covered because C (1 - b_lo) <= C (1 - b) for C < 0 and the lower end of
/// the product is at most 0 <= C (1 - b) for C >= 0.
pub fn d2_tail(c: &Interval, one_m_bhi: &Interval, one_m_blo: &Interval, dmode: DMode, zero: &Interval) -> Interval {
    match dmode {
        DMode::Branch => {
            if nonneg_definitely(c, zero) {
                c * one_m_bhi
            } else {
                c * one_m_blo
            }
        }
        DMode::Min => (c * one_m_bhi).min(&(c * one_m_blo)),
    }
}

/// The intervals of one root, recorded when a trace is asked for. Quantities
/// that the evaluation did not reach (after a refusal) are UNDEFINED.
pub struct RootTrace {
    pub q: i64,
    pub h: i64,
    pub l: i64,
    pub d1: Interval,
    pub d2: Interval,
    pub dlow: Interval,
    pub d: Interval,
    pub g: Interval,
    pub zstar: Interval,
    pub ch: Interval,
}

/// The cell-level intervals and the root traces of one evaluation.
pub struct CellTrace {
    pub r_lo: Interval,
    pub r_hi: Interval,
    pub z_min: Interval,
    pub r2max: Interval,
    pub roots: Vec<RootTrace>,
}

impl CellTrace {
    pub fn new(prec: u32) -> CellTrace {
        CellTrace {
            r_lo: Interval::undefined(prec),
            r_hi: Interval::undefined(prec),
            z_min: Interval::undefined(prec),
            r2max: Interval::undefined(prec),
            roots: Vec::new(),
        }
    }
}

/// Evaluate the cell [xlo, xhi] (exact dyadic point intervals) for rank rc.k
/// and orientation oc.o. If `trace` is given, the cell-level values and one
/// record per root reached are stored in it.
pub fn eval(
    rc: &RankConsts,
    oc: &OrientConsts,
    xlo: &Interval,
    xhi: &Interval,
    dmode: DMode,
    mut trace: Option<&mut CellTrace>,
) -> Outcome {
    let k = rc.k;
    let prec = rc.prec;
    let one = &rc.one;
    let two = &rc.two;
    let zero = &rc.zero;
    let cpk = &rc.cpk;
    let o = oc.o;

    // r_lo = X_lo^(k-1), r_hi = X_hi^(k-1): integer powers (K.19, line 47).
    let r_lo = xlo.powi(k - 1);
    let r_hi = xhi.powi(k - 1);

    // Z_min = lo max(22 k r_lo, k U_min (1 - r_hi)) (K.19, line 50).
    let z_a = &Interval::from_i64(22 * k, prec) * &r_lo;
    let z_b = &Interval::from_i64(k * o.u_min, prec) * &(one - &r_hi);
    let z_min = z_a.max(&z_b).lower();

    // R2max = up((1 - r_lo)^2 + 2 r_hi (1 - cos(pi/k))) (K.19, line 53).
    let one_m_cpk = one - cpk;
    let r2max = (&(one - &r_lo).sqr() + &(&(two * &r_hi) * &one_m_cpk)).upper();

    if let Some(t) = trace.as_deref_mut() {
        t.r_lo = r_lo.clone();
        t.r_hi = r_hi.clone();
        t.z_min = z_min.clone();
        t.r2max = r2max.clone();
    }

    let mut sum0 = zero.clone();
    let mut sump = zero.clone();
    let mut min_dlow: Option<Interval> = None;
    let mut min_g: Option<Interval> = None;
    for q in 0..k {
        let l = k - q;
        let qi = q as usize;
        // b_lo, b_hi = X^((k-1) q / l) (K.16); powr gives 1 for the exact
        // exponent 0 (q = 0), and 0^e = 0 for an exponent with lower end >= 1.
        let b_lo = xlo.powr(&rc.e_b[qi]);
        let b_hi = xhi.powr(&rc.e_b[qi]);
        // pref_q = (k/l) X_hi^((k-1)(eta k - l) q / l) / q! (K.20).
        let pref = &(&rc.k_over_l[qi] * &xhi.powr(&oc.e_pref[qi])) / &rc.fact[qi];
        let one_m_bhi = one - &b_hi;
        let one_m_blo = one - &b_lo;
        let one_p_bhi = one + &b_hi;
        // r_hi (1 + b_hi), shared by D^(1) and C.
        let rhi_1pbhi = &r_hi * &one_p_bhi;
        let ths = &rc.cos_th[l as usize];
        for (hu, ct) in ths.iter().enumerate() {
            let h = hu as i64;
            if q == 0 && h == 0 {
                continue; // the principal pair
            }
            // D^(1) = (1-b_hi)(2 - r_hi(1+b_hi)) + 2[b_lo(1-cos th) - (1-cos(pi/k))] (K.21)
            let d1 = &(&one_m_bhi * &(two - &rhi_1pbhi))
                + &(two * &(&(&b_lo * &(one - ct)) - &one_m_cpk));
            // C = 2 cos(pi/k) - r_hi(1+b_hi); D^(2) = 2 b_lo (cos(pi/k) - cos th) + C(1 - b*) (K.22)
            let c = &(two * cpk) - &rhi_1pbhi;
            let tail = d2_tail(&c, &one_m_bhi, &one_m_blo, dmode, zero);
            let d2 = &(&(two * &b_lo) * &(cpk - ct)) + &tail;
            // D_low = max(D^(1), D^(2)); refuse unless definitely > 0 (K.22, K.23).
            let dlow = d1.max(&d2);
            if !dlow.gt(zero) {
                if let Some(t) = trace.as_deref_mut() {
                    let u = Interval::undefined(prec);
                    t.roots.push(RootTrace { q, h, l, d1, d2, dlow: dlow.clone(), d: u.clone(), g: u.clone(), zstar: u.clone(), ch: u });
                }
                return Outcome::Refused {
                    q,
                    h,
                    what: "D_low",
                    value: dlow,
                };
            }
            // d = lo(D_low / R2max); g = lo(log1p(r_hi d) / (2 r_hi)) (K.23).
            let d = (&dlow / &r2max).lower();
            let g = (&(&r_hi * &d).log1p() / &(two * &r_hi)).lower();
            if !g.gt(zero) {
                if let Some(t) = trace.as_deref_mut() {
                    let u = Interval::undefined(prec);
                    t.roots.push(RootTrace { q, h, l, d1, d2, dlow, d, g: g.clone(), zstar: u.clone(), ch: u });
                }
                return Outcome::Refused {
                    q,
                    h,
                    what: "g",
                    value: g,
                };
            }
            // Z* = max(Z_min, q/g); ch = pref (Z*)^q exp(-g Z*), halved at theta = pi (K.24).
            let zstar = z_min.max(&(&Interval::from_i64(q, prec) / &g));
            let mut ch = &(&pref * &zstar.powi(q)) * &(-&(&g * &zstar)).exp();
            if 2 * h + 1 == l {
                ch = &ch / two;
            }
            if q == 0 {
                sum0 = &sum0 + &ch;
            } else {
                sump = &sump + &ch;
            }
            // diagnostics only (how far the positivity tests were from failing)
            let dl = dlow.lower();
            min_dlow = Some(match min_dlow {
                None => dl,
                Some(m) => m.min(&dl),
            });
            min_g = Some(match min_g {
                None => g.clone(),
                Some(m) => m.min(&g),
            });
            if let Some(t) = trace.as_deref_mut() {
                t.roots.push(RootTrace { q, h, l, d1, d2, dlow, d, g, zstar, ch });
            }
        }
    }
    let min_dlow = min_dlow.unwrap_or_else(|| Interval::undefined(prec));
    let min_g = min_g.unwrap_or_else(|| Interval::undefined(prec));
    Outcome::Sums {
        sum0,
        sump,
        min_dlow,
        min_g,
    }
}
