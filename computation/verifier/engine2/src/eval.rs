//! Evaluation of the normalized values m_j at the grid nodes of one pair
//! (k, n), in interval arithmetic with outward rounding (the `ivl` layer).
//!
//! Notation (SPEC.md sections 1 and 2):
//!   D = n - ceil(n/k); nodes j = 1, ..., D-1;
//!   a_j = j pi/n, b = pi/k, r_j = sin(a_j)/sin(a_j + b), x_j = r_j^k;
//!   ref_j = (2/k) (sin(a_j + b)/sin(b))^n;
//!   m_j = (-1)^j S(x_j)/ref_j = 1 + (all roots except the principal pair)/ref_j.
//! Section q = 0..k-1 has l = k - q roots v = rho e^(i theta_h) with
//! rho = r_j^(k/l) and theta_h = (2h+1) pi/l. With
//!   T(theta) = C(n,q)/l * rho^q * |1 - v|^(-n) / ref_j
//! a conjugate pair (h < (l-1)/2) adds (-1)^(q+j) 2 T cos(phi),
//!   phi = q theta + n (pi/2 - atan(A/B)),  A = 1 - rho cos theta,  B = rho sin theta,
//! and the real root (l odd, theta = pi) adds (-1)^j T(pi).
//!
//! Every quantity is an `Interval` (an enclosure). SOUNDNESS.md explains each
//! step; the comments here name the identity or inequality used.

use crate::fastcheck;
use ivl::{Float, Interval};

/// Working precision of the first evaluation of every node.
pub const START_PREC: u32 = 128;
/// Largest working precision; a node not certified here is not certified.
pub const MAX_PREC_BITS: u32 = 4096;
/// The skip threshold is 2^TAU_SLACK_BITS times larger than 2^-prec / (4k):
/// the radius it adds (at most 2^-(prec-22), about 1.2e-32 at 128 bits) is
/// far below every margin the first engine certified at 128 bits (the least
/// is 3.8e-24), and it saves about a tenth of the roots.
pub const TAU_SLACK_BITS: u32 = 24;

/// sin on an interval by the Lipschitz bound |sin x - sin y| <= |x - y|:
/// for x in [lo, hi], sin x lies in sin(lo) + [-(hi - lo), hi - lo].
/// sin(lo) is evaluated at the point lo (two correctly rounded MPFR calls),
/// and hi - lo is enclosed by an outward subtraction whose upper end is used.
pub fn sin_lip(x: &Interval) -> Interval {
    let c = x.lower().sin();
    let w = (&x.upper() - &x.lower()).upper();
    &c + &w.neg().hull(&w)
}

/// cos on an interval by the same Lipschitz bound |cos x - cos y| <= |x - y|.
pub fn cos_lip(x: &Interval) -> Interval {
    let c = x.lower().cos();
    let w = (&x.upper() - &x.lower()).upper();
    &c + &w.neg().hull(&w)
}

/// D = n - ceil(n/k).
pub fn big_d(k: u32, n: u32) -> u32 {
    n - (n + k - 1) / k
}

/// ceil(log2(k)) for k >= 1.
fn ceil_log2(k: u32) -> u32 {
    32 - (k - 1).leading_zeros()
}

/// Root-angle data of one root group (h) of one section, computed lazily.
pub struct Angle {
    /// 1 - cos(theta) = 2 sin^2(theta/2) (no cancellation for small theta);
    /// exactly 2 for the real root theta = pi.
    pub c: Interval,
    /// sin(theta); not used for the real root.
    pub sin_t: Interval,
    /// q*theta + n*pi/2 = pi * (2(2h+1)q + n l) / (2l); not used for the real root.
    pub phase0: Interval,
    /// True for the real root (l odd, h = (l-1)/2, theta = pi).
    pub real: bool,
    /// For h = 0 of a section with l >= 2 only (the tail rule): cos(pi/l) and
    /// n log sin(pi/l).
    pub tail: Option<(Interval, Interval)>,
}

/// Per-section data of one pair that does not depend on the node.
pub struct Section {
    pub l: u32,
    /// k/l as an enclosure of the rational.
    pub k_over_l: Interval,
    /// q as an exact point.
    pub q_iv: Interval,
    /// log(C(n,q)/l).
    pub w: Interval,
    /// Root groups h = 0 ..= (l-1)/2, filled on first use.
    pub angles: Vec<Option<Angle>>,
    /// For 1 <= q <= k-2 (the tail rule, SOUNDNESS.md section 4):
    /// log((n-q)/(q+1)), k/(l(l-1)), (n-k)/(l(l-1)), log((k-q) l).
    pub tail: Option<TailData>,
}

pub struct TailData {
    pub log_ratio: Interval,
    pub coef_lt: Interval,
    pub coef_gt: Interval,
    pub log_kql: Interval,
}

/// Everything of one pair at one working precision that does not depend on
/// the node: built once per pair and precision.
pub struct Tables {
    pub k: u32,
    pub n: u32,
    pub prec: u32,
    pub pi: Interval,
    pub one: Interval,
    pub log_two: Interval,
    pub n_iv: Interval,
    pub n_half: Interval,
    pub k_iv: Interval,
    /// log(2/k) - n log sin(pi/k), so that log ref_j = this + n log sin(a_j + b).
    pub log_ref0: Interval,
    pub sections: Vec<Section>,
    /// log_count[c] = log(c) for c = 1..=k (index 0 unused).
    pub log_count: Vec<Interval>,
    /// The skip threshold tau = 2^-(prec - TAU_SLACK_BITS + ceil(log2 k) + 2), an
    /// exact point. A node skips at most k root groups, so the radius added
    /// is at most k tau <= 2^-(prec - TAU_SLACK_BITS + 2).
    pub tau: Interval,
    /// An enclosure of log(tau).
    pub log_tau: Interval,
}

impl Tables {
    pub fn new(k: u32, n: u32, prec: u32) -> Tables {
        assert!(k >= 2 && n >= 2 * k, "need k >= 2 and n >= 2k");
        let p = prec;
        let pi = Interval::pi(p);
        let one = Interval::one(p);
        let two = Interval::from_i64(2, p);
        let log_two = two.log();
        let n_iv = Interval::from_i64(i64::from(n), p);
        let n_half = Interval::from_ratio(i64::from(n), 2, p);
        let sin_b = sin_lip(&(&pi * &Interval::from_ratio(1, i64::from(k), p)));
        let log_ref0 = &Interval::from_ratio(2, i64::from(k), p).log() - &(&n_iv * &sin_b.log());
        // Binomials by the exact recurrence C(n,q) = C(n,q-1) (n-q+1)/q, each
        // step an outward multiplication by the integer n-q+1 and an outward
        // division by the integer q, so every c below encloses C(n,q).
        let mut sections = Vec::with_capacity(k as usize);
        let mut c = one.clone();
        for q in 0..k {
            if q > 0 {
                c = &(&c * &Interval::from_i64(i64::from(n - q + 1), p)) / &Interval::from_i64(i64::from(q), p);
            }
            let l = k - q;
            let w = &c.log() - &Interval::from_i64(i64::from(l), p).log();
            let tail = if q >= 1 && q + 2 <= k {
                let (n64, k64, q64, l64) = (i64::from(n), i64::from(k), i64::from(q), i64::from(l));
                Some(TailData {
                    log_ratio: Interval::from_ratio(n64 - q64, q64 + 1, p).log(),
                    coef_lt: Interval::from_ratio(k64, l64 * (l64 - 1), p),
                    coef_gt: Interval::from_ratio(n64 - k64, l64 * (l64 - 1), p),
                    log_kql: Interval::from_i64((k64 - q64) * l64, p).log(),
                })
            } else {
                None
            };
            sections.push(Section {
                l,
                k_over_l: Interval::from_ratio(i64::from(k), i64::from(l), p),
                q_iv: Interval::from_i64(i64::from(q), p),
                w,
                angles: (0..=((l - 1) / 2)).map(|_| None).collect(),
                tail,
            });
        }
        let mut log_count = vec![Interval::zero(p)];
        for c in 1..=k {
            log_count.push(Interval::from_i64(i64::from(c), p).log());
        }
        let e = i64::from(p - TAU_SLACK_BITS + ceil_log2(k) + 2);
        let tau = two.powi(-e); // a power of two: exact at every precision
        let log_tau = &log_two * &Interval::from_i64(-e, p);
        let k_iv = Interval::from_i64(i64::from(k), p);
        Tables { k, n, prec: p, pi, one, log_two, n_iv, n_half, k_iv, log_ref0, sections, log_count, tau, log_tau }
    }

    /// The angle data of root group h of section q, computed on first use.
    pub fn angle_ref(&mut self, q: u32, h: u32) -> &Angle {
        let p = self.prec;
        let n = self.n;
        let pi = &self.pi;
        let sec = &mut self.sections[q as usize];
        let l = sec.l;
        let slot = &mut sec.angles[h as usize];
        if slot.is_none() {
            let a = if 2 * h + 1 == l {
                // theta = pi: 1 - cos(pi) = 2 exactly.
                Angle { c: Interval::from_i64(2, p), sin_t: Interval::zero(p), phase0: Interval::zero(p), real: true, tail: None }
            } else {
                let odd = i64::from(2 * h + 1);
                let half = pi * &Interval::from_ratio(odd, 2 * i64::from(l), p);
                let s = sin_lip(&half);
                let s2 = s.sqr();
                let theta = pi * &Interval::from_ratio(odd, i64::from(l), p);
                let num = 2 * odd * i64::from(q) + i64::from(n) * i64::from(l);
                let phase0 = pi * &Interval::from_ratio(num, 2 * i64::from(l), p);
                let c = &s2 + &s2;
                let sin_t = sin_lip(&theta);
                let tail = if h == 0 {
                    // cos(pi/l) = 1 - c and n log sin(pi/l); sin(pi/l) > 0 for l >= 2
                    let one = Interval::one(p);
                    Some((&one - &c, &Interval::from_i64(i64::from(n), p) * &sin_t.log()))
                } else {
                    None
                };
                Angle { c, sin_t, phase0, real: false, tail }
            };
            *slot = Some(a);
        }
        slot.as_ref().unwrap()
    }
}

/// The node quantities log r_j and log ref_j.
pub struct NodeLogs {
    pub log_r: Interval,
    pub log_ref: Interval,
    /// log x_j = k log r_j, and whether x_j < 1 or x_j > 1 is PROVED.
    pub log_x: Interval,
    pub x_lt1: bool,
    pub x_gt1: bool,
}

pub fn node_logs(t: &Tables, j: u32) -> NodeLogs {
    let p = t.prec;
    let (k, n) = (i64::from(t.k), i64::from(t.n));
    let j = i64::from(j);
    let sa = sin_lip(&(&t.pi * &Interval::from_ratio(j, n, p)));
    // a_j + b = (j k + n) pi / (n k)
    let sab = sin_lip(&(&t.pi * &Interval::from_ratio(j * k + n, n * k, p)));
    let lsab = sab.log();
    let log_r = &sa.log() - &lsab;
    let zero = Interval::zero(p);
    let x_lt1 = log_r.lt(&zero);
    let x_gt1 = log_r.gt(&zero);
    NodeLogs { log_x: &t.k_iv * &log_r, x_lt1, x_gt1, log_r, log_ref: &t.log_ref0 + &(&t.n_iv * &lsab) }
}

/// Section quantities at one node: rho = r^(k/l) = exp(lambda), e1 = rho - 1,
/// e1^2, and g = log(C(n,q)/l) + q lambda - log ref_j, so that for a root at
/// angle theta,  log T(theta) = g - (n/2) log|1 - v|^2  with
/// |1 - v|^2 = e1^2 + 2 rho (1 - cos theta).
pub struct SecVals {
    pub lambda: Interval,
    pub rho: Interval,
    pub e1: Interval,
    pub e1sq: Interval,
    pub g: Interval,
}

pub fn sec_vals(t: &Tables, q: u32, nl: &NodeLogs) -> SecVals {
    let sec = &t.sections[q as usize];
    let lambda = &sec.k_over_l * &nl.log_r;
    let rho = lambda.exp();
    let e1 = &rho - &t.one;
    let e1sq = e1.sqr();
    let g = &(&sec.w - &nl.log_ref) + &(&sec.q_iv * &lambda);
    SecVals { lambda, rho, e1, e1sq, g }
}

/// For a root group with angle data `a`: returns (u, log T) with
/// u = rho (1 - cos theta) and log T = g - (n/2) log(e1^2 + 2u).
pub fn log_t(t: &Tables, sv: &SecVals, a: &Angle) -> (Interval, Interval) {
    let u = &sv.rho * &a.c;
    let mod2 = &(&sv.e1sq + &u) + &u; // |1 - v|^2 = (1 - rho)^2 + 2 rho (1 - cos theta)
    let lt = &sv.g - &(&t.n_half * &mod2.log());
    (u, lt)
}

/// The contribution 2 T cos(phi) of a conjugate pair, WITHOUT the sign
/// (-1)^(q+j). A = 1 - rho cos theta = u - e1, B = rho sin theta > 0,
/// phi = q theta + n pi/2 - n atan(A/B).
pub fn pair_value(t: &Tables, sv: &SecVals, a: &Angle, u: &Interval, lt: &Interval) -> Interval {
    let t2 = (lt + &t.log_two).exp();
    let aa = u - &sv.e1;
    let bb = &sv.rho * &a.sin_t;
    let at = (&aa / &bb).atan();
    let phi = &a.phase0 - &(&t.n_iv * &at);
    &t2 * &cos_lip(&phi)
}

/// The number a skip decision compared with log tau, or the delta of the
/// tail rule as the program bounded it: an interval enclosure (interval
/// path) or a one-sided upper bound (`fastcheck.rs`).
#[derive(Clone)]
pub enum Bound {
    Iv(Interval),
    Up(Float),
}

/// Which bound of the tail rule (SOUNDNESS.md section 4, Theorem B) was used.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TailBranch {
    /// (c): U = (k-q) l T_q(theta_0).
    C,
    /// (c'): U = (k-q) e^psi(q) sin(pi/l)^(-n) / ref_j.
    CPrime,
}

/// What the tail rule proved, for the record of skip events.
pub struct TailProof {
    pub branch: TailBranch,
    /// log U, compared with log tau.
    pub log_bound: Bound,
    /// delta (Lemma B4), proved negative.
    pub delta: Bound,
    /// true if x < 1 was used, false if x > 1.
    pub x_lt1: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SkipKind {
    /// Rule A with h0 = 0 decided by the one-sided bound (q >= 1).
    SectionFast,
    /// Rule A at any h0 decided by the interval enclosure.
    StopInterval,
    /// Rule B, right after a Rule A skip of the same section at h0 = 0.
    Tail { fast: bool, branch: TailBranch },
}

/// One skip decision of one node, recorded for the selftest (check 8), which
/// recomputes its hypotheses independently. Recording changes nothing in the
/// evaluation.
#[derive(Clone)]
pub struct SkipEvent {
    pub q: u32,
    pub h0: u32,
    /// Rule A: the count of roots used in the bound (must be l - 2 h0).
    /// Rule B: k - q, the number of sections covered.
    pub count: u32,
    pub kind: SkipKind,
    /// The number compared with log tau.
    pub log_bound: Bound,
    /// Rule B only.
    pub delta: Option<Bound>,
    /// Rule B only: x < 1 (true) or x > 1 (false) was used.
    pub x_lt1: bool,
}

/// Switches of `eval_node_opts`. Production uses `Opts::PRODUCTION`; the
/// other settings exist for the selftest.
#[derive(Clone, Copy)]
pub struct Opts {
    /// Use the skip rules at all (false: every root is evaluated).
    pub skip: bool,
    /// Use Rule B (the tail rule).
    pub tail_rule: bool,
    /// Try the one-sided section bound (`fastcheck.rs`) before the interval path.
    pub fast: bool,
}

impl Opts {
    pub const PRODUCTION: Opts = Opts { skip: true, tail_rule: true, fast: true };
    pub const NO_SKIP: Opts = Opts { skip: false, tail_rule: false, fast: false };
}

/// Result of one node at one precision.
pub struct NodeEval {
    /// An enclosure of m_j.
    pub m: Interval,
    /// Roots evaluated (a pair counts 2, the real root 1; the principal pair,
    /// whose value is exactly 1, is not counted).
    pub terms: u64,
    /// Root groups skipped by the rule (each adds tau to the radius).
    pub skips: u64,
}

/// m_j at the precision of `t`. With `skip` false every root is evaluated.
///
/// The principal pair (q = 0, h = 0) contributes exactly 1 (SPEC section 1,
/// GridSign.lean); `selftest` checks it numerically. Every other root group is
/// evaluated or skipped by the rule of SPEC section 2: before evaluating group
/// h of section q, if (l - 2h) T(theta_h) < tau is PROVED (definite interval
/// comparison of log((l - 2h) T(theta_h)) with log tau), the section stops
/// there and tau is added to the radius. h = 0 skips the whole section; this
/// decision uses only exp and log, no trigonometry.
pub fn eval_node(t: &mut Tables, j: u32, skip: bool) -> NodeEval {
    let opts = if skip { Opts::PRODUCTION } else { Opts::NO_SKIP };
    eval_node_opts(t, j, opts, None).0
}

/// As `eval_node`, with the switches of `opts`, optionally recording every
/// skip decision in `events`, and returning also the number of sections
/// whose first-root bound was computed (for measurements).
pub fn eval_node_opts(t: &mut Tables, j: u32, opts: Opts, mut events: Option<&mut Vec<SkipEvent>>) -> (NodeEval, u64) {
    let p = t.prec;
    let nl = node_logs(t, j);
    let mut acc = Interval::zero(p);
    let mut terms: u64 = 0;
    let mut skips: u64 = 0;
    let mut checked: u64 = 0;
    let nf = if opts.skip && opts.fast { fastcheck::node_fast(t, &nl) } else { None };
    'sections: for q in 0..t.k {
        let l = t.sections[q as usize].l;
        checked += 1;
        // The skip decision for the whole section (h0 = 0) from one-sided
        // upper bounds (fastcheck.rs); on failure, the interval path below.
        if let (Some(nf), true) = (&nf, q >= 1) {
            t.angle_ref(q, 0);
            let a0 = t.sections[q as usize].angles[0].as_ref().unwrap();
            if let Some(sf) = fastcheck::first_root(t, q, nf, a0) {
                if let Some((count, bound)) = fastcheck::section_bound(t, q, &sf) {
                    if fastcheck::below_log_tau(t, &bound) {
                        skips += 1;
                        if let Some(ev) = events.as_deref_mut() {
                            ev.push(SkipEvent { q, h0: 0, count, kind: SkipKind::SectionFast, log_bound: Bound::Up(bound), delta: None, x_lt1: false });
                        }
                        if opts.tail_rule {
                            if let Some(tp) = fastcheck::tail_below_tau(t, q, nf, &sf, a0) {
                                if let Some(ev) = events.as_deref_mut() {
                                    ev.push(SkipEvent {
                                        q,
                                        h0: 0,
                                        count: t.k - q,
                                        kind: SkipKind::Tail { fast: true, branch: tp.branch },
                                        log_bound: tp.log_bound,
                                        delta: Some(tp.delta),
                                        x_lt1: tp.x_lt1,
                                    });
                                }
                                break 'sections;
                            }
                        }
                        continue 'sections;
                    }
                }
            }
        }
        let sv = sec_vals(t, q, &nl);
        let negative = (q + j) % 2 == 1; // sign (-1)^(q+j) of a pair
        let h_start = if q == 0 { 1 } else { 0 };
        let mut h = h_start;
        while 2 * h < l {
            let rem = l - 2 * h; // roots not yet evaluated in this section
            t.angle_ref(q, h);
            let a = t.sections[q as usize].angles[h as usize].as_ref().unwrap();
            let (u, lt) = log_t(t, &sv, a);
            if opts.skip {
                // Rule A: (l - 2h) T(theta_h) < tau, proved.
                let bound = &lt + &t.log_count[rem as usize];
                if bound.lt(&t.log_tau) {
                    skips += 1;
                    if let Some(ev) = events.as_deref_mut() {
                        ev.push(SkipEvent { q, h0: h, count: rem, kind: SkipKind::StopInterval, log_bound: Bound::Iv(bound), delta: None, x_lt1: false });
                    }
                    if opts.tail_rule && h == 0 {
                        if let Some(tp) = tail_below_tau(t, q, &nl, &sv, a, &lt) {
                            if let Some(ev) = events.as_deref_mut() {
                                ev.push(SkipEvent {
                                    q,
                                    h0: 0,
                                    count: t.k - q,
                                    kind: SkipKind::Tail { fast: false, branch: tp.branch },
                                    log_bound: tp.log_bound,
                                    delta: Some(tp.delta),
                                    x_lt1: tp.x_lt1,
                                });
                            }
                            // every root of the sections q, q+1, ..., k-1: below tau
                            break 'sections;
                        }
                    }
                    break;
                }
            }
            if a.real {
                // (-1)^j T(pi)
                let v = lt.exp();
                acc = if j % 2 == 1 { &acc - &v } else { &acc + &v };
                terms += 1;
            } else {
                let v = pair_value(t, &sv, a, &u, &lt);
                acc = if negative { &acc - &v } else { &acc + &v };
                terms += 2;
            }
            h += 1;
        }
    }
    // radius from the skipped groups: skips * tau, exact (a small integer
    // times a power of two)
    let r = &Interval::from_i64(skips as i64, p) * &t.tau;
    let m = &(&t.one + &acc) + &r.neg().hull(&r);
    (NodeEval { m, terms, skips }, checked)
}

/// The tail rule (SOUNDNESS.md section 4). At section q (1 <= q <= k-2),
/// with log T = log T(theta_0) of this section already computed, decide
/// whether the sum of ALL roots of the sections q, q+1, ..., k-1 is PROVED to
/// be below tau in absolute value. Let psi(q') = log C(n,q') + q' log rho_q'
/// if x < 1, and log C(n,q') - (n - q') log rho_q' if x > 1. The rule needs:
///  (i) delta < 0, where delta bounds every increment psi(q'+1) - psi(q')
///      for q' >= q:  log((n-q)/(q+1)) + log x * k/(l(l-1))         (x < 1)
///                    log((n-q)/(q+1)) - log x * (n-k)/(l(l-1))     (x > 1);
/// then the sections from q on hold at most (k-q) e^psi(q) G^(-n/2)/ref_j in
/// absolute value, where G is a lower bound of |1 - v|^2 / (rho^2 if x > 1)
/// valid for all their roots:
///  (c)  if rho_q <= cos(pi/l) (x < 1), or rho_q cos(pi/l) >= 1 (x > 1):
///       G = |1 - v_(q,0)|^2 (/ rho_q^2), so the bound is (k-q) l T(theta_0);
///  (c') always: G = sin^2(pi/l), the least value of (1-s)^2 + 4 s sin^2(pi/(2l)).
pub fn tail_below_tau(t: &Tables, q: u32, nl: &NodeLogs, sv: &SecVals, a0: &Angle, lt: &Interval) -> Option<TailProof> {
    let sec = &t.sections[q as usize];
    let td = sec.tail.as_ref()?;
    let (cos_l, n_log_sin) = a0.tail.as_ref()?;
    let zero = Interval::zero(t.prec);
    let delta = if nl.x_lt1 {
        &td.log_ratio + &(&nl.log_x * &td.coef_lt)
    } else if nl.x_gt1 {
        &td.log_ratio - &(&nl.log_x * &td.coef_gt)
    } else {
        return None;
    };
    if !delta.lt(&zero) {
        return None;
    }
    // (c): the bound (k - q) l T(theta_0)
    let c_holds = if nl.x_lt1 { sv.rho.lt(cos_l) } else { (&sv.rho * cos_l).gt(&t.one) };
    if c_holds {
        let b = lt + &td.log_kql;
        if b.lt(&t.log_tau) {
            return Some(TailProof { branch: TailBranch::C, log_bound: Bound::Iv(b), delta: Bound::Iv(delta), x_lt1: nl.x_lt1 });
        }
    }
    // (c'): log((k-q) e^psi(q) sin(pi/l)^(-n) / ref_j). With
    // g = log(C(n,q)/l) + q lambda - log ref_j:  psi(q) - log ref_j is
    // g + log l (x < 1) and g + log l - n lambda (x > 1).
    let mut b = &(&sv.g + &td.log_kql) - n_log_sin;
    if nl.x_gt1 {
        b = &b - &(&t.n_iv * &sv.lambda);
    }
    if b.lt(&t.log_tau) {
        Some(TailProof { branch: TailBranch::CPrime, log_bound: Bound::Iv(b), delta: Bound::Iv(delta), x_lt1: nl.x_lt1 })
    } else {
        None
    }
}

/// The numerical value of the principal pair (q = 0, h = 0) at node j by the
/// generic pair formula. Returns (contribution to m_j, that is (-1)^j times
/// the pair's value over ref_j; it must enclose 1) and (the pair's value in
/// S(x_j) itself, that is the normalized pair value times an enclosure of
/// ref_j computed here directly as (2/k) (sin(a_j+b)/sin b)^n with an
/// integer power; it must meet (-1)^j ref_j).
pub fn principal_pair(t: &mut Tables, j: u32) -> (Interval, Interval) {
    let nl = node_logs(t, j);
    let sv = sec_vals(t, 0, &nl);
    t.angle_ref(0, 0);
    let a = t.sections[0].angles[0].as_ref().unwrap();
    let (u, lt) = log_t(t, &sv, a);
    let v = pair_value(t, &sv, a, &u, &lt);
    let contribution = if j % 2 == 1 { v.neg() } else { v.clone() };
    let reference = reference_direct(t, j);
    (contribution, &v * &reference)
}

/// An enclosure of ref_j computed directly, (2/k) (sin(a_j+b)/sin b)^n.
pub fn reference_direct(t: &Tables, j: u32) -> Interval {
    let p = t.prec;
    let (k, n) = (i64::from(t.k), i64::from(t.n));
    let sab = sin_lip(&(&t.pi * &Interval::from_ratio(i64::from(j) * k + n, n * k, p)));
    let sb = sin_lip(&(&t.pi * &Interval::from_ratio(1, k, p)));
    &Interval::from_ratio(2, k, p) * &(&sab / &sb).powi(n)
}

/// One node's final result after precision escalation.
pub struct NodeOut {
    pub j: u32,
    pub prec: u32,
    pub m: Interval,
}

/// Result of a pair.
pub struct PairResult {
    pub k: u32,
    pub n: u32,
    pub d: u32,
    pub certified: bool,
    /// The least lower end over the nodes (a point interval); None if some
    /// node's enclosure is UNDEFINED (then no finite lower bound of
    /// min_j m_j is known, and the row prints -inf).
    pub margin_lo: Option<Interval>,
    /// The least upper end over the nodes with a defined enclosure (a point
    /// interval); None if no node has one (the row prints inf).
    pub margin_hi: Option<Interval>,
    pub margin_at_j: u32,
    pub max_prec: u32,
    pub terms: u64,
    pub seconds: f64,
}

/// The margins of a pair, gathered node by node. An UNDEFINED enclosure is a
/// node that is not certified; it makes the lower margin unknown (-inf) and
/// is named in margin_at_j (the first such node), but it never stops the
/// program. The upper margin is the least upper end over the defined nodes,
/// which is still an upper bound of min_j m_j.
pub struct Margins {
    lo: Option<Interval>,
    hi: Option<Interval>,
    at_j: u32,
    undefined: bool,
    nodes: u32,
}

impl Margins {
    pub fn new() -> Margins {
        Margins { lo: None, hi: None, at_j: 0, undefined: false, nodes: 0 }
    }

    pub fn add(&mut self, j: u32, m: &Interval) {
        self.nodes += 1;
        if m.is_undefined() {
            if !self.undefined {
                self.undefined = true;
                self.at_j = j;
            }
            return;
        }
        if !self.undefined {
            let lo = m.lower();
            let new_least = match &self.lo {
                None => true,
                Some(cur) => lo.lt(cur),
            };
            if new_least {
                self.lo = Some(lo);
                self.at_j = j;
            }
        }
        let hi = m.upper();
        self.hi = Some(match self.hi.take() {
            None => hi,
            Some(cur) => cur.min(&hi),
        });
    }

    /// (margin_lo, margin_hi, margin_at_j, number of nodes seen).
    pub fn finish(self) -> (Option<Interval>, Option<Interval>, u32, u32) {
        let lo = if self.undefined { None } else { self.lo };
        (lo, self.hi, self.at_j, self.nodes)
    }
}

impl Default for Margins {
    fn default() -> Self {
        Margins::new()
    }
}

/// Evaluate every node of (k, n): first at START_PREC bits, then each node
/// whose lower bound is not positive again at twice the precision, up to
/// MAX_PREC_BITS. `on_node` sees every node's final enclosure.
pub fn eval_pair(k: u32, n: u32, skip: bool, on_node: impl FnMut(&NodeOut)) -> PairResult {
    eval_pair_with(k, n, |t, j| eval_node(t, j, skip), on_node)
}

/// `eval_pair` with the node evaluator as a parameter (the selftest passes
/// one that returns an UNDEFINED enclosure, check 11).
pub fn eval_pair_with(
    k: u32,
    n: u32,
    mut node_eval: impl FnMut(&mut Tables, u32) -> NodeEval,
    mut on_node: impl FnMut(&NodeOut),
) -> PairResult {
    let start = std::time::Instant::now();
    let d = big_d(k, n);
    let mut tables: Vec<Option<Tables>> = Vec::new();
    let mut certified = true;
    let mut margins = Margins::new();
    let mut max_prec = START_PREC;
    let mut terms = 0u64;
    let zero = Interval::zero(START_PREC);
    for j in 1..d {
        let mut level = 0usize;
        let (prec, m, ok) = loop {
            let prec = START_PREC << level;
            if tables.len() <= level {
                tables.push(None);
            }
            if tables[level].is_none() {
                tables[level] = Some(Tables::new(k, n, prec));
            }
            let ev = node_eval(tables[level].as_mut().unwrap(), j);
            terms += ev.terms;
            let ok = ev.m.gt(&zero); // definite: lower bound > 0 (false on UNDEFINED)
            if ok || prec >= MAX_PREC_BITS {
                break (prec, ev.m, ok);
            }
            level += 1;
        };
        max_prec = max_prec.max(prec);
        certified &= ok;
        margins.add(j, &m);
        on_node(&NodeOut { j, prec, m });
    }
    let (margin_lo, margin_hi, margin_at_j, nodes) = margins.finish();
    // D >= 2 for every k >= 2, n >= 2k, so there is at least one node; a
    // pair without nodes would have nothing certified.
    if nodes == 0 {
        certified = false;
    }
    PairResult {
        k,
        n,
        d,
        certified,
        margin_lo,
        margin_hi,
        margin_at_j,
        max_prec,
        terms,
        seconds: start.elapsed().as_secs_f64(),
    }
}
