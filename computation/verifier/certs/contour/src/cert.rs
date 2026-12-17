//! The certifier of one cell: steps I.1 to I.18 (Part I) and J.1 to J.20
//! (Part J) of the reading copy, written from the text only.
//!
//! Every certified quantity is an `ivl::Interval` (outward rounding on
//! MPFR). No f64 enters any of them. A "point" below is an interval whose two
//! ends coincide (the copy's "upper end" or "lower end" of a ball, taken with
//! `upper()` / `lower()`, which are exact).
//!
//! Charges that may be infinite (the copy's Arb `+inf`) are `X = Option<I>`,
//! `None` meaning +infinity. An infinite charge can never give a certified
//! margin, so wherever the text would subtract an infinite charge this
//! program refuses the cell at once (same outcome: the cell is split).
//!
//! The helpers (the residual `Sad`, the saddle search `saddle_bracket`, the
//! tail rates `Tail`, `compose`, `accepts`, `i2`, ...) are public so that the
//! tests in tests/ can call each of them on stored arguments; `cert` is the
//! only entry point the cover uses.

use crate::q::Q;
use ivl::Interval;

pub type I = Interval;
/// A charge that may be +infinity (None).
pub type X = Option<I>;

/// Why a cell was not accepted. `kind` is a short fixed label (used to
/// count refusals by cause), `detail` names the numbers.
#[derive(Clone, Debug)]
pub struct Refusal {
    pub kind: &'static str,
    pub detail: String,
}

fn refuse<T>(kind: &'static str, detail: String) -> Result<T, Refusal> {
    Err(Refusal { kind, detail })
}

/// Short printing of an interval (12 significant digits, outward).
pub fn s(x: &I) -> String {
    x.to_decimal_string(12)
}

/// The lower end of `x` printed with `digits` digits rounded down.
pub fn lo_str(x: &I, digits: usize) -> String {
    let t = x.to_decimal_string(digits);
    match t.strip_prefix('[').and_then(|u| u.split_once(',')) {
        Some((a, _)) => a.to_string(),
        None => "UNDEFINED".to_string(),
    }
}

/// The upper end of `x` printed with `digits` digits rounded up.
pub fn up_str(x: &I, digits: usize) -> String {
    let t = x.to_decimal_string(digits);
    match t.strip_prefix('[').and_then(|u| u.split_once(',')) {
        Some((_, b)) => b.trim_end_matches(']').to_string(),
        None => "UNDEFINED".to_string(),
    }
}

/// Upper ends of the finite alternatives; the least of them as a point, or
/// +infinity if none is finite. (The copy's `least`; an UNDEFINED
/// alternative, which ivl returns where Arb would return a NaN or a ball
/// with an infinite radius, is skipped like an infinite one: every
/// alternative that is kept is by itself a valid upper bound.)
pub fn least(alts: &[&X]) -> X {
    let mut best: Option<I> = None;
    for a in alts {
        if let Some(x) = a {
            if !x.is_finite() {
                continue;
            }
            let u = x.upper();
            best = Some(match best {
                None => u,
                Some(b) => {
                    if u.lt(&b) {
                        u
                    } else {
                        b
                    }
                }
            });
        }
    }
    best
}

pub fn xadd(a: &X, b: &X) -> X {
    match (a, b) {
        (Some(x), Some(y)) => Some(x + y),
        _ => None,
    }
}

pub fn xmul(a: &X, b: &I) -> X {
    a.as_ref().map(|x| x * b)
}

/// Cached data of one circle radius of J.8: r_c, J_abs(r_c), and per arc i
/// the pair (r_c x_{i+1}, l_i).
pub struct CapData {
    pub rc: I,
    pub log_rc: I,
    pub arcs: Vec<(I, I)>,
}

/// Precision and constants shared by every cell (one per thread).
pub struct Ctx {
    pub p: u32,
    pub zero: I,
    pub one: I,
    pub two: I,
    pub half: I,
    pub pi: I,
    pub pi2: I,
    pub e: I,
    pub two_pi: I,
    pub caps: Vec<CapData>,
    /// (r0, J_abs(r0), log r0) for r0 = 1, 2, 3, 4 (J.6).
    pub r0s: Vec<(I, I, I)>,
    /// (r_c, J_abs(r_c), log r_c) for r_c = 5/2, 7/2, 9/2 (J.7).
    pub tails: Vec<(I, I, I)>,
}

impl Ctx {
    pub fn new(p: u32) -> Ctx {
        let zero = I::from_i64(0, p);
        let one = I::from_i64(1, p);
        let two = I::from_i64(2, p);
        let half = I::from_ratio(1, 2, p);
        let pi = I::pi(p);
        let pi2 = pi.sqr();
        let e = one.exp();
        let two_pi = &two * &pi;
        let mut cx = Ctx { p, zero, one, two, half, pi, pi2, e, two_pi, caps: vec![], r0s: vec![], tails: vec![] };
        // J.8: the arc data of the seven circles r_c = 3/2, 2, ..., 9/2.
        let mut caps = Vec::new();
        for j in 3..=9i64 {
            let rc = cx.q(j, 2);
            let jab = cx.jabs(&rc).expect("J_abs on the fixed circle radii");
            let mut arcs = Vec::new();
            for i in 0..24i64 {
                let xi = cx.q(i, 24);
                let xi1 = cx.q(i + 1, 24);
                let x = xi.hull(&xi1);
                let one_minus = (&cx.one - &x.sqr()).max(&cx.zero);
                let y = &rc * &one_minus.sqrt();
                let ci = y.cos().upper();
                let den = &cx.two * &(&(&rc * &xi).cosh() - &ci);
                let ell = if den.gt(&cx.zero) { (&rc / &den.sqrt()).log() } else { jab.clone() };
                arcs.push((&rc * &xi1, ell));
            }
            let log_rc = rc.log();
            caps.push(CapData { rc, log_rc, arcs });
        }
        cx.caps = caps;
        let mut r0s = Vec::new();
        for r0 in 1..=4i64 {
            let r = cx.k(r0);
            let j = cx.jabs(&r).expect("J_abs(r0)");
            let l = r.log();
            r0s.push((r, j, l));
        }
        cx.r0s = r0s;
        let mut tails = Vec::new();
        for num in [5i64, 7, 9] {
            let r = cx.q(num, 2);
            let j = cx.jabs(&r).expect("J_abs(r_c)");
            let l = r.log();
            tails.push((r, j, l));
        }
        cx.tails = tails;
        cx
    }

    pub fn k(&self, n: i64) -> I {
        I::from_i64(n, self.p)
    }
    pub fn q(&self, n: i64, d: i64) -> I {
        I::from_ratio(n, d, self.p)
    }
    /// The exact rational x as an interval [x D, x U].
    pub fn qq(&self, x: &Q) -> I {
        let n = i64::try_from(x.n).expect("numerator fits i64");
        let d = i64::try_from(x.d).expect("denominator fits i64");
        I::from_ratio(n, d, self.p)
    }

    /// J_abs(r) = log(r / (2 sin(r/2))), 0 < r < 2 pi required (J.6).
    pub fn jabs(&self, r: &I) -> Result<I, Refusal> {
        if !(r.gt(&self.zero) && r.lt(&self.two_pi)) {
            return refuse("J_abs: 0 < r < 2pi not certain", format!("r={}", s(r)));
        }
        Ok((r / &(&self.two * &(r / &self.two).sin())).log())
    }

    /// H_J(r) = (1 + r^2/36) / (12 (1 - r^2/36)^2), r^2/36 < 1 required (I.12.1).
    pub fn hcur(&self, r: &I) -> Result<I, Refusal> {
        let r2 = &r.sqr() / &self.k(36);
        if !r2.lt(&self.one) {
            return refuse("hcur: r^2/36 < 1 not certain", format!("r={}", s(r)));
        }
        Ok(&(&self.one + &r2) / &(&self.k(12) * &(&self.one - &r2).sqr()))
    }

    /// Enclosure of J_even'(v) on the real interval v (I.12.2).
    pub fn hp(&self, v: &I) -> Result<I, Refusal> {
        let ub = v.abs().upper();
        let ub2 = &ub.sqr() / &self.k(36);
        if !ub2.lt(&self.one) {
            return refuse("hp: |v|^2/36 < 1 not certain", format!("v={}", s(v)));
        }
        let er5 = &(&self.two * &ub.powi(5)) / &(&self.k(51840) * &(&self.one - &ub2));
        let e = er5.upper();
        let ball = (-&e).hull(&e);
        let lin = v / &self.k(12);
        let cub = &v.powi(3) / &self.k(720);
        Ok(&(&(-&lin) + &cub) + &ball)
    }

    /// lr(x) = log(1 + x) / x (I.10), for x > 0.
    pub fn lr(&self, x: &I) -> I {
        &x.log1p() / x
    }

    /// Re LogMean(z), z = x + i w, x > 0 (I.11, J.20): the series when
    /// |z - 1| < 1/1000 is certain, otherwise Re((z log z - q)/q), q = z - 1,
    /// with the principal logarithm log z = log|z| + i atan(w/x).
    pub fn logmean(&self, x: &I, w: &I) -> I {
        let qr = x - &self.one;
        let qi = w.clone();
        let q2 = &qr.sqr() + &qi.sqr();
        let qabs = q2.sqrt();
        if qabs.lt(&self.q(1, 1000)) {
            let err = (&q2 / &(&self.k(6) * &(&self.one - &qabs))).upper();
            return &(&qr / &self.two) + &(-&err).hull(&err);
        }
        let l = &(x.sqr() + w.sqr()).log() / &self.two; // log|z|
        let th = (w / x).atan(); // arg z, x > 0
        // z log z = (x l - w th) + i (x th + w l)
        let nr = &(&(x * &l) - &(w * &th)) - &qr;
        let ni = &(&(x * &th) + &(w * &l)) - &qi;
        &(&(&nr * &qr) + &(&ni * &qi)) / &q2
    }

    /// sc_kappa(R) of J.14, kappa = 1/2 (half = true) or 1; None = +inf.
    pub fn sc(&self, r: &X, half: bool, nbox: &I) -> X {
        let r = match r {
            Some(r) if r.is_finite() => r,
            _ => return None,
        };
        let ru = r.upper();
        if !ru.lt(&self.zero) {
            return None;
        }
        let kap = if half { self.half.clone() } else { self.one.clone() };
        let rn = &ru * nbox;
        if !rn.lt(&(-&kap)) {
            let base = &kap / &(&(-&ru) * &self.e);
            Some(if half { base.sqrt() } else { base })
        } else {
            let ex = rn.exp();
            Some(if half { &nbox.sqrt() * &ex } else { nbox * &ex })
        }
    }
}

/// A cell as the certifier sees it: exact ratio and t ends, and the points
/// N_lo, N_hi formed by the cover (I.1 item 3).
pub struct CellIn {
    pub clo: Q,
    pub chi: Q,
    pub nlo: I,
    pub nhi: I,
    pub t1: Q,
    pub t2: Q,
}

/// Gate values of one accepted cell, each in its adverse direction.
pub struct Gates {
    pub nbox: I,       // lower end; > e and > 2
    pub logit_steps: usize, // outward steps used, <= 8 per side
    pub hp_arg: I,     // upper end of |tN sigma| seen by hp; < 6
    pub dpos: I,       // least lower end of [d_-], [d_+]; > 0
    pub vlo: I,        // lower end; > 0
    pub rsq_ratio: I,  // upper end of R_sq/B_loc^2; < 1
    pub ya_check: I,   // lower end of y_A sqrt(n_box V_lo); > 4
    pub rloc: I,       // upper end; < 5
    pub gloc: I,       // lower end; > 0
    pub rbar: I,       // upper end; < 6
    pub rem: I,        // lower end of 1/(2B^2) - e_loc; > 0
    pub glg: I,        // lower end; > 0
    pub near_loss: I,  // lower end of near - loss; > 0
    pub wtest: I,      // upper end of the weight test (J.11); < 1
}

pub struct CertOut {
    pub margin: I,
    pub upper: I,
    pub near: I,
    pub loss: I,
    pub tail0: I,
    pub middle: I,
    pub last: I,
    pub trunc: I,
    pub outer: I,
    pub peak: I,
    pub bloc: I,
    pub ya: I,
    pub yf: I,
    pub nbands: usize,
    pub wins: [usize; 3],
    pub eta: I,
    pub wbox1: I,
    pub kang: I,
    pub m0: I,
    pub m0c1: I,
    pub m0c2: I,
    pub vhi: I,
    pub msc: I,
    pub sigma: I,
    pub lgt: (Q, Q),
    /// rate(4) (I.11), for the copy's hand test 3 only.
    pub rate4: I,
    pub gates: Gates,
    /// xi_max (upper end) and Sigma_4 (upper end) of I.9, for the tests.
    pub xmax: I,
    pub f4: I,
    /// The inputs of the tail rates of this cell, for the tests.
    pub tail_inputs: TailInputs,
}

/// Inputs of the residual enclosure at a point logit (I.4).
pub struct Sad<'a> {
    pub cx: &'a Ctx,
    pub rho: &'a I,
    pub one_minus_rho: I,
    /// The midpoint m of the ball rho, as ivl's `midpoint()` gives it: an
    /// interval that is a point when (lo + hi)/2 is representable, else one
    /// unit in the last place wide. The residual is a quadratic in rho
    /// written about m, xi_int(rho) = Q(m; rho - m), which holds exactly for
    /// EVERY real m; the interval evaluation below encloses Q(m; rho - m)
    /// for every m in this interval and every rho in the cell, so it
    /// encloses xi_int whether or not m is a point.
    pub rho_mid: I,
    pub alpha: &'a I,
    pub tn: I,
    pub n2: I,
    pub n4: I,
    pub emulate_ball: bool,
}

impl<'a> Sad<'a> {
    /// The residual's inputs for the cell ball rho = 1/c, alpha = 1/2 - rho,
    /// t and N (I.4); with `emulate_ball` the diagnostic ball formulas.
    pub fn new(cx: &'a Ctx, rho: &'a I, alpha: &'a I, t: &I, nn: &I, emulate_ball: bool) -> Sad<'a> {
        Sad {
            cx,
            rho,
            one_minus_rho: &cx.one - rho,
            rho_mid: rho.midpoint(),
            alpha,
            tn: if emulate_ball { ball_mul(t, nn) } else { t * nn },
            n2: if emulate_ball { ball_sqr(nn) } else { nn.sqr() },
            n4: if emulate_ball { ball_sqr(&ball_sqr(nn)) } else { nn.powi(4) },
            emulate_ball,
        }
    }

    /// (lower point, upper point) of the residual at the exact logit `lgt`,
    /// valid for every (rho, N, t) of the cell (I.4, MACHINE). Also returns
    /// the upper end of |tN sigma| passed to hp.
    pub fn at(&self, lgt: &Q) -> Result<(I, I, I), Refusal> {
        let cx = self.cx;
        let one = &cx.one;
        let z = cx.qq(lgt);
        let es = z.expm1();
        let dm = one / &(one + &(self.rho * &es));
        let sigma = &es * &dm;
        let xn = self.rho / &dm;
        let ez = z.exp();
        let xp = &self.one_minus_rho / &(&dm * &ez);
        let xi_int = if lgt.is_zero() {
            self.alpha.clone()
        } else {
            let bm = &self.rho_mid + &(one / &es);
            let dr = self.rho - &self.rho_mid;
            let a = &bm - &(&z * &bm.sqr());
            let b = &(one - &(&(&cx.two * &z) * &bm)) * &dr;
            // Diagnostic only (CONTOUR_EMULATE_BALL set): the square of the
            // ball dr (midpoint 0) as Arb forms it, the symmetric [-r^2, r^2];
            // a wider enclosure of the same number, so still valid.
            let drsq = if self.emulate_ball {
                let r2 = dr.abs().upper().sqr().upper();
                (-&r2).hull(&r2)
            } else {
                dr.sqr()
            };
            let c = &z * &drsq;
            &(&a + &b) - &c
        };
        let v = &self.tn * &sigma;
        let hpv = cx.hp(&v)?;
        let rel = &xi_int - &(&self.tn * &(self.alpha + &hpv));
        let dp = &dm * &ez;
        let er = &(&(&dm.powi(-2) - &dp.powi(-2)).abs() * &self.n4) / &cx.k(8);
        let mid = &rel + &(&(&(&xp - &xn) * &self.n2) / &cx.two);
        let lower = (&mid - &er).lower().max(&(&rel - &(&xn * &self.n2)).lower());
        let upper = (&mid + &er).upper().min(&(&rel + &(&xp * &self.n2)).upper());
        Ok((lower, upper, v.abs().upper()))
    }
}

/// Diagnostic only: the square of [lo, hi] as Arb's ball square gives it,
/// (m +- r)^2 = m^2 +- (2|m| r + r^2) with m, r the midpoint and the radius,
/// i.e. [lo^2 - 2r^2, hi^2] for 0 <= lo; an enclosure that contains the
/// interval square, so wider and still valid.
pub fn ball_sqr(x: &I) -> I {
    let lo = x.lower();
    let hi = x.upper();
    let two = I::from_i64(2, x.prec());
    let m = &(&lo + &hi) / &two;
    let r = &(&hi - &lo) / &two;
    let mm = m.sqr();
    let rad = &(&(&two * &m.abs()) * &r) + &r.sqr();
    (&mm - &rad).lower().hull(&(&mm + &rad).upper())
}

/// Diagnostic only: the product of two intervals as Arb's ball product gives
/// it, m_x m_y +- (|m_x| r_y + |m_y| r_x + r_x r_y); it contains the interval
/// product, so it is wider and still valid.
pub fn ball_mul(x: &I, y: &I) -> I {
    let two = I::from_i64(2, x.prec());
    let mx = &(&x.lower() + &x.upper()) / &two;
    let rx = &(&x.upper() - &x.lower()) / &two;
    let my = &(&y.lower() + &y.upper()) / &two;
    let ry = &(&y.upper() - &y.lower()) / &two;
    let m = &mx * &my;
    let rad = &(&(&mx.abs() * &ry) + &(&my.abs() * &rx)) + &(&rx * &ry);
    let lo = (&m - &rad).lower();
    let hi = (&m + &rad).upper();
    lo.hull(&hi).hull(&(x * y))
}

/// i2(d) for a point d (I.8 MACHINE, J.20).
pub fn i2(cx: &Ctx, d: &I) -> I {
    let one = &cx.one;
    if (d - one).abs().lt(&cx.q(1, 10000)) {
        let three = cx.k(3);
        let a = one / &(&three * &d.max(one).sqr());
        let b = one / &(&three * &d.min(one).sqr());
        a.hull(&b)
    } else {
        &(&(d - &(&cx.two * &d.log())) - &(one / d)) / &(d - one).powi(3)
    }
}

/// The per-cell inputs of `Tail` (owned, so that a test can rebuild the
/// tail rates of a cell and vary one input).
#[derive(Clone)]
pub struct TailInputs {
    pub nbox: I,
    pub jlo: I,
    pub alpha_up: I,
    pub parts: Vec<(I, I, I)>, // (rho_lo, d_hi, LogMean(d_hi)) per side
    pub bloc: I,
    pub rbox: I,
    pub nhi: I,
    pub sigmax: I,
    pub sqvhi: I,
    pub outerrate: I,
    pub jp: I,
    pub tmax: I,
    pub half_over_b2: I,
    pub wbox: Vec<I>,
}

/// Per-cell quantities used by the charges of J.6 to J.16.
pub struct Tail<'a> {
    pub cx: &'a Ctx,
    pub nbox: I,
    pub jlo: I,
    pub alpha_up: I,
    pub lognb: I,
    pub caps: Vec<(I, I, I)>,     // (r_c, Cap upper bound for this cell, log r_c)
    pub r0vals: Vec<(I, I, I)>,   // (r0, alpha_up r0 + J_abs(r0), log r0)
    pub tailvals: Vec<(I, I, I)>, // (r_c, alpha_up r_c + J_abs(r_c), log r_c)
    pub parts: Vec<(I, I, I)>,    // (rho_lo, d_hi, LogMean(d_hi)) per side
    pub bloc: I,
    pub rbox: I,
    pub nhi: I,
    pub sigmax: I,
    pub sqvhi: I,
    pub outerrate: I,
    pub jp: I,
    pub tmax: I,
    pub half_over_b2: I,
    pub wbox: Vec<I>,
}

impl<'a> Tail<'a> {
    /// The tail data of a cell (J.6 to J.9): the circle caps Cap(r_c) for
    /// this cell's alpha^up (J.8: the largest upper end over the arcs of
    /// alpha^up r_c x_{i+1} + l_i), and the candidates of R_poly and R_tail.
    pub fn new(cx: &'a Ctx, t: &TailInputs) -> Tail<'a> {
        let alpha_up = &t.alpha_up;
        let mut caps = Vec::new();
        for cd in &cx.caps {
            let mut best: Option<I> = None;
            for (rcx, ell) in &cd.arcs {
                let v = (&(alpha_up * rcx) + ell).upper();
                best = Some(match best {
                    None => v,
                    Some(b) => {
                        if b.lt(&v) {
                            v
                        } else {
                            b
                        }
                    }
                });
            }
            caps.push((cd.rc.clone(), best.unwrap(), cd.log_rc.clone()));
        }
        let r0vals = cx.r0s.iter().map(|(r, j, l)| (r.clone(), &(alpha_up * r) + j, l.clone())).collect();
        let tailvals = cx.tails.iter().map(|(r, j, l)| (r.clone(), &(alpha_up * r) + j, l.clone())).collect();
        Tail {
            cx,
            nbox: t.nbox.clone(),
            jlo: t.jlo.clone(),
            alpha_up: alpha_up.clone(),
            lognb: &t.nbox.log() / &t.nbox,
            caps,
            r0vals,
            tailvals,
            parts: t.parts.clone(),
            bloc: t.bloc.clone(),
            rbox: t.rbox.clone(),
            nhi: t.nhi.clone(),
            sigmax: t.sigmax.clone(),
            sqvhi: t.sqvhi.clone(),
            outerrate: t.outerrate.clone(),
            jp: t.jp.clone(),
            tmax: t.tmax.clone(),
            half_over_b2: t.half_over_b2.clone(),
            wbox: t.wbox.clone(),
        }
    }

    /// R_poly(r_T) of J.6 and J.9: a point (the upper end).
    ///
    /// log max(r_T/r_c, 1) is evaluated as max(log r_T - log r_c, 0) with
    /// log r_c cached (the same number for every r_T in the interval: both
    /// sides are max(log r_T - log r_c, 0)); the candidates r_c = min(r0, r_T)
    /// that coincide (every r0 above a point r_T gives r_c = r_T) are
    /// evaluated once.
    pub fn polyrate(&self, rt: &I) -> Result<I, Refusal> {
        let cx = self.cx;
        let lrt = rt.log();
        let mut best: Option<I> = None;
        let take = |v: I, best: &mut Option<I>| {
            *best = Some(match best.take() {
                None => v,
                Some(b) => b.min(&v),
            });
        };
        let mut cache: Vec<(I, I)> = Vec::new();
        for (r0, base, lr0) in &self.r0vals {
            let val = if !rt.lower().lt(r0) {
                // r_T >= r0 everywhere: r_c = min(r0, r_T) = r0 exactly.
                base + &(&lrt - lr0).max(&cx.zero)
            } else {
                let rc = r0.min(rt);
                if !rc.gt(&cx.zero) {
                    continue;
                }
                match cache.iter().find(|(r, _)| r.encloses(&rc) && rc.encloses(r)) {
                    Some((_, v)) => v.clone(),
                    None => {
                        let v = &(&(&self.alpha_up * &rc) + &cx.jabs(&rc)?) + &(rt / &rc).max(&cx.one).log();
                        cache.push((rc, v.clone()));
                        v
                    }
                }
            };
            take(val, &mut best);
        }
        for (_rc, cap, lrc) in &self.caps {
            let val = &(cap + &(&lrt - lrc).max(&cx.zero)) + &self.lognb;
            take(val, &mut best);
        }
        match best {
            Some(b) => Ok((&b - &self.jlo).upper()),
            None => refuse("polyrate: no candidate", format!("r_T={}", s(rt))),
        }
    }

    /// R_tail(r_T) of J.7 and J.9 (before subtracting dec); None = +inf.
    /// log(r_T/r_c) is evaluated as log r_T - log r_c (log r_c cached).
    pub fn rtail(&self, rt: &I) -> X {
        let cx = self.cx;
        if !rt.lt(&cx.k(4)) {
            return None;
        }
        let lrt = rt.log();
        let f = &cx.one - &(&cx.one / &self.nbox);
        let mut best: Option<I> = None;
        for (rc, base, lrc) in &self.tailvals {
            if rt.lt(rc) {
                let v = &(base + &(&f * &(&lrt - lrc))) - &self.jlo;
                best = Some(match best {
                    None => v,
                    Some(b) => b.min(&v),
                });
            }
        }
        for (rc, cap, lrc) in &self.caps {
            if rt.lt(rc) {
                let ratio = rt / rc;
                let v = &(&(cap + &(&f * &(&lrt - lrc))) - &(&(&cx.one - &ratio).log() / &self.nbox)) - &self.jlo;
                best = Some(match best {
                    None => v,
                    Some(b) => b.min(&v),
                });
            }
        }
        best
    }

    /// rate(y) of I.11: a point (lower end).
    pub fn rate(&self, y: &I) -> I {
        let cx = self.cx;
        let mut acc = cx.zero.clone();
        for (wl, du, lmd) in &self.parts {
            let w = wl * y;
            let lm = cx.logmean(du, &w);
            acc = &acc + &(wl * &(&lm - lmd));
        }
        acc.lower()
    }

    pub fn sc(&self, r: &X, half: bool) -> X {
        self.cx.sc(r, half, &self.nbox)
    }

    /// The charge of one band [ylo, yhi] (J.13) and the index of the
    /// winning option (0: option 1, 1: option 2, 2: option 3).
    pub fn band(&self, ylo: &I, yhi: &I) -> Result<(X, usize), Refusal> {
        let cx = self.cx;
        let dec = self.rate(ylo);
        let sroot = (&self.sigmax.sqr() + &yhi.sqr()).sqrt();
        let rt = (&(&self.bloc * &self.nhi) * &sroot).upper();
        let rt_all = &(&self.rbox * &self.nhi) * &sroot;
        let w = &(yhi - ylo) * &self.sqvhi;
        let quarter_b = &self.bloc / &cx.k(4);
        let quarter_r = &self.rbox / &cx.k(4);
        // exterior part of options 2 and 3 (oc)
        let rp = self.polyrate(&rt)?;
        let ro: X = Some(&(&self.outerrate + &rp) - &dec);
        let oc = xmul(&xadd(&self.sc(&ro, true), &xmul(&self.sc(&ro, false), &quarter_b)), &w);
        // option 2 (2 poly)
        let poly = self.sc(&Some(&rp - &dec), true);
        let opt2 = xmul(&poly, &cx.two);
        // option 1 (allp)
        let rpa = self.polyrate(&rt_all)?;
        let ra: X = Some(&rpa - &dec);
        let allp = xmul(&xadd(&self.sc(&ra, true), &xmul(&self.sc(&ra, false), &quarter_r)), &w);
        // option 3 (analytic)
        let mut analytic: X = None;
        let tr: X = self.rtail(&rt).map(|x| (&x - &dec).upper());
        if rt.lt(&cx.k(4)) {
            if let Some(trv) = &tr {
                if trv.lt(&cx.zero) {
                    let g = cx.hcur(&rt)?;
                    let p1 = (&self.jp + &(&(&(&g * &self.tmax) * &self.sigmax) * &self.nhi)).upper();
                    let e1 = (&(&g * &self.sigmax.sqr()) / &(&cx.two * &self.nbox)).upper();
                    let ab = &self.half_over_b2 - &e1;
                    if ab.gt(&cx.zero) {
                        let e = &ab / &cx.two;
                        let abe = &ab - &e;
                        let bg = &(&(&cx.pi2 * &(&e1 + &e)).exp() * &(-&(&(&cx.k(80) * &cx.pi2) * &abe)).exp())
                            / &(&cx.one - &(-&(&(&cx.k(40) * &cx.pi2) * &abe)).exp());
                        let ex = &(&(&g * &self.bloc.sqr()) * &yhi.sqr()) / &cx.two;
                        let f = self.sc(&Some(-&dec), true);
                        let mut inner = (&(&(&p1 * &cx.pi) * yhi) + &(&e1 * &cx.pi2)).exp();
                        for h in 1..=3i64 {
                            let bh = &cx.k(2 * h + 1) * &cx.pi;
                            let term = (&(&(&p1 * &bh) * yhi) + &(&e1 * &bh.sqr())).exp();
                            inner = &inner + &(&self.wbox[(h - 1) as usize] * &term);
                        }
                        let gauss_h4 = (&(&p1.sqr() * &yhi.sqr()) / &(&cx.k(4) * &e)).exp();
                        inner = &inner + &(&bg * &gauss_h4);
                        let first = xmul(&f, &(&ex.exp() * &inner));
                        let second = xmul(&self.sc(&tr, true), &cx.two);
                        analytic = xadd(&first, &second);
                    }
                }
            }
        }
        // band = least(allp, oc + w * least(2 poly, analytic))
        let inner_least = least(&[&opt2, &analytic]);
        let alt2 = xadd(&oc, &xmul(&inner_least, &w));
        let res = least(&[&allp, &alt2]);
        // which option won (for the transcript only)
        let mut win = 0usize;
        if let (Some(r), Some(a2)) = (&res, &alt2) {
            let a2u = a2.upper();
            let same_as_alt2 = !r.lt(&a2u) && !a2u.lt(r);
            if same_as_alt2 {
                win = 1;
                if let (Some(il), Some(an)) = (&inner_least, &analytic) {
                    let anu = an.upper();
                    if !il.lt(&anu) && !anu.lt(il) {
                        win = 2;
                    }
                }
            }
        }
        Ok((res, win))
    }
}

/// The certified bracket of the saddle logit (I.5, J.18): lgt+ < lgt-, the
/// residual certainly > 0 at lgt+ and certainly < 0 at lgt- on the whole
/// cell, and the number of outward steps the search used on each side.
#[derive(Clone, Copy, Debug)]
pub struct Bracket {
    pub lplus: Q,
    pub lminus: Q,
    pub steps: usize,
    pub rsteps: usize,
}

/// The saddle search of I.5 and J.18 on a residual enclosure `at` (for a
/// cell, `Sad::at`): the outward expansion from -2 and 10 by steps of 4 (at
/// most 8 per side), the certain sign test at both ends, then 24 bisections
/// for lgt+ (moved only where the LOWER end of the residual is certainly
/// > 0) and 24 for lgt- (moved only where the UPPER end is certainly < 0).
/// `hp_arg` collects the largest |tN sigma| that hp saw. After the order
/// check, both ends are evaluated once more and must again give the
/// certified signs (it cannot fail unless
/// the bisection moved an end on an uncertified sign).
pub fn saddle_bracket<F>(zero: &I, at: F, hp_arg: &mut I) -> Result<Bracket, Refusal>
where
    F: Fn(&Q) -> Result<(I, I, I), Refusal>,
{
    let track = |x: &I, acc: &mut I| {
        *acc = acc.max(x);
    };
    let mut steps = 0usize;
    let mut left = Q::int(-2);
    for _ in 0..8 {
        let (lo, _, a) = at(&left)?;
        track(&a, hp_arg);
        if lo.gt(zero) {
            break;
        }
        left = left.sub(Q::int(4));
        steps += 1;
    }
    let mut right = Q::int(10);
    let mut rsteps = 0usize;
    for _ in 0..8 {
        let (_, up, a) = at(&right)?;
        track(&a, hp_arg);
        if up.lt(zero) {
            break;
        }
        right = right.add(Q::int(4));
        rsteps += 1;
    }
    {
        let (lo, _, a) = at(&left)?;
        let (_, up, b) = at(&right)?;
        track(&a, hp_arg);
        track(&b, hp_arg);
        if !(lo.gt(zero) && up.lt(zero)) {
            return refuse(
                "finite logit expansion refused",
                format!("left={} lower={} right={} upper={}", left, s(&lo), right, s(&up)),
            );
        }
    }
    let (mut lo, mut hi) = (left, right);
    for _ in 0..24 {
        let md = lo.mid(hi);
        let (l, _, a) = at(&md)?;
        track(&a, hp_arg);
        if l.gt(zero) {
            lo = md;
        } else {
            hi = md;
        }
    }
    let lplus = lo;
    let (mut lo, mut hi) = (left, right);
    for _ in 0..24 {
        let md = lo.mid(hi);
        let (_, u, a) = at(&md)?;
        track(&a, hp_arg);
        if u.lt(zero) {
            hi = md;
        } else {
            lo = md;
        }
    }
    let lminus = hi;
    if lplus > lminus {
        return refuse("logit order", format!("lgt+={} lgt-={}", lplus, lminus));
    }
    // Re-check of the two ends: the residual must be certainly
    // positive at lgt+ and certainly negative at lgt- (the corner lemma of
    // I.6 needs both signs). hp_arg is not touched: both logits were
    // already evaluated above.
    let (l, _, _) = at(&lplus)?;
    if !l.gt(zero) {
        return refuse("bracket end lgt+ not certified", format!("lgt+={} lower={}", lplus, s(&l)));
    }
    let (_, u, _) = at(&lminus)?;
    if !u.lt(zero) {
        return refuse("bracket end lgt- not certified", format!("lgt-={} upper={}", lminus, s(&u)));
    }
    Ok(Bracket { lplus, lminus, steps, rsteps })
}

/// margin = near - loss - middle - 2 trunc - outer and
/// upper = peak + loss + middle + 2 trunc + outer, as intervals (J.17).
pub fn compose(two: &I, near: &I, loss: &I, middle: &I, trunc: &I, outer: &I, peak: &I) -> (I, I) {
    let two_trunc = two * trunc;
    let margin = &(&(&(near - loss) - middle) - &two_trunc) - outer;
    let upper = &(&(&(peak + loss) + middle) + &two_trunc) + outer;
    (margin, upper)
}

/// The acceptance rule of I.1 item 3: the lower end of the margin is
/// certainly above `floor` (0 for the copy's rule) and `upper` is finite.
pub fn accepts(o: &CertOut, floor: &I) -> bool {
    o.margin.gt(floor) && o.upper.is_finite()
}

/// The certifier of a cell: Ok(out) with out.margin and out.upper, or the
/// refusal. The cover accepts iff Ok and `accepts(out, floor)`.
pub fn cert(cx: &Ctx, cell: &CellIn) -> Result<CertOut, Refusal> {
    let one = &cx.one;
    let zero = &cx.zero;
    let two = &cx.two;
    let pi = &cx.pi;
    let pi2 = &cx.pi2;
    let timing = std::env::var_os("CONTOUR_TIMING").is_some();
    // Diagnostic switch, never used by the certificates: widen N^2, N^4 and
    // dr^2 in the residual (I.4) to what Arb's ball squares give, to test
    // whether the differences with the copy's worked cells come from there.
    let emulate_ball = std::env::var_os("CONTOUR_EMULATE_BALL").is_some();
    let t0 = std::time::Instant::now();
    let mark = |what: &str| {
        if timing {
            eprintln!("timing {:>8.3} ms  {}", t0.elapsed().as_secs_f64() * 1e3, what);
        }
    };

    // ---- (1) domain (I.13 MACHINE (1); rational6 lines 154 to 157)
    if cell.clo < Q::int(2) || cell.chi < cell.clo || cell.t2 < cell.t1 {
        return refuse("domain", format!("c=[{},{}] t=[{},{}]", cell.clo, cell.chi, cell.t1, cell.t2));
    }
    if cell.nlo.lt(zero) || cell.nhi.lt(&cell.nlo) || !cell.nhi.gt(zero) {
        return refuse("domain", format!("N=[{},{}]", s(&cell.nlo), s(&cell.nhi)));
    }
    let c = cx.qq(&cell.clo).hull(&cx.qq(&cell.chi));
    let nn = cell.nlo.hull(&cell.nhi);
    let t = cx.qq(&cell.t1).hull(&cx.qq(&cell.t2));
    let rho = one / &c;
    let alpha = &cx.half - &rho;
    let nhi = cell.nhi.upper();
    let nbox = (one / &nhi.sqr()).lower();
    if !(nbox.gt(&cx.e) && nbox.gt(two)) {
        return refuse("n_box > e, n_box > 2", format!("n_box={}", s(&nbox)));
    }
    let tmax = t.abs().upper();

    // ---- (2) saddle bracket (I.4, I.5, J.18) and corners (I.6)
    let sad = Sad::new(cx, &rho, &alpha, &t, &nn, emulate_ball);
    let mut hp_arg = zero.clone();
    let Bracket { lplus, lminus, steps, rsteps } = saddle_bracket(zero, |l: &Q| sad.at(l), &mut hp_arg)?;
    let (la, lb) = (lplus.min(lminus), lplus.max(lminus));
    let rho_a = rho.lower();
    let rho_b = rho.upper();
    let mut sig_h: Option<I> = None;
    let mut dm_h: Option<I> = None;
    let mut dp_h: Option<I> = None;
    for rr in [&rho_a, &rho_b] {
        for ll in [la, lb] {
            let z = cx.qq(&ll);
            let es = z.expm1();
            let dm = one / &(one + &(rr * &es));
            let sg = &es * &dm;
            let dp = &dm * &z.exp();
            sig_h = Some(match sig_h {
                None => sg,
                Some(h) => h.hull(&sg),
            });
            dm_h = Some(match dm_h {
                None => dm,
                Some(h) => h.hull(&dm),
            });
            dp_h = Some(match dp_h {
                None => dp,
                Some(h) => h.hull(&dp),
            });
        }
    }
    let sigma = sig_h.unwrap();
    let dmh = dm_h.unwrap();
    let dph = dp_h.unwrap();

    mark("before (3) weights");
    // ---- (3) weights: V_lo, V_hi, xi_max, Sigma_4, sides (I.7 to I.9)
    let nflat = nn.lower().max(zero);
    let nsharp = nn.upper();
    let mut vlo = zero.clone();
    let mut vhi = zero.clone();
    let mut xmax = zero.clone();
    let mut f4 = zero.clone();
    let mut parts: Vec<(I, I, I)> = Vec::new();
    let mut dpos = one.clone();
    let three_halves = cx.q(3, 2);
    for (w, d) in [(rho.clone(), dmh.clone()), (one - &rho, dph.clone())] {
        let wl = w.lower();
        let wu = w.upper();
        let dl = d.lower();
        let du = d.upper();
        if !(dl.gt(zero) && wl.gt(zero)) {
            return refuse("weights: positive ends", format!("d={} width={}", s(&d), s(&w)));
        }
        dpos = dpos.min(&dl);
        let corr = if du.lt(&three_halves) { &(&(&nflat * &wl) / &du).sqr() / two } else { zero.clone() };
        vlo = &vlo + &(&(&wl.powi(3) * &i2(cx, &du)) + &corr).lower();
        let mut ex = (&(&nsharp * &wu) / &dl).sqr();
        if du.lt(&three_halves) {
            let a = ex.upper();
            let b = (&(&ex / two) + &(&(&nsharp.powi(4) * &wu) / &(&cx.k(4) * &dl.powi(3)))).upper();
            if !a.is_finite() || !b.is_finite() {
                return refuse("weights: NaN", format!("ex={} alt={}", s(&a), s(&b)));
            }
            ex = a.min(&b);
        }
        vhi = &vhi + &(&(&wu.powi(3) * &i2(cx, &dl)) + &ex).upper();
        xmax = xmax.max(&(&wu / &dl).upper());
        f4 = &f4 + &(&nsharp.sqr() * &(&wu / &dl).powi(4)).upper();
        for m in 0..32i64 {
            let tm = one - &(one - &cx.q(m, 32)).powi(3);
            let tm1 = one - &(one - &cx.q(m + 1, 32)).powi(3);
            let mag = &(&wu * &tm1) / &(&(one - &tm1) + &(&tm1 * &dl));
            f4 = &f4 + &(&(&wu * &(&tm1 - &tm)) * &mag.powi(4)).upper();
        }
        let lmd = cx.logmean(&du, zero);
        parts.push((wl, du, lmd));
    }
    if !vlo.gt(zero) {
        return refuse("V_lo > 0", format!("V_lo={}", s(&vlo)));
    }
    let msc = xmax.min(&(&f4 / &vlo).sqrt()).upper();

    mark("before (4) potential");
    // ---- (4) potential near the saddle (I.12)
    let sigmax = sigma.abs().upper();
    let vs = if emulate_ball { ball_mul(&ball_mul(&t, &nn), &sigma) } else { &(&t * &nn) * &sigma };
    let jp = (&alpha + &cx.hp(&vs)?).abs().upper();
    let vmax = vs.abs().upper();
    let jlo = (&(&alpha * &vs) - &(&vmax.sqr() / &cx.k(24))).lower();

    // ---- (5) local set, central line, disk (I.13)
    let bloc = &tmax.max(&cx.q(11, 10)) + &cx.q(9, 5);
    let rsq = &tmax.sqr() + &(pi2 / &nbox);
    let b2 = bloc.sqr();
    if !rsq.lt(&b2) {
        return refuse("R_sq < B_loc^2", format!("R_sq={} B^2={}", s(&rsq), s(&b2)));
    }
    let rsq_ratio = (&rsq / &b2).upper();
    let outerrate = &(&rsq / &b2).log() / two;
    let nv = &nbox * &vlo;
    let snv = nv.sqrt();
    let ya = (&cx.q(8, 5) / &xmax).max(&(&cx.q(4001, 1000) / &snv)).upper();
    let ya_check = &ya * &snv;
    if !ya_check.gt(&cx.k(4)) {
        return refuse("y_A sqrt(n_box V_lo) > 4", format!("{}", s(&ya_check)));
    }
    let sa = (&sigmax.sqr() + &ya.sqr()).sqrt().upper();
    let rloc = &(&bloc * &nhi) * &sa;
    if !rloc.lt(&cx.k(5)) {
        return refuse("r_loc < 5", format!("r_loc={}", s(&rloc)));
    }
    let hcurv = cx.hcur(&rloc)?;
    let ploc = (&jp + &(&(&(&hcurv * &tmax) * &sigmax) * &nhi)).upper();
    let gloc = (&cx.lr(&(&msc * &ya).sqr()) - &(&(&hcurv * &b2) / &nv)).lower();
    if !gloc.gt(zero) {
        return refuse("g_loc > 0", format!("g_loc={}", s(&gloc)));
    }

    // ---- (6) reference phase (I.15), m_std (I.16), e_loc (J.1)
    let tnc = if emulate_ball { ball_mul(&ball_mul(&t, &nn), &c).abs() } else { (&(&t * &nn) * &c).abs() };
    let rbar = (&tnc + &(&(pi * &c) / &nbox)).upper();
    let href = cx.hcur(&rbar)?;
    let phiref = (&(&(pi * &(&c - &sigma).abs()) * &(&jp + &(&tnc * &href)))
        + &(&(&href * &(pi * &c).sqr()) / &(two * &nbox)))
        .upper();
    let mstd = (&msc / &snv).upper();
    let eloc = (&(&hcurv * &sigmax.sqr()) / &(two * &nbox)).upper();

    // ---- (7) angular constants of loss (I.18 end, J.4, J.5)
    let half_over_b2 = one / &(two * &b2);
    let rem = &half_over_b2 - &eloc;
    if !rem.gt(zero) {
        return refuse("1/(2B^2) - e_loc > 0", format!("rem={}", s(&rem)));
    }
    let eta = &rem / two;
    let reme = &rem - &eta;
    let kang = &(&(pi2 * &(&eloc + &eta)).exp() * &(-&(&(&cx.k(80) * pi2) * &reme)).exp())
        / &(one - &(-&(&(&cx.k(40) * pi2) * &reme)).exp());
    let mut wbox = Vec::new();
    for h in 1..=3i64 {
        let inc = &(&cx.k(4 * h * (h + 1)) * pi2) / &(&nbox * &rsq);
        let wb = (-&(&(&nbox / two) * &inc.log1p())).exp();
        wbox.push(wb);
    }

    mark("before (8) the 48");
    // ---- (8) the 48 rectangles: near and peak (I.17, I.18)
    let sv = vlo.sqrt();
    let twelfth = cx.q(1, 12);
    let mut near = zero.clone();
    let mut peak = zero.clone();
    let mexp = -(one / &(two * &mstd.sqr()));
    for i in 0..48i64 {
        let l = cx.q(i, 12);
        let u = cx.q(i + 1, 12);
        let curv = &(&hcurv / &(two * &nbox))
            * &(&(&(&(&tmax * &u) / &sv) + &(pi * &sigmax)).sqr() + &(&(&(pi * &nhi) * &u) / &sv).sqr());
        let var = &(&(&(&jp * pi) * &u) / &snv) + &curv;
        let cubic = &(&mstd * &u.powi(3)) / &cx.k(3);
        let quad = &u.sqr() / &cx.k(4);
        let phase = &(&phiref + &cubic.min(&quad)) + &curv;
        let cs = phase.min(pi).cos();
        // (1 + (m_std l)^2)^(-1/(2 m_std^2)) = exp(-(1/(2 m_std^2)) log1p((m_std l)^2))
        let amp = &(&var.exp() * &(&mexp * &(&mstd * &l).sqr().log1p()).exp()) * &twelfth;
        peak = &peak + &amp;
        if cs.gt(zero) {
            near = &near + &(&(&cs * &(&(-&(&u.sqr() / two)) - &var).exp()) * &twelfth);
        } else {
            near = &near - &(&cs.abs() * &amp);
        }
    }

    mark("before (9) loss");
    // ---- (9) loss (J.3 to J.5)
    let sh = |b: &I| -> I { &(&ploc * b) / &snv };
    let gauss = |b: &I| -> I {
        let shb = sh(b);
        &(&cx.two_pi / &gloc).sqrt() * &(&(&eloc * &b.sqr()) + &(&shb.sqr() / &(two * &gloc))).exp()
    };
    let shpi = sh(pi);
    let slope = &(&cx.k(4) * &gloc) - &shpi;
    if !slope.gt(zero) {
        return refuse("tail0: 4 g_loc > sh(pi)", format!("slope={}", s(&slope)));
    }
    let peakexp = (&(&(&eloc * pi2) + &(&cx.k(4) * &shpi)) - &(&cx.k(8) * &gloc)).exp();
    let mut tail0 = &peakexp / &slope;
    if cell.nlo.gt(zero) {
        let ymax = &(&ya * &vhi.sqrt()) / &cell.nlo;
        let alt = &(&ymax - &cx.k(4)).max(zero) * &peakexp;
        tail0 = tail0.min(&alt);
    }
    let mut loss = tail0.clone();
    for h in 1..=3i64 {
        let bh = &cx.k(2 * h + 1) * pi;
        loss = &loss + &(&wbox[(h - 1) as usize] * &gauss(&bh));
    }
    let glg = &gloc - &(&ploc.sqr() / &(&(two * &eta) * &nv));
    if !glg.gt(zero) {
        return refuse("g_lg > 0", format!("g_lg={}", s(&glg)));
    }
    loss = &loss + &(&kang * &(pi / &(two * &glg)).sqrt());
    let near_loss = &near - &loss;
    if !near_loss.gt(zero) {
        return refuse(
            "near - loss > 0",
            format!("near={} loss={} tail0={}", s(&near), s(&loss), s(&tail0)),
        );
    }

    mark("before (10) m0");
    // ---- (10) m0 and y_F (J.15)
    let ent = &(-&(&rho * &rho.log())) - &(&(one - &rho) * &(one - &rho).log());
    let c1 = &(one + &ent).exp() * &(one + &(&(&(one + &nn.sqr()) * &alpha) * &sigma)).upper();
    let dd = &dph - &dmh;
    let mut lsum = zero.clone();
    for i in 0..32i64 {
        let a = (&dmh + &(&dd * &cx.q(i, 32))).upper();
        let b = (&dmh + &(&dd * &cx.q(i + 1, 32))).upper();
        lsum = &lsum + &(&a.max(&b).log() / &cx.k(32));
    }
    let endpoint = dmh.max(&dph).log().max(zero);
    let c2 = (&(&(one + &ent) + &lsum) + &(&nn.sqr() * &endpoint)).exp();
    let m0 = match least(&[&Some(c1.clone()), &Some(c2.clone())]) {
        Some(m) => m,
        None => return refuse("m0 not finite", format!("c1={} c2={}", s(&c1), s(&c2))),
    };
    let yf = (&cx.q(12, 5) * &m0).max(&(two * &ya)).upper();

    // ---- (11) per-cell data of the polynomial rates (J.6 to J.9)
    let alpha_up = alpha.upper();
    let sqvhi = vhi.sqrt();
    let tail_inputs = TailInputs {
        nbox: nbox.clone(),
        jlo: jlo.clone(),
        alpha_up,
        parts,
        bloc: bloc.clone(),
        rbox: rsq.sqrt(),
        nhi: nhi.clone(),
        sigmax: sigmax.clone(),
        sqvhi: sqvhi.clone(),
        outerrate: outerrate.clone(),
        jp: jp.clone(),
        tmax: tmax.clone(),
        half_over_b2: half_over_b2.clone(),
        wbox: wbox.clone(),
    };
    let tl = Tail::new(cx, &tail_inputs);

    // ---- (12) the weight test (J.11)
    let eps = &(&cx.k(4) * pi2) / &(&nbox * &rsq);
    let one2e = one + &(two * &eps);
    let nhalf = &nbox / two;
    let wtest = &(-&(&nhalf * &(two * &eps).log1p())).exp()
        * &(one + &(&one2e / &(&(&cx.k(4) * &eps) * &(&nhalf - one))));
    if !wtest.lt(one) {
        return refuse("weight test < 1", format!("lhs={}", s(&wtest)));
    }

    mark("before (13) core");
    // ---- (13) core charges (J.12)
    let quarter_b = &bloc / &cx.k(4);
    let rtc = (&(&bloc * &nhi) * &(&sigmax.sqr() + &ya.sqr()).sqrt()).upper();
    let ycore = &ya * &sqvhi;
    let rpc = tl.polyrate(&rtc)?;
    let roc: X = Some(&outerrate + &rpc);
    let outer = match xmul(&xadd(&tl.sc(&roc, true), &xmul(&tl.sc(&roc, false), &quarter_b)), &ycore) {
        Some(x) => x,
        None => return refuse("outer infinite", format!("rate={}", s(&(&outerrate + &rpc)))),
    };
    let trc: X = tl.rtail(&rtc).map(|x| x.upper());
    let trunc = match xmul(&tl.sc(&trc, true), &ycore) {
        Some(x) => x,
        None => return refuse("trunc infinite", format!("r_T core={}", s(&rtc))),
    };

    mark("before (14) bands");
    // ---- (14) bands of the middle range (J.12, J.13)
    let mut middle = zero.clone();
    let mut y = ya.clone();
    let mut nbands = 0usize;
    let mut wins = [0usize; 3];
    let step = cx.q(51, 50);
    while y.lt(&yf) {
        let yh = (&step * &y).min(&yf).upper();
        let (b, win) = tl.band(&y, &yh)?;
        match b {
            Some(bv) => middle = &middle + &bv,
            None => {
                return refuse("band infinite", format!("band [{}, {}]", s(&y), s(&yh)));
            }
        }
        wins[win] += 1;
        nbands += 1;
        y = yh;
    }

    mark("before (15) the final");
    // ---- (15) the final line (J.16)
    let sf = (&sigmax.sqr() + &yf.sqr()).sqrt();
    let lm = (&m0 / &yf).log();
    let rf = &tl.polyrate(&(&(&bloc * &nhi) * &sf))? + &lm;
    let rfa = &tl.polyrate(&(&(&tl.rbox * &nhi) * &sf))? + &lm;
    let yfv = &yf * &sqvhi;
    let quarter_r = &tl.rbox / &cx.k(4);
    let rfa_x: X = Some(rfa.clone());
    let lastall = xmul(&xadd(&tl.sc(&rfa_x, true), &xmul(&tl.sc(&rfa_x, false), &quarter_r)), &yfv);
    let rf_x: X = Some(rf.clone());
    let rfo: X = Some(&rf + &outerrate);
    let lastsplit = xmul(
        &xadd(
            &xadd(&xmul(&tl.sc(&rf_x, true), two), &tl.sc(&rfo, true)),
            &xmul(&tl.sc(&rfo, false), &quarter_b),
        ),
        &yfv,
    );
    let last = match least(&[&lastall, &lastsplit]) {
        Some(x) => x,
        None => return refuse("final line infinite", format!("R_F={} R_F^all={}", s(&rf), s(&rfa))),
    };
    middle = &middle + &last;

    mark("before (16) margin");
    // ---- (16) margin and upper (J.17)
    let (margin, upper) = compose(two, &near, &loss, &middle, &trunc, &outer, &peak);

    Ok(CertOut {
        margin,
        upper,
        near,
        loss,
        tail0,
        middle,
        last,
        trunc,
        outer,
        peak,
        bloc,
        ya: ya.clone(),
        yf,
        nbands,
        wins,
        eta,
        wbox1: wbox[0].clone(),
        kang,
        m0,
        m0c1: c1,
        m0c2: c2,
        vhi,
        msc,
        sigma,
        lgt: (lplus, lminus),
        rate4: tl.rate(&cx.k(4)),
        gates: Gates {
            nbox,
            logit_steps: steps.max(rsteps),
            hp_arg,
            dpos,
            vlo,
            rsq_ratio,
            ya_check: ya_check.lower(),
            rloc: rloc.upper(),
            gloc,
            rbar,
            rem: rem.lower(),
            glg: glg.lower(),
            near_loss: near_loss.lower(),
            wtest: wtest.upper(),
        },
        xmax,
        f4,
        tail_inputs,
    })
}
