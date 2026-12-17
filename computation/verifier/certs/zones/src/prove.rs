//! The lower bound (G.1.1) for the normalized signed sum M_s on one closed
//! slab c in [c0,c1], k in [k0,k1], w-hat in [wl,wh], one orientation.
//! Written from the copy's Part G, steps G.5 to G.19 (MACHINE paragraphs),
//! in the program order of the G.19 MACHINE summary:
//!   (1) domain check, W_zone, w_lo, w_hi, h_max, I_s, X_s, G_bern, P_s,
//!       L_act, T_diff, ord_cut (G.5, G.6)
//!   (2) 2 L_act/(ord_cut+2) < 1, tail (G.11.1)
//!   (3) concavity test on eight segments (G.8)
//!   (4) E_run over ord = 1..ord_cut (G.9 to G.11)
//!   (5) s_step and the phase s_step/2 (G.12)
//!   (6) L_w, V_ang, A_ang (G.13)
//!   (7) margin = 1 - ph^2/2 - E_diff - (1+E_diff) A_ang
//!   (8) outer_s with its guards (G.14)
//!   (9) high (G.18)
//!  (10) margin - (outer_s + high)
//! "Refuse" returns Verdict::Refuse (the caller bisects); "stop" returns
//! Err (the whole run ends with an error).
//!
//! With a trace vector, `prove` records every intermediate quantity by name
//! (the `leaf` command prints them; tests/prove_ref.rs compares them with
//! 64-digit reference values). Tracing changes no arithmetic.

use crate::num::*;

pub use crate::num::Rat;

/// One traced quantity: an interval, or an integer (h_max, ord_cut).
#[derive(Clone)]
pub enum TraceVal {
    Iv(Iv),
    Int(i64),
}

/// The trace of one call: (name, value) in program order.
pub type Trace = Vec<(String, TraceVal)>;

/// h_max of G.5: 3 if k0 < 250; 4 if k0 < 400 and c0 < 9; 6 otherwise.
pub fn hmax_rule(k0: i64, c0: Rat) -> i64 {
    let c0_lt_9 = lt_rat(c0, (9, 1));
    if k0 < 250 {
        3
    } else if k0 < 400 && c0_lt_9 {
        4
    } else {
        6
    }
}

/// r_rad of G.17 and G.18, as used for the slab: 11/25 when c0 < 9, else
/// 3/10.
pub fn rrad_rule(c0: Rat) -> Rat {
    if lt_rat(c0, (9, 1)) {
        (11, 25)
    } else {
        (3, 10)
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Slab {
    pub c0: Rat,
    pub c1: Rat,
    pub k0: i64,
    pub k1: i64,
    pub wl: Rat,
    pub wh: Rat,
    pub rev: bool,
}

pub enum Verdict {
    /// The certified lower bound (the whole ball; its lower endpoint is > 0).
    Accept(Iv, LeafGates),
    /// Not certified on this slab; the reason, with the numbers.
    Refuse(String),
}

/// Gate values of one accepted leaf (each next to its threshold in the
/// transcript).
#[derive(Clone)]
pub struct LeafGates {
    pub ps: Iv,    // P_s, must be < 1
    pub q2: Iv,    // 2 L_act/(ord_cut+2), must be < 1
    pub conc: Iv,  // largest of the eight concavity values, must be < 0
    pub erun: Iv,  // E_run, refusal if > 1
    pub ediff: Iv, // E_diff
    pub lact: Iv,  // L_act
    pub sstep: Iv, // s_step
    pub aang: Iv,  // A_ang
    pub outer: Iv, // outer_s
    pub high: Iv,  // high
    pub ord_cut: i64,
}

/// Extremes of the stopping guards over every call (accepted or not).
#[derive(Default)]
pub struct StopGates {
    pub xs: Option<Iv>,       // max X_s (stop unless < 3)
    pub rem_conc: Option<Iv>, // max kappa^2/36 in the concavity test (stop unless < 1)
    pub rem_norm: Option<Iv>, // max kappa^2/36 in norm2 (stop unless < 1)
    pub ombar: Option<Iv>,    // max omega-bar in norm2 (stop unless < 1)
    pub kout: Option<Iv>,     // min kappa_out (stop unless > 0)
    pub islack: Option<i64>,  // min floor(3k0/4) - 2(2h_max+1) (stop unless > 0)
}

pub fn le_rat(a: Rat, b: Rat) -> bool {
    (a.0 as i128) * (b.1 as i128) <= (b.0 as i128) * (a.1 as i128)
}

pub fn lt_rat(a: Rat, b: Rat) -> bool {
    (a.0 as i128) * (b.1 as i128) < (b.0 as i128) * (a.1 as i128)
}

/// One traced interval (only when tracing).
fn tr(t: &mut Option<&mut Trace>, name: &str, x: &Iv) {
    if let Some(v) = t.as_mut() {
        v.push((name.to_string(), TraceVal::Iv(x.clone())));
    }
}

/// One traced integer (only when tracing).
fn tri(t: &mut Option<&mut Trace>, name: &str, x: i64) {
    if let Some(v) = t.as_mut() {
        v.push((name.to_string(), TraceVal::Int(x)));
    }
}

/// A trace as the lines the `leaf` command prints: name, then the interval
/// with 22 digits, outward.
pub fn trace_lines(t: &Trace) -> Vec<String> {
    t.iter()
        .map(|(n, v)| match v {
            TraceVal::Iv(x) => format!("{:<34} {}", n, iv_str(x, 22)),
            TraceVal::Int(i) => format!("{:<34} {}", n, i),
        })
        .collect()
}

/// Data shared by `norm2` calls on one slab.
pub struct NormData<'a> {
    pub cx: Ctx,
    pub wmid: &'a Iv,
    pub half_width: &'a Iv,
    pub is: &'a Iv,
    pub acurv: &'a Iv,
    pub inv_nsg: &'a Iv,
}

/// G.9 MACHINE (`norm2`): with omega-bar = wr + wd, return
/// N_s / (1 - omega-bar)^2, N_s by (G.9.2) with dev by (G.9.1) and 1/n
/// replaced by 1/n_sg. Stops unless omega-bar < 1 and kappa^2/36 < 1.
pub fn norm2(d: &NormData, wr: &Iv, wd: &Iv, sg: &mut StopGates) -> Result<Iv, String> {
    let cx = d.cx;
    let one = cx.i(1);
    let two = cx.i(2);
    let four = cx.i(4);
    let ombar = wr + wd;
    keep_max(&mut sg.ombar, &ombar);
    if !ombar.lt(&one) {
        return Err(format!("norm2: omega-bar < 1 not certain: {}", iv_str(&ombar, 20)));
    }
    let om = &one - &ombar;
    // dev = ((w_hi - w_lo)/2 + I_s + w_mid * omega-bar) / (1 - omega-bar)
    let dev = &(&(d.half_width + d.is) + &(d.wmid * &ombar)) / &om;
    // |1 - a w_mid + w_mid^2/4|
    let quad = (&(&one - &(d.acurv * d.wmid)) + &(&d.wmid.sqr() / &four)).abs();
    // dev (|a - w_mid/2| + dev/4)
    let var = &dev * &(&(d.acurv - &(d.wmid / &two)).abs() + &(&dev / &four));
    let (rm, e) = rem(&(d.wmid + &dev), cx)?;
    keep_max(&mut sg.rem_norm, &e);
    let ns = &(&(&quad + d.inv_nsg) + &var) + &rm;
    Ok(&ns / &om.sqr())
}

pub fn prove(
    s: &Slab,
    cx: Ctx,
    sg: &mut StopGates,
    mut t: Option<&mut Trace>,
) -> Result<Verdict, String> {
    // ---- (1) domain check (exact integer arithmetic) ----
    for den in [s.c0.1, s.c1.1, s.wl.1, s.wh.1] {
        if den <= 0 {
            return Err(format!("domain: nonpositive denominator in {:?}", s));
        }
    }
    if !(le_rat((6, 1), s.c0) && le_rat(s.c0, s.c1) && le_rat(s.c1, (22, 1))) {
        return Err(format!("domain: need 6 <= c0 <= c1 <= 22, got {:?}", s));
    }
    if !(129 <= s.k0 && s.k0 <= s.k1 && s.k1 <= 19800) {
        return Err(format!("domain: need 129 <= k0 <= k1 <= 19800, got {:?}", s));
    }
    if !(le_rat((0, 1), s.wl) && le_rat(s.wl, s.wh) && le_rat(s.wh, (1, 1))) {
        return Err(format!("domain: need 0 <= wl <= wh <= 1, got {:?}", s));
    }

    let one = cx.i(1);
    let zero = cx.i(0);
    let two = cx.i(2);
    let four = cx.i(4);
    let pi = cx.pi();
    let c0 = cx.r(s.c0.0, s.c0.1);
    let c1 = cx.r(s.c1.0, s.c1.1);
    let k1 = cx.i(s.k1);

    // W_zone(k0, c1) = 2 asinh sqrt(c1/k0); c1/k0 enters as one exact rational.
    let wz = wzone(s.c1, s.k0, cx);
    let wlo = &cx.r(s.wl.0, s.wl.1) * &wz;
    let whi = &cx.r(s.wh.0, s.wh.1) * &wz;
    tr(&mut t, "W_zone(k0,c1)", &wz);
    tr(&mut t, "w_lo", &wlo);
    tr(&mut t, "w_hi", &whi);

    // h_max (G.5)
    let hmax: i64 = hmax_rule(s.k0, s.c0);
    tri(&mut t, "h_max", hmax);
    // I_s = (2 h_max + 1) pi / k0
    let is = &(&cx.i(2 * hmax + 1) * &pi) / &cx.i(s.k0);
    let is2 = is.sqr();
    let xs = (&whi.sqr() + &is2).sqrt();
    tr(&mut t, "I_s", &is);
    tr(&mut t, "X_s", &xs);
    keep_max(&mut sg.xs, &xs);
    if !xs.lt(&cx.i(3)) {
        return Err(format!("X_s < 3 not certain: X_s = {} on {:?}", iv_str(&xs, 20), s));
    }
    // eps_X = X^2/36, G_bern = (1 + 3 eps)/(6 (1 - eps)^3)
    let ex = &xs.sqr() / &cx.i(36);
    let gb = &(&one + &(&cx.i(3) * &ex)) / &(&cx.i(6) * &(&one - &ex).powi(3));
    tr(&mut t, "G_bern", &gb);
    let eta_min = if s.rev { &c0 - &one } else { one.clone() };
    let bw = bern(&whi, cx)?;
    tr(&mut t, "bern(w_hi)", &bw);
    // P_s = exp(-c0 bern(w_hi) - eta_min w_lo + 1/k0 + c1 G I^2 / 2)
    let arg = &(&(&(-(&c0 * &bw)) - &(&eta_min * &wlo)) + &cx.r(1, s.k0))
        + &(&(&(&c1 * &gb) * &is2) / &two);
    let ps = arg.exp();
    tr(&mut t, "P_s", &ps);
    if !(ps.gt(&zero) && ps.lt(&one)) {
        return Ok(Verdict::Refuse(format!("0 < P_s < 1 not certain: P_s = {}", iv_str(&ps, 20))));
    }
    // the ball P/(1-P), reused in G.12; L_act = (c1 k1) * (P/(1-P))
    let pp = &ps / &(&one - &ps);
    let lact = &cx.r(s.c1.0 * s.k1, s.c1.1) * &pp;
    let tdiff = cx.r(s.k0 * s.c1.1, s.c1.0); // k0 / c1
    tr(&mut t, "L_act", &lact);
    tr(&mut t, "T_diff", &tdiff);
    // ord_cut = min(floor(k0/4), ceil(upper(5 L_act + 10)))
    let five_l = &(&cx.i(5) * &lact) + &cx.i(10);
    let qk = s.k0 / 4;
    let ord_cut = match ceil_upper(&five_l) {
        Some(v) if v < qk => v,
        Some(_) => qk,
        None => return Ok(Verdict::Refuse(format!("ord_cut undefined: 5L+10 = {}", iv_str(&five_l, 20)))),
    };
    if ord_cut < 1 {
        return Err(format!("ord_cut = {} < 1 on {:?}", ord_cut, s));
    }
    tri(&mut t, "ord_cut", ord_cut);

    // ---- (2) tail (G.11.1) ----
    let two_l = &two * &lact;
    let q2 = &two_l / &cx.i(ord_cut + 2);
    if !q2.lt(&one) {
        return Ok(Verdict::Refuse(format!(
            "2 L_act/(ord_cut+2) < 1 not certain: {}",
            iv_str(&q2, 20)
        )));
    }
    let tail = &(&two_l.powi(ord_cut + 1) / &cx.fac((ord_cut + 1) as u64)) / &(&one - &q2);
    tr(&mut t, "tail", &tail);

    // ---- (3) concavity test (G.8) ----
    // iota_c = union of 1/c1 and 1/c0; a_curv = 1 - 2 iota (fwd), 2 iota - 1 (rev)
    let iota = cx.r(s.c1.1, s.c1.0).hull(&cx.r(s.c0.1, s.c0.0));
    let acurv = if s.rev { &(&two * &iota) - &one } else { &one - &(&two * &iota) };
    let inv_nsg = cx.r(s.c0.1, s.c0.0 * s.k0); // 1/(c0 k0)
    let mut conc_max: Option<Iv> = None;
    for i in 0..8i64 {
        let one_m_oa = cx.r(32 - i, 32);
        let one_m_ob = cx.r(31 - i, 32);
        let za = &wlo / &one_m_oa;
        let zb = &whi / &one_m_ob;
        let zi = &is / &one_m_ob;
        let zm = &(&za + &zb) / &two;
        let rho = &(&(&zb - &za) / &two) + &zi;
        let quad = &(&one - &(&acurv * &zm)) + &(&zm.sqr() / &four);
        let var = &rho * &(&(&acurv - &(&zm / &two)).abs() + &(&rho / &four));
        let (rm, e) = rem(&(&zm + &rho), cx)?;
        keep_max(&mut sg.rem_conc, &e);
        let val = &(&(&(-quad) + &inv_nsg) + &var) + &rm;
        tr(&mut t, &format!("concavity segment {}", i), &val);
        keep_max(&mut conc_max, &val);
        if !val.lt(&zero) {
            return Ok(Verdict::Refuse(format!(
                "concavity: segment {} value not certainly negative: {}",
                i,
                iv_str(&val, 20)
            )));
        }
    }
    let conc_max = conc_max.unwrap_or_else(|| zero.clone());
    tr(&mut t, "concavity max", &conc_max);

    // ---- (4) E_run over ord = 1..ord_cut (G.9 to G.11) ----
    let wmid = &(&wlo + &whi) / &two;
    let half_width = &(&whi - &wlo) / &two;
    let nd = NormData { cx, wmid: &wmid, half_width: &half_width, is: &is, acurv: &acurv, inv_nsg: &inv_nsg };
    let r_cau = cx.r(s.k0, 7); // R_Cau = k0/7
    let wd_disk = cx.r(1, 7); // R_Cau/k0
    let l_over_r = &lact / &r_cau;
    let oc = ord_cut as usize;
    // integer powers (L/R)^j, j = 0..ord_cut-2, of the one ball L/R
    let mut pw: Vec<Iv> = Vec::with_capacity(oc + 1);
    for j in 0..oc.max(2) - 1 {
        pw.push(l_over_r.powi(j as i64));
    }
    let mut erun = zero.clone();
    let mut ib: Vec<Iv> = Vec::with_capacity(oc + 1);
    let mut co: Vec<Iv> = Vec::with_capacity(oc + 1);
    for ord in 1..=oc {
        let ordi = cx.i(ord as i64);
        let wr = cx.r(ord as i64, s.k0);
        let cdisk = norm2(&nd, &wr, &wd_disk, sg)?;
        let creal = norm2(&nd, &wr, &zero, sg)?;
        let bound = if ord == 1 {
            // C_real L_act / (2 T_diff)
            &(&creal * &lact) / &(&two * &tdiff)
        } else {
            // B_1 = ((C_real * ord)/T_diff) * L_act, upper endpoint
            ib.clear();
            ib.push(zero.clone()); // index 0 unused
            let b1 = &(&(&creal * &ordi) / &tdiff) * &lact;
            ib.push(b1.upper());
            // i B_i = ((((C_disk L) L)/T_diff) (L/R)^(i-2)) / (i-1), upper endpoint
            let base = &(&(&cdisk * &lact) * &lact) / &tdiff;
            for i in 2..=ord {
                let ibi = &(&base * &pw[i - 2]) / &cx.i((i - 1) as i64);
                ib.push(ibi.upper());
            }
            if t.is_some() && (ord <= 3 || ord == oc) {
                tr(&mut t, &format!("B_1 ball (ord {})", ord), &b1);
                tr(&mut t, &format!("2 B_2 upper (ord {})", ord), &ib[2]);
            }
            // co_0 = 1, r co_r = sum_{i=1..r} (i B_i) co_{r-i}
            co.clear();
            co.push(one.clone());
            for r in 1..=ord {
                let mut acc = &ib[1] * &co[r - 1];
                for i in 2..=r {
                    acc = &acc + &(&ib[i] * &co[r - i]);
                }
                co.push(&acc / &cx.i(r as i64));
            }
            co[ord].clone()
        };
        let cap = &two_l.powi(ord as i64) / &cx.fac(ord as u64);
        let charge = bound.min(&cap);
        if t.is_some() && (ord <= 8 || ord == oc) {
            tr(&mut t, &format!("C_real (ord {})", ord), &creal);
            tr(&mut t, &format!("C_disk (ord {})", ord), &cdisk);
            tr(&mut t, &format!("charge (ord {}) = min(bound,cap)", ord), &charge);
        }
        erun = &erun + &charge;
        if erun.gt(&one) {
            return Ok(Verdict::Refuse(format!("E_run > 1 at ord {}: {}", ord, iv_str(&erun, 20))));
        }
    }
    let ediff = &erun + &tail;
    tr(&mut t, "E_run", &erun);
    tr(&mut t, "E_diff = E_run + tail", &ediff);

    // ---- (5) s_step and the phase (G.12) ----
    // s_step = ((((2 pi) c1) c1) (P/(1-P))) (1/2 + G X)
    let half = cx.r(1, 2);
    let sstep = &(&(&(&(&two * &pi) * &c1) * &c1) * &pp) * &(&half + &(&gb * &xs));
    let ph = &sstep / &two;
    tr(&mut t, "s_step", &sstep);
    tr(&mut t, "ph = s_step/2", &ph);

    // ---- (6) L_w, V_ang, A_ang (G.13) ----
    let nsg = cx.r(s.c0.0 * s.k0, s.c0.1); // n_sg = c0 k0
    let pi2 = pi.sqr();
    let sh = (&whi / &two).sinh();
    let lw = four.min(&(&(&(&four * &k1) * &sh.sqr()) / &c0));
    let pi2_over_n = &pi2 / &nsg;
    let vang = &lw + &pi2_over_n;
    let half_nsg = &nsg / &two;
    let four_pi2 = &four * &pi2;
    let mut aang = zero.clone();
    for h in 1..=hmax {
        let kap = &one - &(&(&(&cx.i(h + 1) * &pi) / &cx.i(s.k0)).sqr() / &cx.i(6));
        let num = &(&four_pi2 * &cx.i(h * (h + 1))) * &kap.sqr();
        let lg = (&num / &(&nsg * &vang)).log1p();
        let term = (&(&cx.i(h) * &sstep) - &(&half_nsg * &lg)).exp();
        aang = &aang + &term;
    }
    tr(&mut t, "L_w", &lw);
    tr(&mut t, "V_ang", &vang);
    tr(&mut t, "A_ang", &aang);

    // ---- (7) margin ----
    // ((1 - (ph ph)/2) - (E_run + tail)) - ((1 + E_run) + tail) A_ang
    let m1 = &(&one - &(&(&ph * &ph) / &two)) - &(&erun + &tail);
    let margin = &m1 - &(&(&(&one + &erun) + &tail) * &aang);
    tr(&mut t, "1 - ph^2/2 - E_diff", &m1);

    // ---- (8) outer_s (G.14) with its guards ----
    let hp = hmax + 1;
    let ell0 = cx.r(3 * s.k0, 4);
    let vout = &(&lw * &(&whi / &cx.i(3)).exp()) + &pi2_over_n;
    let kout = &one - &(&(&(&cx.i(hp + 1) * &pi) / &ell0).sqr() / &cx.i(6));
    keep_min(&mut sg.kout, &kout);
    tr(&mut t, "kappa_out", &kout);
    let slack = (3 * s.k0) / 4 - 2 * (2 * hmax + 1);
    sg.islack = Some(sg.islack.map_or(slack, |v| v.min(slack)));
    if !kout.gt(&zero) {
        return Err(format!("kappa_out > 0 not certain: {} on {:?}", iv_str(&kout, 20), s));
    }
    if slack <= 0 {
        return Err(format!("guard 2(2h_max+1) < floor(3k0/4) fails on {:?}", s));
    }
    let numo = &(&four_pi2 * &cx.i(hp * (hp + 1))) * &kout.sqr();
    let lgo = (&numo / &(&nsg * &vout)).log1p();
    let outer = &k1 * &(&two_l - &(&half_nsg * &lgo)).exp();
    tr(&mut t, "outer_s", &outer);

    // ---- (9) high (G.18) ----
    let rrad = rrad_rule(s.c0);
    let rr = cx.r(rrad.0, rrad.1);
    let qhi = s.k0 / 4 + 1;
    let high = &(&(&cx.r(s.k1, 2) * &rr.powi(qhi)) / &(&one - &rr)) * &lact.exp();
    tr(&mut t, "high", &high);

    // ---- (10) ----
    let omis = &outer + &high;
    let result = &margin - &omis;
    tr(&mut t, "omission charges outer_s + high", &omis);
    tr(&mut t, "margin before omission charges", &margin);
    tr(&mut t, "result = margin - (outer + high)", &result);

    if result.gt(&zero) {
        Ok(Verdict::Accept(
            result,
            LeafGates {
                ps,
                q2,
                conc: conc_max,
                erun,
                ediff,
                lact,
                sstep,
                aang,
                outer,
                high,
                ord_cut,
            },
        ))
    } else {
        Ok(Verdict::Refuse(format!("margin not certainly positive: {}", iv_str(&result, 20))))
    }
}
