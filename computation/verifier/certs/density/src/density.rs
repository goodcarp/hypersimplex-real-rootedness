//! Certificate density-5 (the copy's `density6.py`, transcript `density-5.txt`):
//! the density chain of Part H at the single corner (d, n, c) = (900, 57600, 8).
//!
//! Every gate below is the inequality the copy names, in the order the copy
//! lists it (H.4, H.14, H.10, H.15, H.16, H.17, H.18, H.21; summary in H.1 and
//! the MACHINE paragraphs). Formulas are from the copy's text; the step that
//! states each one is cited at the line that computes it.
//!
//! Every gate carries a key ("d5.<name>") and every intermediate quantity that
//! enters a gate is noted under a key, for the reference check against
//! tests/ref/corner_refs.txt. The bands and the wave sums record the pieces
//! they used, for the exact cover check (cover.rs).

use crate::cover::{check_bands, check_waves, BandRecord, WaveRecord, Q};
use crate::funcs::{g_decay, hcur, maj, Ctx};
use crate::gates::{Log, Refusal};
use ivl::Interval as I;

/// The corner and the cuts U, Y (H.1), as exact integers: stated once, in
/// domain.rs.
pub use crate::domain::{C_MIN, D_MIN, N_MIN, U_CUT, Y_CUT};
use crate::domain;

/// The enclosures that density-tail-5 re-uses (the copy: `density_tail6.py`
/// receives the balls of `density6.py`). Here they are recomputed by this
/// program's own `run`, in the same process.
pub struct DensityBalls {
    pub hj: I,      // H_J = .09
    pub e0: I,      // e0^up = H_J/(2 d_min)
    pub p_lin: I,   // P = .5 + 10 H_J/30
    pub q_quad: I,  // Q = 18 H_J
    pub hcur_loc: I,
    pub var_reserve: I,
    pub phase: I,   // ph^up
    pub m0: I,      // S_0^up
    pub m1: I,      // S_1^up
    pub tail: I,    // S_oth^up
    pub e_in: I,    // E_in = 76
    pub err: I,     // E_1^up
    pub margin: I,  // (H.18.2) with the corner values
    pub bands: Vec<(i64, I, I, I, I)>, // (i, v_lo, rho_band, G(v_lo), gap)
    pub mass_parts: Vec<(String, I, I, I, I)>, // (name, partial h<=9, e_geo, ratio, geometric tail)
    pub band_records: Vec<BandRecord>,
    /// For each band, the two points as evaluated: (v_lo, at which G was
    /// taken; v_hi, from which the radius was built). The closing check
    /// compares them with the band's record.
    pub band_points: Vec<(I, I)>,
    pub wave_records: Vec<WaveRecord>,
    /// The transcript lines of the two cover checks (both PASSED).
    pub cover_lines: Vec<String>,
}

/// The function `mass(p, extra, start)` of H.16 (MACHINE paragraph):
/// sum_{h=start}^{T-1} b_h^p w_h exp((extra + e0) b_h^2) plus the geometric
/// tail b_T^p exp(-e_geo b_T^2 + pi^2/72) / (1 - ratio), with T = 10,
/// e_geo = 1/72 - extra - e0 and ratio = ((2T+3)/(2T+1))^p exp(-8(T+1) pi^2 e_geo)
/// (for T = 10: b_10 = 21 pi, ratio (23/21)^p exp(-88 pi^2 e_geo), as in H.16).
/// w_h is (H.16.1) at n_min for h < 3 and exp(-(b_h^2 - pi^2)/72) for
/// 3 <= h <= 9. The gate 'angular series' certifies e_geo > 0 and ratio < 1.
/// Returns (total, partial sum, e_geo, ratio, tail, the index record).
#[allow(clippy::too_many_arguments)]
pub fn mass(
    cx: &Ctx,
    log: &mut Log,
    key: &str,
    p: i64,
    extra: &I,
    extra_text: &str,
    start: i64,
    e0: &I,
    name: &str,
) -> Result<(I, I, I, I, I, WaveRecord), Refusal> {
    let pi = cx.pi();
    let pi2 = pi.sqr();
    let one = cx.int(1);
    // The first index of the geometric tail (H.16: h >= 10).
    let tail_from: i64 = domain::WAVE_TAIL_FROM;
    // (H.16.1): denominator 4.001^2 * n_min.
    let den161 = &cx.dec("4.001").sqr() * &cx.int(N_MIN);
    let half_n = N_MIN / 2; // 28800, exact
    let rate = extra + e0;
    let mut sum = cx.int(0);
    let mut summed = Vec::new();
    for h in start..tail_from {
        let b = &cx.int(2 * h + 1) * &pi; // b_h = (2h+1) pi
        // b_h^2 - pi^2 = ((2h+1)^2 - 1) pi^2 = 4h(h+1) pi^2 (exact identity;
        // enclosing it this way avoids subtracting two enclosures of pi^2).
        let bsq_m_pisq = &cx.int(4 * h * (h + 1)) * &pi2;
        let w = if h < 3 {
            (&one + &(&bsq_m_pisq / &den161)).powi(-half_n)
        } else {
            (-(&bsq_m_pisq / &cx.int(72))).exp()
        };
        let bp = b.powi(p);
        let term = &(&bp * &w) * &(&rate * &b.sqr()).exp();
        sum = &sum + &term;
        summed.push(h);
    }
    let e_geo = &(&cx.rat(1, 72) - extra) - e0;
    let ratio = &cx.rat(2 * tail_from + 3, 2 * tail_from + 1).powi(p)
        * &(-(&(&cx.int(8 * (tail_from + 1)) * &pi2) * &e_geo)).exp();
    log.gt(
        &format!("{}.egeo", key),
        "angular series",
        &format!("e_geo of {} (1/72 - {} - e0)", name, extra_text),
        &e_geo,
        &cx.int(0),
        "0",
    )?;
    log.lt(
        &format!("{}.ratio", key),
        "angular series",
        &format!("ratio of {} ((23/21)^{} exp(-88 pi^2 e_geo))", name, p),
        &ratio,
        &one,
        "1",
    )?;
    let b_t = &cx.int(2 * tail_from + 1) * &pi;
    let t10 = &b_t.powi(p) * &(&(-(&e_geo * &b_t.sqr())) + &(&pi2 / &cx.int(72))).exp();
    let geo = &t10 / &(&one - &ratio);
    let total = &sum + &geo;
    log.note(&format!("{}.partial", key), &sum);
    log.note(&format!("{}.t10", key), &t10);
    log.note(&format!("{}.geo", key), &geo);
    let rec = WaveRecord { name: name.to_string(), start, summed, tail_from };
    Ok((total, sum, e_geo, ratio, geo, rec))
}

pub fn run(cx: &Ctx, log: &mut Log) -> Result<DensityBalls, Refusal> {
    let pi = cx.pi();
    let one = cx.int(1);
    let two = cx.int(2);

    // Line 6 of the copy's description (H.13 MACHINE): H = .09, K = 900,
    // e = H/(2K) = e0^up.
    let hj = cx.dec(domain::H_J);
    let e0 = &hj / &cx.int(2 * D_MIN);
    log.note("d5.H_J", &hj);
    log.note("d5.e0", &e0);

    // 'local curvature' (H.4 MACHINE): hcur(6 sqrt5 / 30) < .09; the radius is
    // 6 sqrt(1+U^2)/sqrt(d_min).
    let rho_loc = &(&cx.int(6) * &cx.int(1 + U_CUT * U_CUT).sqrt()) / &cx.int(D_MIN).sqrt();
    log.note("d5.rho_loc", &rho_loc);
    let hc = hcur(cx, log, &rho_loc, "d5.rho_loc", "6 sqrt(5)/30")?;
    log.lt("d5.hcur", "local curvature", "hcur(6 sqrt(5)/30)", &hc, &hj, ".09")?;

    // 'linear square' (H.14 MACHINE): P = .5 + 10 H_J/30, Q = 18 H_J;
    // P < .531 and P^2/.024 + Q < 14.
    let p_lin = &cx.dec(".5") + &(&(&cx.int(10) * &hj) / &cx.int(30));
    let q_quad = &cx.int(18) * &hj;
    log.note("d5.Q", &q_quad);
    log.lt("d5.P", "linear square", "P = .5 + 10(.09)/30", &p_lin, &cx.dec(".531"), ".531")?;
    let pq = &(&p_lin.sqr() / &cx.dec(".024")) + &q_quad;
    log.lt("d5.PQ", "linear square", "P^2/.024 + Q", &pq, &cx.int(14), "14")?;

    // 'variance reserved' (H.10 MACHINE): 8 (3/8 - 4(.512)/30)^2 > .501.
    let kappa = &cx.rat(3, 8) - &(&(&cx.int(4) * &cx.dec(".512")) / &cx.int(30));
    log.note("d5.kappa", &kappa);
    let var_reserve = &cx.int(C_MIN) * &kappa.sqr();
    log.gt("d5.var_reserve", "variance reserved", "8 (3/8 - 4(.512)/30)^2", &var_reserve, &cx.dec(".501"), ".501")?;

    // phase (H.15 MACHINE): ph^up = pi (.25 + .5 * 2 H_J * 4/30) + H_J pi^2/900.
    let corr = &(&(&(&cx.dec(".5") * &two) * &hj) * &cx.int(4)) / &cx.int(30);
    log.note("d5.phase_corr", &corr);
    let phase = &(&pi * &(&cx.dec(".25") + &corr)) + &(&(&hj * &pi.sqr()) / &cx.int(D_MIN));

    // Wave sums (H.16 MACHINE): M0 = mass(0,.006,0), M1 = mass(1,.006,0),
    // tail = mass(0,0,1).
    let x006 = cx.dec(".006");
    let zero = cx.int(0);
    let (m0, m0_part, m0_geo_e, m0_ratio, m0_geo, w0) = mass(cx, log, "d5.S0", 0, &x006, ".006", 0, &e0, "S_0 (M0)")?;
    let (m1, m1_part, m1_geo_e, m1_ratio, m1_geo, w1) = mass(cx, log, "d5.S1", 1, &x006, ".006", 0, &e0, "S_1 (M1)")?;
    let (tail, t_part, t_geo_e, t_ratio, t_geo, w2) = mass(cx, log, "d5.Soth", 0, &zero, "0", 1, &e0, "S_oth (other)")?;

    // E_in (H.17 MACHINE): decay = 900/10 - 14 = 76.
    let e_in = &(&cx.int(D_MIN) / &cx.int(10)) - &cx.int(14);
    log.note("d5.E_in", &e_in);
    // E_1^up (H.17.1): sqrt2 [P S1 sqrt(pi/E_in)/2 + Q S0/(2 E_in)].
    let sqrt2 = two.sqrt();
    let err = &sqrt2
        * &(&(&(&(&p_lin * &m1) * &(&pi / &e_in).sqrt()) / &two) + &(&(&q_quad * &m0) / &(&two * &e_in)));
    // margin (H.18.2): sqrt(pi/(2e)) [cos(ph) exp(-e0 pi^2) - S_oth] - E_1.
    let lmin = (&pi / &(&two * &cx.e())).sqrt();
    let cos_ph = phase.cos();
    let damp = (-(&e0 * &pi.sqr())).exp();
    let bracket = &(&cos_ph * &damp) - &tail;
    log.note("d5.Lmin", &lmin);
    log.note("d5.cos_phase", &cos_ph);
    log.note("d5.exp_m_e0pi2", &damp);
    log.note("d5.bracket", &bracket);
    let margin = &(&lmin * &bracket) - &err;

    // 'positive contour' (H.16-H.18 MACHINE): six conjuncts in the copy's order.
    log.lt("d5.S0", "positive contour", "S_0^up (M0)", &m0, &cx.dec("1.237768"), "1.237768")?;
    log.lt("d5.S1", "positive contour", "S_1^up (M1)", &m1, &cx.dec("5.381968"), "5.381968")?;
    log.lt("d5.Soth", "positive contour", "S_oth^up (other)", &tail, &cx.dec(".087358"), ".087358")?;
    log.lt("d5.E1", "positive contour", "E_1^up (local error)", &err, &cx.dec(".42875"), ".42875")?;
    log.lt("d5.phase", "positive contour", "ph^up (phase)", &phase, &cx.dec(".82409"), ".82409")?;
    log.gt("d5.margin", "positive contour", "margin before remote terms", &margin, &cx.dec(".02093"), ".02093")?;

    // 'intermediate high' (H.21 MACHINE): for i = 4..11, v_lo = i/2,
    // rho_band = 4.001 sqrt(1 + (v_lo + .5)^2)/30, and
    // G(v_lo) - (rho_band/2 + jabs(rho_band) + .068) > .005.
    // Band i is [i/2, (i+1)/2]. Each band records the rationals it was built
    // from; the cover of [U, Y] is checked from these records below.
    let mut bands = Vec::new();
    let mut band_records = Vec::new();
    let mut band_points = Vec::new();
    for i in (2 * U_CUT)..(2 * Y_CUT) {
        let lo: Q = (i, 2);
        let hi: Q = (i + 1, 2);
        let g_at = lo; // G at the band's lower end (H.21)
        let rho_at = hi; // the radius at its upper end (H.21)
        let v_lo = cx.rat(g_at.0, g_at.1);
        let v_hi = cx.rat(rho_at.0, rho_at.1);
        log.note(&format!("d5.band{}.v_lo", i), &v_lo);
        log.note(&format!("d5.band{}.v_hi", i), &v_hi);
        let rho_band = &(&cx.dec("4.001") * &(&one + &v_hi.sqr()).sqrt()) / &cx.int(D_MIN).sqrt();
        let g = g_decay(cx, &v_lo);
        log.note(&format!("d5.band{}.G", i), &g);
        let label = format!("rho_band at v_lo = {}/2", i);
        let mj = maj(cx, log, &rho_band, &format!("d5.band{}.rho", i), &label)?;
        log.note(&format!("d5.band{}.maj", i), &mj);
        let gap = &g - &mj;
        log.gt(
            &format!("d5.band{}.gap", i),
            "intermediate high",
            &format!("band gap G({}/2) - maj(rho_band)", i),
            &gap,
            &cx.dec(".005"),
            ".005",
        )?;
        band_records.push(BandRecord { i, lo, hi, g_at, rho_at });
        band_points.push((v_lo.clone(), v_hi.clone()));
        bands.push((i, v_lo, rho_band, g, gap));
    }

    // The two cover checks (exact rational arithmetic), before any output.
    let mut cover_lines = Vec::new();
    match check_bands(&band_records, (U_CUT, 1), (Y_CUT, 1)) {
        Ok(l) => cover_lines.push(l),
        Err(e) => return Err(Refusal::other(&log.certificate, "band cover", &e)),
    }
    let wave_records = vec![w0, w1, w2];
    match check_waves(&wave_records) {
        Ok(l) => cover_lines.push(l),
        Err(e) => return Err(Refusal::other(&log.certificate, "wave index cover", &e)),
    }

    let mass_parts = vec![
        ("S_0 (M0)".to_string(), m0_part, m0_geo_e, m0_ratio, m0_geo),
        ("S_1 (M1)".to_string(), m1_part, m1_geo_e, m1_ratio, m1_geo),
        ("S_oth (other)".to_string(), t_part, t_geo_e, t_ratio, t_geo),
    ];

    Ok(DensityBalls {
        hj,
        e0,
        p_lin,
        q_quad,
        hcur_loc: hc,
        var_reserve,
        phase,
        m0,
        m1,
        tail,
        e_in,
        err,
        margin,
        bands,
        mass_parts,
        band_records,
        band_points,
        wave_records,
        cover_lines,
    })
}
