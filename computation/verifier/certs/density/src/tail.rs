//! Certificate density-tail-5 (the copy's `density_tail6.py`, transcript
//! `density-tail-5.txt`): the remote charges and the final bounds, at the
//! corner (d, n, c) = (900, 57600, 8). The gates are taken in the order of the
//! copy's line numbers 12 to 35 (H.19 to H.23, H.3, H.5, H.10, H.12), and use
//! the enclosures of density-5 recomputed in the same process.
//!
//! Every gate carries a key ("t5.<name>") and the intermediate quantities are
//! noted, for the reference check against tests/ref/corner_refs.txt.

use crate::density::{DensityBalls, C_MIN, D_MIN, N_MIN, U_CUT, Y_CUT};
use crate::funcs::{ent, g_decay, maj, Ctx};
use crate::gates::{Log, Refusal};
use ivl::Interval as I;

pub struct TailBalls {
    pub rho_loc: I,
    pub rho_y: I,
    pub floor: I,
    pub rate_t: I,
    pub rate_e: I,
    pub rate_f: I,
    pub mfac_over_c: I,
    pub g1: I,
    pub g2: I,
    pub e_out: I,
    pub cost: I,
    pub remote: I,
    pub m_upper: I,
    pub qt8: I,
    pub residual: I,
    pub ugprime: I,
    pub tail_const: I,
    pub centre: I,
    pub lower_final: I,
    pub prefactor: I,
}

pub fn run(cx: &Ctx, log: &mut Log, db: &DensityBalls) -> Result<TailBalls, Refusal> {
    let pi = cx.pi();
    let one = cx.int(1);
    let two = cx.int(2);
    let sqrt2 = two.sqrt();
    let sqrt_d = cx.int(D_MIN).sqrt(); // 30, exact

    // line 10: z = 6 sqrt(1 + U^2)/sqrt(K), U = 2, K = 900 (rho_loc).
    let rho_loc = &(&cx.int(6) * &cx.int(1 + U_CUT * U_CUT).sqrt()) / &sqrt_d;
    log.note("t5.rho_loc", &rho_loc);

    // line 12 'real Todd floor' (H.19): .068 >= 2/sqrt(900) + 16/(24*900).
    let floor = &(&two / &sqrt_d) + &(&cx.int(16) / &cx.int(24 * D_MIN));
    // The copy's relation is >=; the strict comparison certified here implies it.
    log.lt("t5.floor", "real Todd floor", "2/sqrt(900) + 16/(24*900)", &floor, &cx.dec(".068"), ".068")?;

    // line 13 'Taylor discard' (H.20): maj(1) + (1 - 1/57600) log(rho_loc) < -.19468.
    let maj1 = maj(cx, log, &one, "t5.r1", "1")?;
    log.note("t5.maj1", &maj1);
    let log_rho = rho_loc.log();
    log.note("t5.log_rho_loc", &log_rho);
    let rate_t = &maj1 + &(&(&one - &cx.rat(1, N_MIN)) * &log_rho);
    log.lt("t5.rate_T", "Taylor discard", "rate_T = maj(1) + (1-1/57600) log(6 sqrt5/30)", &rate_t, &cx.dec("-.19468"), "-.19468")?;

    // line 14 'outer poles' (H.20): maj(rho_loc) + log(4.001/6) < -.10526.
    let maj_loc = maj(cx, log, &rho_loc, "t5.rho_loc", "6 sqrt(5)/30")?;
    log.note("t5.maj_loc", &maj_loc);
    let l46 = (&cx.dec("4.001") / &cx.int(6)).log();
    log.note("t5.log_4001_6", &l46);
    let rate_e = &maj_loc + &l46;
    log.lt("t5.rate_E", "outer poles", "rate_E = maj(6 sqrt5/30) + log(4.001/6)", &rate_e, &cx.dec("-.10526"), "-.10526")?;

    // line 15 'reciprocal tail' (H.22): maj(4.001 sqrt(1+36)/30) + log(2.51/6) < -.1.
    let rho_y = &(&cx.dec("4.001") * &cx.int(1 + Y_CUT * Y_CUT).sqrt()) / &sqrt_d;
    log.note("t5.rho_Y", &rho_y);
    let maj_y = maj(cx, log, &rho_y, "t5.rho_Y", "4.001 sqrt(37)/30")?;
    log.note("t5.maj_Y", &maj_y);
    let l256 = (&cx.dec("2.51") / &cx.int(Y_CUT)).log();
    log.note("t5.log_251_6", &l256);
    let rate_f = &maj_y + &l256;
    log.lt("t5.rate_F", "reciprocal tail", "rate_F = maj(4.001 sqrt37/30) + log(2.51/6)", &rate_f, &cx.dec("-.1"), "-.1")?;

    // lines 16-18 'factorial product' (H.22): rho = .125, c = 8,
    // e^{1+ent(rho)} (1/c + (1 + 1/57600)/2) < 2.51.
    let rho = cx.dec(".125");
    let en = ent(cx, &rho);
    log.note("t5.ent", &en);
    let mfac_over_c = &(&one + &en).exp()
        * &(&cx.rat(1, C_MIN) + &(&(&one + &cx.rat(1, N_MIN)) / &two));
    log.lt("t5.mfac", "factorial product", "e^(1+ent(1/8)) (1/8 + (1+1/57600)/2)", &mfac_over_c, &cx.dec("2.51"), "2.51")?;

    // lines 19-20 'inner quadratic' (H.17): G(1) > 1/10.
    let g1 = g_decay(cx, &one);
    log.gt("t5.G1", "inner quadratic", "G(1) = log(1+1/1.8)/4", &g1, &cx.rat(1, 10), "1/10")?;

    // lines 21-22 'second interval' (H.18): E_out = 900 G(2)/4 - 14 > 47.
    let g2 = g_decay(cx, &cx.int(U_CUT));
    let e_out = &(&(&cx.int(D_MIN) * &g2) / &cx.int(U_CUT * U_CUT)) - &cx.int(14);
    log.gt("t5.E_out", "second interval", "E_out = 900 G(2)/4 - 14", &e_out, &cx.int(47), "47")?;

    // lines 23-24 'second interval error' (H.18.1 at c = 8):
    // E_2^up = sqrt2 exp(-64 E_out) [P S1/(2 E_out 8) + Q S0/(2 E_out)] < 1e-75.
    let c = cx.int(C_MIN);
    let br = &(&(&db.p_lin * &db.m1) / &(&(&two * &e_out) * &c)) + &(&(&db.q_quad * &db.m0) / &(&two * &e_out));
    log.note("t5.E2_bracket", &br);
    let damp = (-(&c.sqr() * &e_out)).exp();
    log.note("t5.E2_exp", &damp);
    let cost = &(&sqrt2 * &damp) * &br;
    log.lt("t5.E2", "second interval error", "E_2^up", &cost, &cx.dec("1e-75"), "1e-75")?;

    // line 25 'remote sum' (H.23): 1000 * 57600^3 * exp(-57.6) < .0001.
    let remote = &(&cx.int(1000) * &cx.int(N_MIN).powi(3)) * &(-cx.dec("57.6")).exp();
    log.lt("t5.remote", "remote sum", "1000 * 57600^3 * exp(-.001*57600)", &remote, &cx.dec(".0001"), ".0001")?;

    // line 26 'M upper' (H.18): pi sqrt2 (exp(.09 pi^2/1800) + S_oth) + E_1 + E_2 + .0001 < 6.
    let ez = (&(&db.hj * &pi.sqr()) / &cx.int(2 * D_MIN)).exp();
    log.note("t5.ez", &ez);
    let m_upper = &(&(&(&(&pi * &sqrt2) * &(&ez + &db.tail)) + &db.err) + &cost) + &cx.dec(".0001");
    log.lt("t5.M_upper", "M upper", "pi sqrt2 (e^(e0 pi^2) + S_oth) + E_1 + E_2 + .0001", &m_upper, &cx.int(6), "6")?;

    // line 27 'saddle' (H.5): log(1 + 2*8^2)/7.5 < .66.
    let qt8 = &cx.int(1 + 2 * C_MIN * C_MIN).log() / &cx.dec("7.5");
    log.lt("t5.qt8", "saddle", "qt(8) = log(129)/7.5", &qt8, &cx.dec(".66"), ".66")?;

    // line 28 'saddle residual' (H.5): .34 - 2/(900*8) - 4(.512)/30 > 0.
    let residual = &(&cx.dec(".34") - &(&two / &cx.int(D_MIN * C_MIN)))
        - &(&(&cx.int(4) * &cx.dec(".512")) / &cx.int(30));
    log.gt("t5.residual", "saddle residual", ".34 - 2/(900*8) - 4(.512)/30", &residual, &cx.int(0), "0")?;

    // line 29 'saddle monotonicity' (H.3): 900/90 > 16 * .09.
    let lhs = &cx.int(D_MIN) / &cx.int(90);
    let rhs = &cx.int(16) * &db.hj;
    log.gt("t5.d_over_90", "saddle monotonicity", "900/90 (against 16 * .09 = 1.44)", &lhs, &rhs, "16*.09")?;

    // line 30 'variance group' (H.10): (1 + 1/3)^2 < 1.8 and .001 * 57600 > 1.
    let ratio13 = (&one + &cx.rat(1, 3)).sqr();
    log.lt("t5.ratio13", "variance group", "(1+1/3)^2", &ratio13, &cx.dec("1.8"), "1.8")?;
    let dn = &cx.dec(".001") * &cx.int(N_MIN);
    log.gt("t5.dn", "variance group", ".001 * 57600", &dn, &one, "1")?;

    // line 31 'wave radius' (H.12): pi^2 < .008001 * 57600.
    let wr = &cx.dec(".008001") * &cx.int(N_MIN);
    log.lt("t5.pi2", "wave radius", "pi^2", &pi.sqr(), &wr, ".008001*57600")?;

    // line 32 'comparison tail' (H.23): 4/(2(1.8+4)) > .01 and sqrt2 * 1.1/.01 < 200.
    let u2 = cx.int(U_CUT * U_CUT);
    let ugprime = &u2 / &(&two * &(&cx.dec("1.8") + &u2));
    log.gt("t5.ugprime", "comparison tail", "v G'(v) at v = U: 4/(2(1.8+4))", &ugprime, &cx.dec(".01"), ".01")?;
    let tail_const = &(&sqrt2 * &cx.dec("1.1")) / &cx.dec(".01");
    log.lt("t5.tail_const", "comparison tail", "sqrt2 * 1.1/.01", &tail_const, &cx.int(200), "200")?;

    // line 33 'raw and center weights' (H.20, H.23): 1 + S_oth < 2 and
    // exp(.09 pi^2/1800) + S_oth < 1.1.
    log.lt("t5.one_plus_Soth", "raw and center weights", "1 + S_oth^up", &(&one + &db.tail), &two, "2")?;
    let centre = &ez + &db.tail;
    log.lt("t5.centre", "raw and center weights", "e^(e0 pi^2) + S_oth^up", &centre, &cx.dec("1.1"), "1.1")?;

    // line 34 'complete lower bound' (H.18, H.23): G(2) > .08 and
    // margin - E_2 - .0001 > .019.
    log.gt("t5.G2", "complete lower bound", "G(2) = log(1+4/1.8)/4", &g2, &cx.dec(".08"), ".08")?;
    let lower_final = &(&db.margin - &cost) - &cx.dec(".0001");
    log.gt("t5.lower_final", "complete lower bound", "margin - E_2^up - .0001", &lower_final, &cx.dec(".019"), ".019")?;

    // line 35 'remote prefactor divided by n^2' (H.23):
    // (2*3/30)(3/sqrt57600 + 1.5) + (10*3/30)(1/sqrt57600 + 4.001/4) < 3.
    let sn = cx.int(N_MIN).sqrt(); // 240, exact
    let pf1 = &(&cx.int(2 * 3) / &cx.int(30)) * &(&(&cx.int(3) / &sn) + &cx.dec("1.5"));
    let pf2 = &(&cx.int(10 * 3) / &cx.int(30)) * &(&(&one / &sn) + &(&cx.dec("4.001") / &cx.int(4)));
    log.note("t5.pf1", &pf1);
    log.note("t5.pf2", &pf2);
    let prefactor = &pf1 + &pf2;
    log.lt("t5.prefactor", "remote prefactor divided by n^2", "prefactor/n^2 at n = 57600", &prefactor, &cx.int(3), "3")?;

    Ok(TailBalls {
        rho_loc,
        rho_y,
        floor,
        rate_t,
        rate_e,
        rate_f,
        mfac_over_c,
        g1,
        g2,
        e_out,
        cost,
        remote,
        m_upper,
        qt8,
        residual,
        ugprime,
        tail_const,
        centre,
        lower_final,
        prefactor,
    })
}
