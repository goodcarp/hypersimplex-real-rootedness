//! E.10/E.11: the row budget (E.11.1) at the adverse corner u = 8, c = c0,
//! lambda = lambda0, k = 65; and E.15: the threshold-eleven budget of the
//! active indices 1 to 7 at c >= 22, k >= 129.

use crate::q::Q;
use ivl::Interval;

pub struct RowBudget {
    pub trig: Interval,
    pub u_c: Interval,
    pub v_c: Interval,
    pub sine_arg: Interval,
    pub r_plus: Interval,
    pub r_minus: Interval,
    pub test1: Interval, // 7 V_c - 1/(2 lambda0)
    pub test2: Interval, // lambda0 V_c - 1/8 - 1/(8 + c0)
    pub upper_odd: Interval,
    pub lower_odd: Interval,
    pub zero: Interval,
    pub total: Interval,
}

/// (E.11.1) with the sharp trig of E.10. Every requirement of the MACHINE
/// paragraphs of E.10 and E.11; Err names the failed one.
pub fn row_budget(c0: Q, lambda0: Q, eps: Q, pstar: Q, gate: Q, prec: u32) -> Result<RowBudget, String> {
    let one = Interval::one(prec);
    let zero = Interval::zero(prec);
    let pi = Interval::pi(prec);
    let l0 = lambda0.iv(prec);
    // trig = pi^2/(4 lambda0) [1/65 + 2/(lambda0 (8 + c0))]
    let bracket = Q::r(1, 65).add(Q::int(2).div(lambda0.mul(Q::int(8).add(c0))));
    let trig = &(&(&pi * &pi) / &Q::int(4).mul(lambda0).iv(prec)) * &bracket.iv(prec);
    // U_c = (1/2 - eps)(8/8.5)(8 + c0)/(8.5 + c0) - trig
    let ufac = Q::r(1, 2).sub(eps).mul(Q::r(16, 17)).mul(Q::int(8).add(c0)).div(Q::r(17, 2).add(c0));
    let u_c = &ufac.iv(prec) - &trig;
    // V_c = 1/2 - (eps/2)(1 + (8/7)(8 + c0)/(7 + c0))
    let vq = Q::r(1, 2).sub(eps.half().mul(Q::int(1).add(Q::r(8, 7).mul(Q::int(8).add(c0)).div(Q::int(7).add(c0)))));
    let v_c = vq.iv(prec);
    // sine argument pi (1/(c0 lambda0) + 1/65) < 1
    let sine_arg = &pi * &Q::int(1).div(c0.mul(lambda0)).add(Q::r(1, 65)).iv(prec);
    if !sine_arg.lt(&one) {
        return Err("budget: sine argument < 1 not certified".into());
    }
    if !u_c.gt(&zero) || !v_c.gt(&zero) {
        return Err("budget: U_c > 0 and V_c > 0 not certified".into());
    }
    let r_plus = (-&(&l0 * &u_c)).exp();
    let r_minus = (-&(&l0 * &v_c)).exp();
    if !r_plus.lt(&one) || !r_minus.lt(&one) {
        return Err("budget: r_+ < 1 and r_- < 1 not certified".into());
    }
    let test1 = &(&Interval::from_i64(7, prec) * &v_c) - &Q::int(1).div(Q::int(2).mul(lambda0)).iv(prec);
    let test2 = &(&l0 * &v_c) - &Q::r(1, 8).add(Q::int(1).div(Q::int(8).add(c0))).iv(prec);
    if !test1.gt(&zero) || !test2.gt(&zero) {
        return Err("budget: the two derivative tests not certified".into());
    }
    let rp2 = r_plus.sqr();
    let rm2 = r_minus.sqr();
    let upper_odd = &r_plus / &(&one - &rp2);
    let om = &one - &rm2;
    let lower_odd = &(&(&Q::r(8, 7).iv(prec) * &r_minus) + &(&(&Interval::from_i64(4, prec) * &r_minus.powi(3)) / &om))
        + &(&(&Interval::from_i64(2, prec) * &r_minus.powi(5)) / &om.sqr());
    // 5 sqrt(lambda0) 8 (1 + 8/c0) exp(-7 lambda0 V_c)
    let zfac = &(&Interval::from_i64(40, prec) * &l0.sqrt()) * &Q::int(1).add(Q::int(8).div(c0)).iv(prec);
    let zero_term = &zfac * &(-&(&(&Interval::from_i64(7, prec) * &l0) * &v_c)).exp();
    let total = &(&pstar.iv(prec) * &(&upper_odd + &lower_odd)) + &zero_term;
    if !total.lt(&gate.iv(prec)) {
        return Err(format!("budget: total < {} not certified: {}", gate, total.to_decimal_string(20)));
    }
    Ok(RowBudget { trig, u_c, v_c, sine_arg, r_plus, r_minus, test1, test2, upper_odd, lower_odd, zero: zero_term, total })
}

pub struct Eleven {
    pub gamma: Q,
    pub trig: Interval,
    pub sine_arg: Interval,
    pub lam_floor: Q,
    pub decrease: Interval, // gamma (2/3 * 24/25)^2 - eps
    pub gap_up_a: Interval,
    pub gap_up_b: Interval,
    pub gap_up: Interval,
    pub gap_lo: Interval,
    pub r_plus: Interval,
    pub r_minus: Interval,
    pub odd: Interval,
    pub upsilon_test: Q, // 90 + 90^2/(11 c)
    pub rate_test: Interval, // (gamma - eps)/2 - 2/90
    pub zero: Interval,
    pub total: Interval,
}

/// E.15 at the corner (lambda, c, k) = (11, 22, 129) with eps = 21/200
/// (`spec.rs`), every requirement of its MACHINE paragraph; Err names the
/// failed one. The arguments are parameters so that the formula can be
/// tested at other corners (`tests/`); the threshold lambda appears as the
/// 11 of the copy's formulas (the floor 11 < k/(8(1 + 8/c)) < 12, the gaps
/// 11[...], 11(gamma - eps), 90^2/(11 c) and 5k/sqrt(11)).
pub fn eleven_at(lam: Q, c: Q, k: Q, eps: Q, trig_gate: Q, total_gate: Q, prec: u32) -> Result<Eleven, String> {
    let one = Interval::one(prec);
    let zero = Interval::zero(prec);
    let pi = Interval::pi(prec);
    let gamma = Q::int(1).sub(Q::int(2).div(c)).powi(2).half();
    // trig = 5/(2 lambda) (2/(c lambda) + 1/k) < 0.005
    let trigq = Q::int(5).div(Q::int(2).mul(lam)).mul(Q::int(2).div(c.mul(lam)).add(Q::int(1).div(k)));
    let trig = trigq.iv(prec);
    if !trig.lt(&trig_gate.iv(prec)) {
        return Err(format!("eleven: trig < {} not certified", trig_gate));
    }
    let sine_arg = &pi * &Q::int(1).div(c.mul(lam)).add(Q::int(1).div(k)).iv(prec);
    if !sine_arg.lt(&one) {
        return Err("eleven: sine argument < 1 not certified".into());
    }
    // 11 < k/(8 (1 + 8/c)) < 12, exact
    let lam_floor = k.div(Q::int(8).mul(Q::int(1).add(Q::int(8).div(c))));
    if !(lam < lam_floor && lam_floor < lam.add(Q::int(1))) {
        return Err("eleven: 11 < k/(8(1+8/c)) < 12 fails".into());
    }
    // decrease test gamma (2/3 * 24/25)^2 > eps
    let decq = gamma.mul(Q::r(2, 3).mul(Q::r(24, 25)).powi(2)).sub(eps);
    let decrease = decq.iv(prec);
    if !decrease.gt(&zero) {
        return Err("eleven: decrease test not certified".into());
    }
    let ga = lam.mul(gamma.mul(Q::r(8, 9)).mul(Q::r(30, 31)).sub(eps));
    let gb = k.div(Q::int(2).mul(Q::int(1).add(Q::int(2).div(c)))).mul(gamma.mul(Q::r(1, 2)).mul(Q::r(23, 24)).sub(eps));
    let gap_up_a = ga.iv(prec);
    let gap_up_b = gb.iv(prec);
    let gap_up = gap_up_a.min(&gap_up_b);
    let gap_lo = lam.mul(gamma.sub(eps)).iv(prec);
    if !gap_up.gt(&zero) || !gap_lo.gt(&zero) {
        return Err("eleven: gaps > 0 not certified".into());
    }
    let r_plus = (-&gap_up).exp();
    let r_minus = (-&gap_lo).exp();
    if !r_plus.lt(&one) || !r_minus.lt(&one) {
        return Err("eleven: r_+ < 1 and r_- < 1 not certified".into());
    }
    let om = &one - &r_minus.sqr();
    let odd = &Interval::from_i64(7, prec)
        * &(&(&(&r_plus / &(&one - &r_plus.sqr())) + &(&(&Interval::from_i64(2, prec) * &r_minus) / &om))
            + &(&(&Interval::from_i64(2, prec) * &r_minus.powi(3)) / &om.sqr()));
    let upsilon_test = Q::int(90).add(Q::int(8100).div(lam.mul(c)));
    if !(upsilon_test < k) {
        return Err("eleven: 90 + 90^2/(11 c) < 129 fails".into());
    }
    let rateq = gamma.sub(eps).half().sub(Q::r(2, 90));
    let rate_test = rateq.iv(prec);
    if !rate_test.gt(&zero) {
        return Err("eleven: 2/90 < (gamma - eps)/2 not certified".into());
    }
    // zero term 5 k / sqrt(11) exp(-(gamma - eps) 90 / 2)
    let zero_term = &(&Q::int(5).mul(k).iv(prec) / &lam.iv(prec).sqrt())
        * &(-&gamma.sub(eps).mul(Q::int(45)).iv(prec)).exp();
    let total = &odd + &zero_term;
    if !total.lt(&total_gate.iv(prec)) {
        return Err(format!("eleven: total < {} not certified: {}", total_gate, total.to_decimal_string(20)));
    }
    Ok(Eleven {
        gamma,
        trig,
        sine_arg,
        lam_floor,
        decrease,
        gap_up_a,
        gap_up_b,
        gap_up,
        gap_lo,
        r_plus,
        r_minus,
        odd,
        upsilon_test,
        rate_test,
        zero: zero_term,
        total,
    })
}

/// E.15 at the certificate's corner (`spec.rs`).
pub fn eleven(prec: u32) -> Result<Eleven, String> {
    let s = crate::spec::infinite();
    eleven_at(s.lambda, s.c, s.k, s.eps, s.trig_gate, s.total_gate, prec)
}
