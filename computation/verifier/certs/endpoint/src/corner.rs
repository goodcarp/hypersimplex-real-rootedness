//! The threshold-12 constants: single evaluations at the corner
//! (lambda, c, k, u0) = (12, 22, 65, 89/20), as the copy specifies them
//! (C.15, C.18, D.3, D.4, D.5 MACHINE; `endpoint6.py` lines 38 to 65), and the
//! negative control (D.4 MACHINE; lines 67 to 69).
//!
//! That this corner is the adverse one is the hand monotonicity of C.18 and
//! D.3 to D.5; it is in no program (the copy says so), and not in this one.

use crate::arith::{require, Check, Ctx, Refusal, Rel};
use ivl::Interval;

/// The name of the corner in refusals.
pub const CORNER_NAME: &str = "the corner (lambda, c, k, u0) = (12, 22, 65, 89/20)";

pub struct Corner {
    /// every required inequality, in the order of the copy's lines
    pub checks: Vec<Check>,
    pub up: Interval,
    pub small: Interval,
    pub lo: Interval,
    pub tails: Interval,
    pub zero: Interval,
    pub total: Interval,
    pub trig: Interval,
    pub c15_seven_sq: Interval,
    pub c15_five_sq: Interval,
    pub c15_seven: Interval,
    pub c15_five: Interval,
    pub rate: Interval,
    pub r_up: Interval,
    pub r_dn: Interval,
    /// the inputs as the formulas had them when the record was made (for the
    /// closing check against the statement of the domain): lambda, eps, u0,
    /// and the upper gap whose exponential is r_up
    pub lam: Interval,
    pub eps: Interval,
    pub u0: Interval,
    pub upper_gap: Interval,
}

/// `upper_gap` is the gap whose exponential gives r_up: 13/5 in the
/// certificate. (The self-test passes 3/2 here to see the tail budget refuse.)
pub fn corner(cx: Ctx, upper_gap: &Interval) -> Corner {
    let one = cx.int(1);
    let two = cx.int(2);
    let mut checks = Vec::new();

    // lines 38-40
    let lam = cx.int(12);
    let eps = cx.q(21, 200);
    // gamma = (1/2)(1 - 2/22)^2
    let gamma = &cx.q(1, 2) * &(&one - &cx.q(2, 22)).powi(2);

    // lines 41-42: trig = 5/(2 lam) * (2/(22 lam) + 1/65); trig < eps - 1/10
    let trig = &(&cx.int(5) / &(&two * &lam)) * &(&(&two / &(&cx.int(22) * &lam)) + &cx.q(1, 65));
    checks.push(Check::new(
        "line 42",
        "trig = 5/(2*12)(2/(22*12) + 1/65)",
        trig.clone(),
        Rel::Lt,
        &eps - &cx.q(1, 10),
        "eps - 1/10 = 1/200",
    ));

    // line 43: 22*65/((9/2)(9/2+22)) < 12
    let k22_65 = cx.int(22 * 65);
    let nine_half = cx.q(9, 2);
    let lam_92 = &k22_65 / &(&nine_half * &(&nine_half + &cx.int(22)));
    checks.push(Check::new("line 43", "22*65/((9/2)(9/2+22))", lam_92, Rel::Lt, lam.clone(), "12"));

    // lines 44-45: u0 = 89/20; 22*65/(u0(u0+22)) > 12
    let u0 = cx.q(89, 20);
    let lam_u0 = &k22_65 / &(&u0 * &(&u0 + &cx.int(22)));
    checks.push(Check::new("line 45", "22*65/(u0(u0+22)), u0 = 89/20", lam_u0, Rel::Gt, lam.clone(), "12"));

    // line 46: gamma (2/3 * 24/25)^2 > eps
    let dec = &gamma * &(&cx.q(2, 3) * &cx.q(24, 25)).powi(2);
    checks.push(Check::new("line 46", "gamma(2/3*24/25)^2", dec, Rel::Gt, eps.clone(), "eps = 21/200"));

    // line 47: up = 12[gamma u0/(u0+1) (u0+22)/(u0+23) - eps]
    let up = &lam
        * &(&(&(&gamma * &(&u0 / &(&u0 + &one))) * &(&(&u0 + &cx.int(22)) / &(&u0 + &cx.int(23)))) - &eps);
    // line 48: lo = 12(gamma - eps)
    let lo = &lam * &(&gamma - &eps);
    // line 51: small = (22*65)/(2*24) [gamma * 1/2 * 23/24 - eps]
    let small = &(&k22_65 / &cx.int(2 * 24)) * &(&(&(&gamma * &cx.q(1, 2)) * &cx.q(23, 24)) - &eps);
    // line 52
    checks.push(Check::new("line 52a", "up (upper gap, 2 <= u <= u12)", up.clone(), Rel::Gt, cx.q(13, 5), "13/5"));
    checks.push(Check::new("line 52b", "small (upper gap, 1 <= u < 2)", small.clone(), Rel::Gt, cx.q(13, 5), "13/5"));
    checks.push(Check::new("line 52c", "lo (lower gap)", lo.clone(), Rel::Gt, cx.q(73, 20), "73/20"));

    // line 53: trig*lam < 1 and pi(1/(22*12) + 1/65) < 1
    checks.push(Check::new("line 53a", "12*trig", &trig * &lam, Rel::Lt, one.clone(), "1"));
    let sine_arg = &cx.pi() * &(&cx.q(1, 22 * 12) + &cx.q(1, 65));
    checks.push(Check::new("line 53b", "pi(1/(22*12) + 1/65)", sine_arg, Rel::Lt, one.clone(), "1"));

    // line 54: r_up = exp(-upper_gap), r_dn = exp(-73/20)
    let r_up = (-upper_gap).exp();
    let r_dn = (-&cx.q(73, 20)).exp();
    // line 55: 0 < r_up < 1, 0 < r_dn < 1
    let zero_pt = cx.int(0);
    checks.push(Check::new("line 55a", "r_up", r_up.clone(), Rel::Gt, zero_pt.clone(), "0"));
    checks.push(Check::new("line 55b", "r_up", r_up.clone(), Rel::Lt, one.clone(), "1"));
    checks.push(Check::new("line 55c", "r_dn", r_dn.clone(), Rel::Gt, zero_pt, "0"));
    checks.push(Check::new("line 55d", "r_dn", r_dn.clone(), Rel::Lt, one.clone(), "1"));
    // line 56: tails = 7[r_up/(1-r_up) + 1/(1-r_dn)^2 - 1]
    let tails = &cx.int(7)
        * &(&(&(&r_up / &(&one - &r_up)) + &(&one / &(&one - &r_dn).powi(2))) - &one);
    // line 57
    checks.push(Check::new("line 57", "tails = 7[r_up/(1-r_up) + 1/(1-r_dn)^2 - 1]", tails.clone(), Rel::Lt, cx.q(941, 1000), "941/1000"));

    // line 59: 53 + 53^2/(12*22) < 65
    let f53 = cx.int(53);
    let ups = &f53 + &(&f53.powi(2) / &cx.int(12 * 22));
    checks.push(Check::new("line 59", "53 + 53^2/(12*22)", ups, Rel::Lt, cx.int(65), "65"));
    // line 60-61: rate = (gamma - eps)/2; 2/53 < rate
    let rate = &(&gamma - &eps) / &two;
    checks.push(Check::new("line 61", "2/53", cx.q(2, 53), Rel::Lt, rate.clone(), "rate = (gamma-eps)/2"));
    // line 62: zero = 5*65/sqrt(12) * exp(-53 rate)
    let zero = &(&cx.int(5 * 65) / &cx.int(12).sqrt()) * &(-&(&f53 * &rate)).exp();
    // line 63: tails + zero < 967/1000
    let total = &tails + &zero;
    checks.push(Check::new("line 63", "total = tails + zero", total.clone(), Rel::Lt, cx.q(967, 1000), "967/1000"));

    // lines 64-65 (C.15): 2*2 pi e (1 + 1/(12*65))/(3/4) < 49 and 2 pi e (1 + 1/780) < 25
    let two_pi_e = &(&two * &cx.pi()) * &cx.e();
    let base = &two_pi_e * &(&one + &cx.q(1, 12 * 65));
    let seven_sq = &(&two * &base) / &cx.q(3, 4);
    let five_sq = base.clone();
    checks.push(Check::new("line 64", "2*2pi e(1+1/780)/(3/4)", seven_sq.clone(), Rel::Lt, cx.int(49), "49"));
    checks.push(Check::new("line 65", "2pi e(1+1/780)", five_sq.clone(), Rel::Lt, cx.int(25), "25"));
    let c15_seven = seven_sq.sqrt();
    let c15_five = five_sq.sqrt();

    Corner {
        checks,
        up,
        small,
        lo,
        tails,
        zero,
        total,
        trig,
        c15_seven_sq: seven_sq,
        c15_five_sq: five_sq,
        c15_seven,
        c15_five,
        rate,
        r_up,
        r_dn,
        lam,
        eps,
        u0,
        upper_gap: upper_gap.clone(),
    }
}

/// Require every corner check, in the order of the copy's lines.
pub fn require_corner(co: &Corner) -> Result<(), Refusal> {
    for ck in &co.checks {
        require(CORNER_NAME, ck)?;
    }
    Ok(())
}

/// The negative control (D.4 MACHINE, lines 67-69): with exp(-3/2) in place of
/// r_up, require 7 e^{-3/2}/(1 - e^{-3/2}) > 1. It certifies that an upper gap
/// of 3/2 would let the upper tail alone exceed the whole budget 1.
pub fn negative_control(cx: Ctx) -> (Interval, Check) {
    negative_control_at(cx, &cx.q(3, 2))
}

/// The control's quantity 7 e^{-g}/(1 - e^{-g}) at the gap g (3/2 in the
/// certificate; the self-test passes 13/5 to see the control fail).
pub fn negative_control_at(cx: Ctx, gap: &Interval) -> (Interval, Check) {
    let one = cx.int(1);
    let r = (-gap).exp();
    let v = &(&cx.int(7) * &r) / &(&one - &r);
    let ck = Check::new("line 68", "7e^(-3/2)/(1-e^(-3/2))", v.clone(), Rel::Gt, one, "1");
    (v, ck)
}

/// Require the negative control.
pub fn require_control(ck: &Check) -> Result<(), Refusal> {
    require("the negative control (upper gap 3/2)", ck)
}
