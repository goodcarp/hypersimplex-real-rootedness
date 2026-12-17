//! The count budgets of the forward counting nodes (copy step K.11, with
//! K.7 to K.10 for the formulas). One evaluation per (k, i) at n = N22 = 22k,
//! the adverse end (every factor that depends on n decreases in n; K.8 to
//! K.10). Every quantity is an outward interval of the layer; every rational
//! constant enters as an exact ratio of integers rounded outward once.

use ivl::Interval;

/// The gate of every count budget, 99/100 (K.11 step 5), as an exact ratio
/// of integers. The closing check of the driver rebuilds 99/100 from its own
/// literals (driver.rs).
pub const COUNT_THRESHOLD: (i64, i64) = (99, 100);

/// The gate of K.11 step 5: true iff the budget is definitely below 99/100,
/// that is up(bud) < lo(99/100).
pub fn below_gate(bud: &Interval, prec: u32) -> bool {
    bud.lt(&Interval::from_ratio(COUNT_THRESHOLD.0, COUNT_THRESHOLD.1, prec))
}

/// J_k of K.5: 0 at ranks 3, 4; 1 at 5..9; 2 at 10..64.
pub fn j_k(k: i64) -> i64 {
    if k >= 10 {
        2
    } else if k >= 5 {
        1
    } else {
        0
    }
}

/// Everything computed for one counting index.
pub struct Budget {
    pub k: i64,
    pub i: i64,
    /// The size n at which the budget was evaluated, N22 = 22k (a record for
    /// the closing check against domain::C_MIN; not used in the arithmetic).
    pub n: i64,
    /// S_i = 1 - (pi (1 + i/22)/k)^2 / 6, gate S_i > 0 (`sinc`).
    pub s: Interval,
    /// P_up of (K.7.1), gate < 1 (`geometric tails`).
    pub p_up: Interval,
    /// Q_down of (K.7.1), gate < 1 (`geometric tails`).
    pub q_down: Interval,
    /// lost(N22) of K.10 for i >= 2, gate < 1 (`central cap`).
    pub lost: Option<Interval>,
    /// L_cap of K.9 (i = 1) or K.10 (i = 2).
    pub l_cap: Interval,
    /// bud_{k,i} of (K.11.1); the caller gates it against 99/100.
    pub bud: Interval,
}

/// A gate of K.11 that is not definitely true.
pub struct CountFailure {
    pub k: i64,
    pub i: i64,
    pub gate: &'static str,
    pub value: String,
}

fn ratio(p: i64, q: i64, prec: u32) -> Interval {
    Interval::from_ratio(p, q, prec)
}

/// The budget bud_{k,i} of (K.11.1) at n = 22k, with the gates of K.11 steps
/// 1, 3 and 4. Step 5 (bud < .99) is applied by the caller to every budget.
pub fn budget(k: i64, i: i64, prec: u32) -> Result<Budget, CountFailure> {
    let fail = |gate: &'static str, x: &Interval| CountFailure {
        k,
        i,
        gate,
        value: x.to_decimal_string(20),
    };
    let one = Interval::one(prec);
    let zero = Interval::zero(prec);
    let n22 = 22 * k;
    let m = k * i; // M_i

    // Step 1. S_i = 1 - (pi (1 + i/22) / k)^2 / 6. (1 + i/22)/k = (22+i)/(22k)
    // exactly, so the angle is pi times one exact ratio.
    let ang = &Interval::pi(prec) * &ratio(22 + i, 22 * k, prec);
    let s = &one - &(&ang.sqr() / &Interval::from_i64(6, prec));
    if !s.gt(&zero) {
        return Err(fail("sinc: S_i > 0", &s));
    }

    // Step 2. P_up = prod_{h=1}^{k} [M/(M+h)] [1 + (h-1)/(N22+M)] / S_i, one
    // division by S_i per factor; 1 + (h-1)/(N22+M) = (N22+M+h-1)/(N22+M).
    let mut p_up = one.clone();
    for h in 1..=k {
        let f = &(&ratio(m, m + h, prec) * &ratio(n22 + m + h - 1, n22 + m, prec)) / &s;
        p_up = &p_up * &f;
    }
    // Q_down = prod_{h=1}^{k} (1 - (h-1)/M) / (1 - h/(N22+M)); each factor is
    // the exact rational (M-h+1)(N22+M) / (M (N22+M-h)), entered once.
    let mut q_down = one.clone();
    for h in 1..=k {
        q_down = &q_down * &ratio((m - h + 1) * (n22 + m), m * (n22 + m - h), prec);
    }

    // Step 3. L_cap.
    let (lost, l_cap) = if i == 1 {
        // prod_{h=0}^{k-1} (N22+h)/(N22-h)
        let mut l = one.clone();
        for h in 0..k {
            l = &l * &ratio(n22 + h, n22 - h, prec);
        }
        (None, l)
    } else {
        // lost = N22 (M/(N22+M-1))^(i+1), one exact ratio of integers.
        let e = (i + 1) as u32;
        let den = n22 + m - 1;
        let lost = ratio(n22 * m.pow(e), den.pow(e), prec);
        if !lost.lt(&one) {
            return Err(fail("central cap: lost < 1", &lost));
        }
        let l = &one / &(&one - &lost);
        (Some(lost), l)
    };

    // Step 4. Gates P_up < 1 and Q_down < 1, then the budget.
    if !p_up.lt(&one) {
        return Err(fail("geometric tails: P_up < 1", &p_up));
    }
    if !q_down.lt(&one) {
        return Err(fail("geometric tails: Q_down < 1", &q_down));
    }
    let bud = &l_cap * &(&(&p_up / &(&one - &p_up)) + &(&q_down / &(&one - &q_down)));
    Ok(Budget {
        k,
        i,
        n: n22,
        s,
        p_up,
        q_down,
        lost,
        l_cap,
        bud,
    })
}
