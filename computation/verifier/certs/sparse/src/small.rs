//! Small sections (copy F.11, F.12): delta < .45 on 22 <= c <= 10^6,
//! 65 <= k <= 100 c^3, 0 <= w <= min(8, w_max(c, k)), under n e^{-c} <= .001.
//!
//! Per cell (ratio slab [c0,c1], integer rank slab [k_lo,k_hi], w-cell [w_lo,w_hi]):
//!   delta_cell = n_up * exp(16/(15 k_lo) - w_lo - .998 c0 bern(16 w_hi / 15)),
//!   n_up = min(c1 k_hi, .001 e^{c1}),
//! accepted when the whole enclosure lies below .45.
//!
//! The mesh records every accepted leaf (its two ends, depth and enclosure),
//! every tested rank slab with its w_top, and the stop rank if any. The cover
//! check (`cover.rs`) reads this record; nothing here decides the cover.

use crate::num::{bern, int_u128, ratio, show, split_point, w_top};
use crate::slabs::{hundredths, Slab};
use ivl::Interval;

/// One accepted w-cell.
pub struct Leaf {
    pub wl: Interval,
    pub wh: Interval,
    pub depth: u32,
    pub value: Interval,
}

/// One tested rank slab [k_lo, k_hi] of a ratio slab.
pub struct RankRec {
    pub k_lo: u128,
    pub k_hi: u128,
    pub w_top: Interval,
    pub leaves: Vec<Leaf>,
}

/// Everything the small mesh did on one ratio slab.
pub struct SmallRec {
    pub slab: Slab,
    pub ranks: Vec<RankRec>,
    /// The k_lo at which `k_lo c0 > .001 e^{c1}` was certified, if the loop stopped.
    pub stop: Option<u128>,
    pub bisections: u64,
}

/// The constants of one ratio slab [c0, c1] = [n0/100, n1/100].
pub struct SmallSlab {
    pub n0: u64,
    pub n1: u64,
    pub c0: Interval,
    pub c1: Interval,
    pub e_cap: Interval,     // .001 e^{c1}
    pub c0_998: Interval,    // .998 c0
    pub sixteen_15: Interval,
    pub prec: u32,
}

impl SmallSlab {
    pub fn new(n0: u64, n1: u64, p: u32) -> SmallSlab {
        let c0 = ratio(n0 as i64, 100, p);
        let c1 = ratio(n1 as i64, 100, p);
        let thousandth = ratio(1, 1000, p);
        let e_cap = &thousandth * &c1.exp();
        let c0_998 = &ratio(998, 1000, p) * &c0;
        let sixteen_15 = ratio(16, 15, p);
        SmallSlab { n0, n1, c0, c1, e_cap, c0_998, sixteen_15, prec: p }
    }

    /// True when `k_lo c0 > .001 e^{c1}` is certified: then every rank
    /// k >= k_lo and every c in [c0, c1] has c k e^{-c} > .001.
    pub fn stop_certified(&self, k_lo: u128) -> bool {
        (&int_u128(k_lo, self.prec) * &self.c0).gt(&self.e_cap)
    }
}

/// The cell formula on one rank slab: n_up and 16/(15 k_lo) are fixed.
pub struct SmallCell {
    pub n_up: Interval,
    pub a: Interval,
    pub c0_998: Interval,
    pub sixteen_15: Interval,
}

impl SmallCell {
    pub fn new(s: &SmallSlab, k_lo: u128, k_hi: u128) -> SmallCell {
        let klo_iv = int_u128(k_lo, s.prec);
        let khi_iv = int_u128(k_hi, s.prec);
        let n_up = (&s.c1 * &khi_iv).min(&s.e_cap);
        let a = &s.sixteen_15 / &klo_iv; // 16/(15 k_lo)
        SmallCell { n_up, a, c0_998: s.c0_998.clone(), sixteen_15: s.sixteen_15.clone() }
    }

    /// delta_cell on [w_lo, w_hi] (both ends adverse, copy F.12 (i)-(iv)).
    pub fn eval(&self, wl: &Interval, wh: &Interval) -> Interval {
        let arg = &(&self.a - wl) - &(&self.c0_998 * &bern(&(&self.sixteen_15 * wh)));
        &self.n_up * &arg.exp()
    }
}

/// delta_cell for one cell, from its exact description (for tests and for
/// re-evaluating the worst leaf): c0 = n0/100, c1 = n1/100.
pub fn delta_cell(n0: u64, n1: u64, k_lo: u128, k_hi: u128, wl: &Interval, wh: &Interval, p: u32) -> Interval {
    SmallCell::new(&SmallSlab::new(n0, n1, p), k_lo, k_hi).eval(wl, wh)
}

/// ceil(100 c1^3) for c1 = n1/100: 100 c1^3 = n1^3 / 10^4.
pub fn kmax_ceil(n1: u64) -> u128 {
    let n1c: u128 = (n1 as u128) * (n1 as u128) * (n1 as u128);
    (n1c + 9_999) / 10_000
}

/// The rank loop runs while k_lo <= 100 c1^3, i.e. 10^4 k_lo <= n1^3 (exact).
pub fn rank_loop_runs(k_lo: u128, n1: u64) -> bool {
    let n1c: u128 = (n1 as u128) * (n1 as u128) * (n1 as u128);
    10_000 * k_lo <= n1c
}

/// k_hi = min(ceil(11 k_lo/10), ceil(100 c1^3) + 1) (copy F.12).
pub fn rank_slab_end(k_lo: u128, n1: u64) -> u128 {
    ((11 * k_lo + 9) / 10).min(kmax_ceil(n1) + 1)
}

/// The mesh's threshold .45 (copy F.12). spec.rs keeps the statement's own
/// copy, which the cover check applies to every leaf again.
pub fn mesh_threshold(p: u32) -> Interval {
    ratio(45, 100, p)
}

/// Runs the small-section test on one ratio slab. Err(message) is a refusal.
pub fn run_slab(slab: &Slab, prec: u32, min_width: &Interval) -> Result<SmallRec, String> {
    run_slab_with(slab, prec, min_width, &mesh_threshold(prec))
}

/// As `run_slab`, with the threshold as a parameter (the certificate uses .45;
/// the tests use smaller values to check that the program refuses).
pub fn run_slab_with(slab: &Slab, prec: u32, min_width: &Interval, threshold: &Interval) -> Result<SmallRec, String> {
    let p = prec;
    let n0 = slab.n0;
    let n1 = slab.n1;
    let s = SmallSlab::new(n0, n1, p);
    let zero = Interval::zero(p);
    let mut rec = SmallRec { slab: *slab, ranks: Vec::new(), stop: None, bisections: 0 };

    let mut k_lo: u128 = 65;
    while rank_loop_runs(k_lo, n1) {
        let k_hi = rank_slab_end(k_lo, n1);
        debug_assert!(k_hi > k_lo);
        // stop when k_lo c0 > .001 e^{c1} is certified (no node of the hypothesis beyond)
        if s.stop_certified(k_lo) {
            rec.stop = Some(k_lo);
            break;
        }
        let cell = SmallCell::new(&s, k_lo, k_hi);
        // w_top: an exact point >= min(w_max(c1, k_lo), 8)
        let wt = w_top(&s.c1, &int_u128(k_lo, p));
        if !wt.gt(&zero) {
            return Err(format!(
                "REFUSED small sections: w_top not certified positive at c in [{},{}], k in [{},{}]",
                hundredths(n0),
                hundredths(n1),
                k_lo,
                k_hi
            ));
        }
        let mut rr = RankRec { k_lo, k_hi, w_top: wt.clone(), leaves: Vec::new() };
        // closed bisection of [0, w_top], lower half first
        let mut stack: Vec<(Interval, Interval, u32)> = vec![(zero.clone(), wt, 0)];
        while let Some((wl, wh, depth)) = stack.pop() {
            let delta = cell.eval(&wl, &wh);
            if delta.lt(threshold) {
                rr.leaves.push(Leaf { wl, wh, depth, value: delta });
                continue;
            }
            // not accepted: refuse unless the width is certified > min_width
            let width = &wh - &wl;
            if !width.gt(min_width) {
                return Err(format!(
                    "REFUSED small sections (delta < .45 not certified): c in [{},{}], k in [{},{}], w in {} .. {}, depth {}: delta_cell = {}, threshold {}; cell width {} not > {}",
                    hundredths(n0),
                    hundredths(n1),
                    k_lo,
                    k_hi,
                    show(&wl, 20),
                    show(&wh, 20),
                    depth,
                    show(&delta, 20),
                    show(threshold, 8),
                    show(&width, 6),
                    show(min_width, 6)
                ));
            }
            let sp = match split_point(&wl, &wh) {
                Some(sp) => sp,
                None => {
                    return Err(format!(
                        "REFUSED small sections: no split point certified inside w in {} .. {} (c in [{},{}], k in [{},{}])",
                        show(&wl, 20),
                        show(&wh, 20),
                        hundredths(n0),
                        hundredths(n1),
                        k_lo,
                        k_hi
                    ))
                }
            };
            rec.bisections += 1;
            stack.push((sp.clone(), wh, depth + 1));
            stack.push((wl, sp, depth + 1));
        }
        rec.ranks.push(rr);
        k_lo = k_hi;
    }
    Ok(rec)
}
