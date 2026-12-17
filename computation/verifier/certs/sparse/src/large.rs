//! Large sections (copy F.15, F.16): base < 1/4 on 22 <= c <= 10^6, every
//! rank k >= 65, omega in [1/16, 1], 0 <= w <= min(8, w_max(c, 65)).
//!
//! Per cell (ratio slab [c0,c1], omega-cell [i/128,(i+1)/128], i = 8..127,
//! w-cell [w_lo,w_hi]):
//!   gap_cell = .995 log( expm1(-w_hi/(1-om_lo)) / expm1(-w_hi) )   if i < 64,
//!            = log(1 + .998 e^{-w_hi})                             if i >= 64,
//!   base_cell = (e c1 / om_lo) exp(-w_lo/(1-om_lo) - c0 gap_cell / om_hi),
//! accepted when the whole enclosure lies below 1/4.
//!
//! The mesh records every omega-cell it tested (with its two ends) and every
//! accepted leaf. The cover check (`cover.rs`) reads this record.

use crate::num::{euler, int_u128, ratio, show, split_point, w_max, w_top};
use crate::slabs::{hundredths, Slab};
use crate::small::Leaf;
use ivl::Interval;

/// One tested omega-cell [om_lo, om_hi] = [i/128, (i+1)/128].
pub struct OmegaRec {
    pub i: i64,
    pub om_lo: Interval,
    pub om_hi: Interval,
    pub leaves: Vec<Leaf>,
}

/// Everything the large mesh did on one ratio slab.
pub struct LargeRec {
    pub slab: Slab,
    pub w_top: Interval,
    /// w_max(c1, 65) is not certified < 8 (so w_top may be 8).
    pub wtop_may_be_8: bool,
    pub cells: Vec<OmegaRec>,
    pub bisections: u64,
}

/// The constants of one ratio slab.
pub struct LargeSlab {
    pub n0: u64,
    pub n1: u64,
    pub c0: Interval,
    pub c1: Interval,
    pub e_c1: Interval, // e c1
    pub c995: Interval,
    pub c998: Interval,
    pub prec: u32,
}

impl LargeSlab {
    pub fn new(n0: u64, n1: u64, p: u32) -> LargeSlab {
        let c0 = ratio(n0 as i64, 100, p);
        let c1 = ratio(n1 as i64, 100, p);
        let e = euler(p);
        let e_c1 = &e * &c1;
        let c995 = ratio(995, 1000, p);
        let c998 = ratio(998, 1000, p);
        LargeSlab { n0, n1, c0, c1, e_c1, c995, c998, prec: p }
    }
}

/// The cell formula on one omega-cell.
pub struct LargeCell {
    pub i: i64,
    pub om_lo: Interval,
    pub om_hi: Interval,
    pub inv_1m_omlo: Interval, // 1/(1 - om_lo), exact rational 128/(128 - i)
    pub prefactor: Interval,   // e c1 / om_lo
    pub c0_over_omhi: Interval,
    pub c995: Interval,
    pub c998: Interval,
}

impl LargeCell {
    pub fn new(s: &LargeSlab, i: i64) -> LargeCell {
        let p = s.prec;
        let om_lo = ratio(i, 128, p);
        let om_hi = ratio(i + 1, 128, p);
        let inv_1m_omlo = ratio(128, 128 - i, p);
        let prefactor = &s.e_c1 / &om_lo;
        let c0_over_omhi = &s.c0 / &om_hi;
        LargeCell { i, om_lo, om_hi, inv_1m_omlo, prefactor, c0_over_omhi, c995: s.c995.clone(), c998: s.c998.clone() }
    }

    /// (base_cell, gap_cell) on [w_lo, w_hi] (adverse ends, copy F.16 (i)-(iv)).
    pub fn eval(&self, wl: &Interval, wh: &Interval) -> (Interval, Interval) {
        let gap = if self.i < 64 {
            let num = (-(wh * &self.inv_1m_omlo)).expm1();
            let den = (-wh).expm1();
            &self.c995 * &(&num / &den).log()
        } else {
            (&self.c998 * &(-wh).exp()).log1p()
        };
        // The adverse-end step (copy F.16 (iv)) uses that the TRUE gap_cell is
        // >= 0 (I_rad >= 0; log of a number >= 1); it is a property of the
        // exact value, so it needs no test on the enclosure.
        let expo = &(-(wl * &self.inv_1m_omlo)) - &(&self.c0_over_omhi * &gap);
        let base = &self.prefactor * &expo.exp();
        (base, gap)
    }
}

/// (base_cell, gap_cell) for one cell from its exact description (for tests
/// and for re-evaluating the worst leaf).
pub fn base_cell(n0: u64, n1: u64, i: i64, wl: &Interval, wh: &Interval, p: u32) -> (Interval, Interval) {
    LargeCell::new(&LargeSlab::new(n0, n1, p), i).eval(wl, wh)
}

/// The mesh's threshold 1/4 (copy F.16). spec.rs keeps the statement's own
/// copy, which the cover check applies to every leaf again.
pub fn mesh_threshold(p: u32) -> Interval {
    ratio(1, 4, p)
}

pub fn run_slab(slab: &Slab, prec: u32, min_width: &Interval) -> Result<LargeRec, String> {
    run_slab_with(slab, prec, min_width, &mesh_threshold(prec))
}

/// As `run_slab`, with the threshold as a parameter (the certificate uses 1/4;
/// the tests use smaller values to check that the program refuses).
pub fn run_slab_with(slab: &Slab, prec: u32, min_width: &Interval, threshold: &Interval) -> Result<LargeRec, String> {
    let p = prec;
    let n0 = slab.n0;
    let n1 = slab.n1;
    let s = LargeSlab::new(n0, n1, p);
    let eight = Interval::from_i64(8, p);
    let zero = Interval::zero(p);
    let k65 = int_u128(65, p);

    let wm = w_max(&s.c1, &k65);
    let wt = w_top(&s.c1, &k65);
    let wtop_may_be_8 = !wm.lt(&eight);
    if !wt.gt(&zero) {
        return Err(format!("REFUSED large sections: w_top not certified positive at c in [{},{}]", hundredths(n0), hundredths(n1)));
    }
    let mut rec = LargeRec { slab: *slab, w_top: wt.clone(), wtop_may_be_8, cells: Vec::new(), bisections: 0 };

    for i in 8i64..=127 {
        let cell = LargeCell::new(&s, i);
        let mut orec = OmegaRec { i, om_lo: cell.om_lo.clone(), om_hi: cell.om_hi.clone(), leaves: Vec::new() };
        let mut stack: Vec<(Interval, Interval, u32)> = vec![(zero.clone(), wt.clone(), 0)];
        while let Some((wl, wh, depth)) = stack.pop() {
            let (base, gap) = cell.eval(&wl, &wh);
            if base.lt(threshold) {
                orec.leaves.push(Leaf { wl, wh, depth, value: base });
                continue;
            }
            let width = &wh - &wl;
            if !width.gt(min_width) {
                return Err(format!(
                    "REFUSED large sections (base < 1/4 not certified): c in [{},{}], omega in [{}/128,{}/128], w in {} .. {}, depth {}: base_cell = {}, gap_cell = {}, threshold {}; cell width {} not > {}",
                    hundredths(n0),
                    hundredths(n1),
                    i,
                    i + 1,
                    show(&wl, 20),
                    show(&wh, 20),
                    depth,
                    show(&base, 20),
                    show(&gap, 20),
                    show(threshold, 8),
                    show(&width, 6),
                    show(min_width, 6)
                ));
            }
            let sp = match split_point(&wl, &wh) {
                Some(sp) => sp,
                None => {
                    return Err(format!(
                        "REFUSED large sections: no split point certified inside w in {} .. {} (c in [{},{}], omega cell {})",
                        show(&wl, 20),
                        show(&wh, 20),
                        hundredths(n0),
                        hundredths(n1),
                        i
                    ))
                }
            };
            rec.bisections += 1;
            stack.push((sp.clone(), wh, depth + 1));
            stack.push((wl, sp, depth + 1));
        }
        rec.cells.push(orec);
    }
    Ok(rec)
}
