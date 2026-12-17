//! The radial base certificate (G.17, MACHINE paragraph): for each band
//! (6, 9, 11/25) and (9, 22, 3/10), every closed cell c in [i/8, (i+1)/8],
//! omega in [j/128, (j+1)/128] (j = 32..127, tiling [1/4, 1]) and
//! w in [0, W_zone(129, c_b)] is covered by w-cells on which the right side
//! of (G.17.1),
//!
//!   (c_b/omega_a) exp(1 - w_a/(1-omega_a) - c_a gamma_cell/omega_b),
//!   gamma_cell = cos(4 pi/129) log[(1 - e^{-tau_a w_b}) / (1 - e^{-w_b})],
//!   tau_a = min(4, 1/(1-omega_a)),
//!
//! is certainly below r_rad. A w-cell that fails is bisected; the run stops
//! with an error if a failing w-cell has width not certainly above 1/10000.
//!
//! The w-cells are held as exact dyadic fractions of W = W_zone(129, c_b):
//! the cell (j, d) is [j/2^d W, (j+1)/2^d W], so the cover can be checked in
//! exact rational arithmetic in the coordinate w-hat = w/W (check.rs). The
//! ends are enclosed as (j/2^d) * W, with the exact 0 at j = 0 and W itself
//! at j + 1 = 2^d. On the runs made so far no w-cell was bisected, so every
//! cell is [0, W] and the intervals are those of the first version.

use crate::check::{Domain, QBox, Q};
use crate::num::*;
use std::time::Instant;

/// The constant of the whole check at one precision: cos(4 pi / 129).
pub struct Fixed {
    pub cos_t: Iv,
}

pub fn fixed(cx: Ctx) -> Fixed {
    let pi = cx.pi();
    Fixed { cos_t: (&(&cx.i(4) * &pi) / &cx.i(129)).cos() }
}

/// The end (num/den) W of a w-cell, with the exact 0 and W at the two ends.
pub fn w_end(num: i64, den: i64, wz: &Iv, cx: Ctx) -> Iv {
    if num == 0 {
        cx.i(0)
    } else if num == den {
        wz.clone()
    } else {
        &cx.r(num, den) * wz
    }
}

/// The right side of (G.17.1) on the cell c in [ic/8, (ic+1)/8],
/// omega in [io/128, (io+1)/128], w in [wa, wb].
pub fn cell_bound(f: &Fixed, ic: i64, io: i64, wa: &Iv, wb: &Iv, cx: Ctx) -> Iv {
    let one = cx.i(1);
    let ca = cx.r(ic, 8);
    let cb = cx.r(ic + 1, 8);
    let oa = cx.r(io, 128);
    let ob = cx.r(io + 1, 128);
    let one_m_oa = cx.r(128 - io, 128);
    let tau = cx.i(4).min(&(&one / &one_m_oa));
    let pref = &cb / &oa; // c_b / omega_a
    // 1 - e^{-x} computed as -expm1(-x)
    let num = -(-(&tau * wb)).expm1();
    let den = -(-wb).expm1();
    let gam = &f.cos_t * &(&num / &den).log();
    let ex = &(&one - &(wa / &one_m_oa)) - &(&(&ca * &gam) / &ob);
    &pref * &ex.exp()
}

/// The bound on the cell (ic, io) and the dyadic w-cell (j, d) of
/// [0, W_zone(129, c_b)], computed from scratch (for tests and tracing).
pub fn bound_at(ic: i64, io: i64, j: i64, d: u32, cx: Ctx) -> Iv {
    let f = fixed(cx);
    let wz = wzone((ic + 1, 8), 129, cx);
    let den = 1i64 << d;
    let wa = w_end(j, den, &wz, cx);
    let wb = w_end(j + 1, den, &wz, cx);
    cell_bound(&f, ic, io, &wa, &wb, cx)
}

/// The domain of one band in the coordinates (c, omega, w-hat = w/W_zone(129, c_b)).
pub fn band_domain(clo: i64, chi: i64) -> Domain {
    Domain {
        lo: [Q::int(clo as i128), Q::new(1, 4), Q::int(0)],
        hi: [Q::int(chi as i128), Q::int(1), Q::int(1)],
        orients: vec![0],
    }
}

/// The accepted cells (ic, io, j, d) as exact boxes.
pub fn cell_boxes(list: &[(i64, i64, i64, u32)]) -> Vec<QBox> {
    list.iter()
        .map(|&(ic, io, j, d)| {
            let den = 1i128 << d;
            QBox {
                orient: 0,
                lo: [Q::new(ic as i128, 8), Q::new(io as i128, 128), Q::new(j as i128, den)],
                hi: [Q::new(ic as i128 + 1, 8), Q::new(io as i128 + 1, 128), Q::new(j as i128 + 1, den)],
            }
        })
        .collect()
}

/// The threshold r_rad of a band as the radial loop compares with it: the
/// exact rational and the interval built from it once. `band` compares every
/// bound with `iv` and returns this same object, so the closing check
/// (main.rs) reads the threshold that was compared, not a copy of the
/// argument.
pub struct Threshold {
    pub q: (i64, i64),
    pub iv: Iv,
}

pub struct BandResult {
    pub clo: i64,
    pub chi: i64,
    /// The threshold every bound of the band was compared with.
    pub threshold: Threshold,
    pub cells: u64,      // accepted (c, omega, w) cells
    pub co_cells: u64,   // (c, omega) cells
    pub bisections: u64, // w-intervals that had to be split
    pub max_depth: u32,
    pub max_upper: Iv,     // the bound with the greatest upper endpoint
    pub max_where: String, // the cell where it occurs
    pub least: Iv,         // r_rad minus that bound: its lower endpoint is the least margin
    /// The accepted cells as exact integers (ic, io, j, d).
    pub list: Vec<(i64, i64, i64, u32)>,
    /// The constants the run used, as it used them (for the closing check
    /// against the stated rank, domain.rs): cos(4 pi/129), and for each
    /// c-cell ic the top W_zone(129, (ic+1)/8) of its w-range.
    pub cos_t: Iv,
    pub w_tops: Vec<(i64, Iv)>,
}

pub fn band(clo: i64, chi: i64, r: (i64, i64), cx: Ctx, deadline: Option<Instant>) -> Result<BandResult, String> {
    let thr = Threshold { q: r, iv: cx.r(r.0, r.1) };
    let minw = cx.r(1, 10000);
    let f = fixed(cx);
    let mut cells = 0u64;
    let mut co_cells = 0u64;
    let mut bis = 0u64;
    let mut max_depth = 0u32;
    let mut max_upper: Option<Iv> = None;
    let mut max_where = String::new();
    let mut list = vec![];
    let mut w_tops = vec![];
    for ic in (8 * clo)..(8 * chi) {
        // W_zone(129, c_b) = 2 asinh sqrt(c_b/129)
        let wz = wzone((ic + 1, 8), 129, cx);
        w_tops.push((ic, wz.clone()));
        for io in 32..128i64 {
            if let Some(dl) = deadline {
                if Instant::now() >= dl {
                    return Err("time limit reached".into());
                }
            }
            co_cells += 1;
            let mut stack: Vec<(i64, u32)> = vec![(0, 0)];
            while let Some((j, d)) = stack.pop() {
                let den = 1i64 << d;
                let wa = w_end(j, den, &wz, cx);
                let wb = w_end(j + 1, den, &wz, cx);
                let bound = cell_bound(&f, ic, io, &wa, &wb, cx);
                if bound.lt(&thr.iv) {
                    cells += 1;
                    list.push((ic, io, j, d));
                    max_depth = max_depth.max(d);
                    let before = max_upper.as_ref().map(|m| hi_sci(m, 30));
                    keep_max(&mut max_upper, &bound);
                    if max_upper.as_ref().map(|m| hi_sci(m, 30)) != before {
                        max_where = format!(
                            "c in [{}/8,{}/8], omega in [{}/128,{}/128], w-cell depth {}",
                            ic,
                            ic + 1,
                            io,
                            io + 1,
                            d
                        );
                    }
                } else {
                    let width = &wb - &wa;
                    if !width.gt(&minw) {
                        return Err(format!(
                            "radial band [{},{}]: REFUSED cell c in [{}/8,{}/8], omega in [{}/128,{}/128], \
                             w in {} .. {}: bound {} not certainly < {}/{} and w-width {} not above 1/10000",
                            clo,
                            chi,
                            ic,
                            ic + 1,
                            io,
                            io + 1,
                            iv_str(&wa, 20),
                            iv_str(&wb, 20),
                            iv_str(&bound, 20),
                            thr.q.0,
                            thr.q.1,
                            iv_str(&width, 10)
                        ));
                    }
                    bis += 1;
                    // lower half first, so the upper half is popped next
                    stack.push((2 * j, d + 1));
                    stack.push((2 * j + 1, d + 1));
                }
            }
        }
    }
    let max_upper = max_upper.ok_or_else(|| "radial: no cell".to_string())?;
    let least = &thr.iv - &max_upper;
    let cos_t = f.cos_t.clone();
    Ok(BandResult { clo, chi, threshold: thr, cells, co_cells, bisections: bis, max_depth, max_upper, max_where, least, list, cos_t, w_tops })
}
