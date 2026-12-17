//! The cover check: done inside the run, on what the meshes recorded, before
//! the closing line is printed. A failure is a refusal.
//!
//! What it checks, in exact rational arithmetic (`exact.rs`; no rounding),
//! against the statement of `spec.rs`:
//!
//! - ratio slabs: the slabs that were run lie in [22, 10^6], have c0 < c1,
//!   pairwise disjoint interiors, and lengths summing to 10^6 - 22 (and, at
//!   closing, `closing::check_complete` requires exactly the slabs of the
//!   stated rule);
//! - small sections, in each ratio slab: the tested rank slabs [k_lo, k_hi]
//!   follow the stated rule k_hi = min(ceil(11 k_lo/10), ceil(100 c1^3) + 1)
//!   with k_lo <= 100 c1^3, lie in [65, k_end], have disjoint interiors and
//!   lengths summing to k_end - 65, where k_end >= 100 c1^3, or k_end is a stop
//!   rank at which k_end c0 > .001 e^{c1} is certified (re-evaluated here,
//!   outward);
//! - in each tested rank slab, or each omega-cell, the accepted w-cells lie in
//!   [0, x], have disjoint interiors and lengths summing to x, where x is at
//!   least min(w_max(c1, k_lo), 8) (k_lo = 65 for the large sections). This is
//!   checked twice: against the upper end of the enclosure of min(w_max, 8)
//!   computed with `num::w_max`, and, without `num::w_max` or `num::int_u128`,
//!   by x >= 8 or k_lo sinh(x/2)^2 > 3 c1 certified at 64 more bits;
//! - large sections, in each ratio slab: the omega-cells are i = 8..127 with
//!   ends exactly i/128 and (i+1)/128, lie in [1/16, 1], have disjoint
//!   interiors and lengths summing to 15/16;
//! - every accepted leaf's enclosure is the enclosure of its own cell: the cell
//!   formula is evaluated again here on the leaf's recorded ends (and the
//!   recorded rank slab or omega-cell), and must give the same two ends as the
//!   recorded value; and that value lies below the statement's bound (.45 or
//!   1/4), read from `spec.rs`, not from the mesh;
//! - the constants of the cell formulas of the slab (.998 c0, 16/15,
//!   .001 e^{c1}; .995, .998) are the stated ones.
//!
//! Why "inside [a, b], disjoint interiors, lengths summing to b - a" is a
//! cover: the union U of the cells is closed, and [a, b] \ U is relatively
//! open in [a, b] with measure (b - a) - (b - a) = 0, so it is empty.

use crate::closing::same;
use crate::exact::{float_to_dec, Dec};
use crate::large::{LargeCell, LargeRec, LargeSlab};
use crate::num::{int_u128, ratio, w_max};
use crate::small::{Leaf, SmallCell, SmallRec, SmallSlab};
use crate::spec;
use ivl::Interval;

/// A closed interval with exact ends.
pub type Cell = (Dec, Dec);

/// The cells lie in [d_lo, d_hi], each has lo < hi, their interiors are
/// pairwise disjoint, and their lengths sum exactly to d_hi - d_lo. Returns
/// the sum of the lengths. Err names the first failure.
pub fn check_partition(what: &str, cells: &[Cell], d_lo: &Dec, d_hi: &Dec) -> Result<Dec, String> {
    if cells.is_empty() {
        return Err(format!("{}: no cells", what));
    }
    let mut idx: Vec<usize> = (0..cells.len()).collect();
    idx.sort_by(|&a, &b| cells[a].0.cmp_dec(&cells[b].0));
    let mut sum = Dec::zero();
    for (pos, &j) in idx.iter().enumerate() {
        let (lo, hi) = &cells[j];
        if !lo.lt_dec(hi) {
            return Err(format!("{}: cell [{}, {}] has lo >= hi", what, lo.to_plain(), hi.to_plain()));
        }
        if lo.lt_dec(d_lo) || d_hi.lt_dec(hi) {
            return Err(format!(
                "{}: cell [{}, {}] is not inside the domain [{}, {}]",
                what,
                lo.to_plain(),
                hi.to_plain(),
                d_lo.to_plain(),
                d_hi.to_plain()
            ));
        }
        if pos + 1 < idx.len() {
            let next_lo = &cells[idx[pos + 1]].0;
            if next_lo.lt_dec(hi) {
                return Err(format!(
                    "{}: cells [{}, {}] and one starting at {} overlap",
                    what,
                    lo.to_plain(),
                    hi.to_plain(),
                    next_lo.to_plain()
                ));
            }
        }
        sum = sum.add(&hi.sub(lo).expect("hi > lo"));
    }
    let total = d_hi.sub(d_lo).ok_or_else(|| format!("{}: empty domain", what))?;
    if !sum.eq_dec(&total) {
        return Err(format!(
            "{}: lengths sum to {}, not to the domain's length {} (a gap)",
            what,
            sum.to_plain(),
            total.to_plain()
        ));
    }
    Ok(sum)
}

fn exact_point(x: &Interval, what: &str) -> Result<Dec, String> {
    if !x.is_point() {
        return Err(format!("{}: an end is not an exact point", what));
    }
    let (l, _) = x.endpoints().ok_or_else(|| format!("{}: an end is UNDEFINED", what))?;
    float_to_dec(l).ok_or_else(|| format!("{}: an end has no exact decimal value", what))
}

/// The upper end of an enclosure as text, rounded up to 40 significant
/// digits (an exact decimal would have thousands of digits for the tiny cell
/// values of large c). Used only to tie the margins to the verified leaves.
pub fn upper_text(x: &Interval) -> String {
    crate::num::last_end(&x.upper().to_decimal_string(40))
}

/// The larger of two optional enclosures, by upper end.
fn larger(best: Option<Interval>, v: &Interval) -> Option<Interval> {
    match best {
        Some(b) if !b.upper().lt(&v.upper()) => Some(b),
        _ => Some(v.clone()),
    }
}

/// The integer k as an interval, built without `num::int_u128` (from two
/// 64-bit halves): k = a 2^64 + b. Exact whenever k < 2^prec.
pub fn exact_int(k: u128, prec: u32) -> Interval {
    let a = (k >> 64) as u64;
    let b = k as u64;
    let two32 = Interval::from_u64(1u64 << 32, prec);
    let hi = &(&Interval::from_u64(a, prec) * &two32) * &two32;
    &hi + &Interval::from_u64(b, prec)
}

/// x >= min(w_max(c1, k), 8) with c1 = n1/100, checked without `num::w_max`
/// and `num::int_u128`: x >= 8 exactly, or k sinh(x/2)^2 > 3 c1 certified at
/// 64 bits more than the run (sinh increases, and
/// w_max = 2 asinh(sqrt(3 c1/k)) <= x iff k sinh(x/2)^2 >= 3 c1).
/// `x` must be an exact point (a cell end); anything else is not reached.
pub fn ceiling_reached(x: &Interval, n1: u64, k: u128, prec: u32) -> bool {
    if !x.is_point() {
        return false;
    }
    let q = prec + 64;
    if !x.lt(&Interval::from_i64(spec::W_CAP, q)) {
        return true; // x >= 8 (two exact points)
    }
    // x / 2 at q bits is exact (a prec-bit point halved)
    let half = x / &Interval::from_i64(2, q);
    let lhs = &exact_int(k, q) * &half.sinh().sqr();
    let rhs = ratio(spec::W_MAX_COEF * n1 as i64, 100, q);
    lhs.gt(&rhs)
}

/// What the cover check of one rank slab or omega-cell found.
struct WFound {
    leaves: u64,
    max_depth: u32,
    max_value: Interval,
}

/// The w-cells of one rank slab or omega-cell cover [0, x] with
/// x >= min(w_max(c1, k), 8) (two ways, see the module text), every recorded
/// value is the enclosure `eval` gives on the recorded ends, and every value
/// is below `bound`.
fn check_w_cells(
    what: &str,
    leaves: &[Leaf],
    n1: u64,
    c1: &Interval,
    k: u128,
    bound: &Interval,
    prec: u32,
    eval: &dyn Fn(&Interval, &Interval) -> Interval,
) -> Result<WFound, String> {
    let mut cells: Vec<Cell> = Vec::with_capacity(leaves.len());
    let mut max_depth = 0u32;
    let mut max_value: Option<Interval> = None;
    for lf in leaves {
        cells.push((exact_point(&lf.wl, what)?, exact_point(&lf.wh, what)?));
        if !same(&eval(&lf.wl, &lf.wh), &lf.value) {
            return Err(format!(
                "{}: the recorded enclosure {} of the leaf is not the enclosure of its own cell",
                what,
                lf.value.to_decimal_string(20)
            ));
        }
        if !lf.value.lt(bound) {
            return Err(format!("{}: a leaf's enclosure {} is not below the statement's bound", what, lf.value.to_decimal_string(20)));
        }
        max_depth = max_depth.max(lf.depth);
        max_value = larger(max_value, &lf.value);
    }
    let mut x = Dec::zero();
    let mut x_iv = Interval::zero(prec);
    for (j, (_, hi)) in cells.iter().enumerate() {
        if x.lt_dec(hi) {
            x = hi.clone();
            x_iv = leaves[j].wh.clone();
        }
    }
    let need_iv = w_max(c1, &int_u128(k, prec)).min(&Interval::from_i64(spec::W_CAP, prec)).upper();
    let need = exact_point(&need_iv, what)?;
    if x.lt_dec(&need) {
        return Err(format!(
            "{}: the w-cells end at {}, below min(w_max(c1,{}),8) <= {}",
            what,
            x.to_plain(),
            k,
            need.to_plain()
        ));
    }
    if !ceiling_reached(&x_iv, n1, k, prec) {
        return Err(format!(
            "{}: the w-cells end at {}, and neither x >= {} nor {} sinh(x/2)^2 > {} c1 is certified (min(w_max(c1,{}),{}) may exceed it)",
            what,
            x.to_plain(),
            spec::W_CAP,
            k,
            spec::W_MAX_COEF,
            k,
            spec::W_CAP
        ));
    }
    check_partition(what, &cells, &Dec::zero(), &x)?;
    Ok(WFound { leaves: leaves.len() as u64, max_depth, max_value: max_value.ok_or_else(|| format!("{}: no w-cells", what))? })
}

fn check_slab_range(n0: u64, n1: u64) -> Result<(), String> {
    if !(spec::C_LO_HUNDREDTHS <= n0 && n0 < n1 && n1 <= spec::C_HI_HUNDREDTHS) {
        return Err(format!("ratio slab [{}, {}] hundredths is not inside [22, 10^6] with c0 < c1", n0, n1));
    }
    Ok(())
}

/// 100 c1^3 (K_MAX_COEF c1^3) with c1 = n1/100, as the exact pair
/// (K_MAX_COEF n1^3, 10^6).
fn kmax_num(n1: u64) -> u128 {
    spec::K_MAX_COEF * (n1 as u128) * (n1 as u128) * (n1 as u128)
}

/// What the cover check of one ratio slab found (small sections).
#[derive(Clone, Debug)]
pub struct SmallCover {
    pub n0: u64,
    pub n1: u64,
    pub rank_slabs: u64,
    pub leaves: u64,
    pub stopped: bool,
    pub stop: Option<u128>,
    pub k_end: u128,
    pub max_depth: u32,
    /// The largest upper end of a verified leaf enclosure (`upper_text`).
    pub max_upper: String,
}

/// The cover check of the small sections on one ratio slab.
pub fn check_small_slab(rec: &SmallRec, prec: u32) -> Result<SmallCover, String> {
    check_small_slab_with_max(rec, prec).map(|(c, _)| c)
}

/// As `check_small_slab`, also returning the verified leaf enclosure with the
/// largest upper end.
pub fn check_small_slab_with_max(rec: &SmallRec, prec: u32) -> Result<(SmallCover, Interval), String> {
    let p = prec;
    let (n0, n1) = (rec.slab.n0, rec.slab.n1);
    let label = format!("small sections, c in [{}, {}]", Dec::from_scaled(n0 as u128, 2).to_plain(), Dec::from_scaled(n1 as u128, 2).to_plain());
    check_slab_range(n0, n1).map_err(|e| format!("{}: {}", label, e))?;
    if rec.ranks.is_empty() {
        return Err(format!("{}: no rank slab was tested", label));
    }
    let c0 = ratio(n0 as i64, 100, p);
    let c1 = ratio(n1 as i64, 100, p);
    // the constants of the cell formula on this slab are the stated ones
    let s = SmallSlab::new(n0, n1, p);
    if !same(&s.c0, &c0)
        || !same(&s.c1, &c1)
        || !same(&s.c0_998, &(&spec::C_COS.iv(p) * &c0))
        || !same(&s.sixteen_15, &spec::SMALL_SCALE.iv(p))
        || !same(&s.e_cap, &(&spec::HYP.iv(p) * &c1.exp()))
    {
        return Err(format!("{}: the constants of the cell formula are not the stated .998 c0, 16/15 and .001 e^c1", label));
    }
    // every rank slab follows the stated rule, inside the loop's range
    let km = kmax_num(n1);
    let kmax_ceil = km.div_ceil(1_000_000);
    for r in &rec.ranks {
        let want_hi = (spec::RANK_GROWTH_NUM * r.k_lo).div_ceil(spec::RANK_GROWTH_DEN).min(kmax_ceil + spec::RANK_CAP_PLUS);
        if r.k_hi != want_hi || 1_000_000 * r.k_lo > km {
            return Err(format!("{}: the rank slab [{}, {}] is not one of the stated rule", label, r.k_lo, r.k_hi));
        }
    }
    // the end of the rank range
    let k_end: u128 = match rec.stop {
        Some(ks) => {
            // re-evaluate, outward, with an integer built apart from the mesh's:
            // k_stop c0 > (1/1000) e^{c1}
            let cap = &spec::HYP.iv(p) * &c1.exp();
            if !(&exact_int(ks, p) * &c0).gt(&cap) {
                return Err(format!("{}: the rank loop stopped at k_lo = {} but k_lo c0 > .001 e^c1 is not certified there", label, ks));
            }
            ks
        }
        None => {
            let ke = rec.ranks.iter().map(|r| r.k_hi).max().expect("nonempty");
            // k_end >= 100 c1^3 = K_MAX_COEF n1^3 / 10^6, exactly
            if Dec::from_u128(ke).lt_dec(&Dec::from_scaled(km, 6)) {
                return Err(format!("{}: the rank slabs end at {} < 100 c1^3 and the loop was not stopped", label, ke));
            }
            ke
        }
    };
    let rcells: Vec<Cell> = rec.ranks.iter().map(|r| (Dec::from_u128(r.k_lo), Dec::from_u128(r.k_hi))).collect();
    check_partition(&format!("{}: rank slabs", label), &rcells, &Dec::from_u128(spec::K_MIN), &Dec::from_u128(k_end))?;
    let b = spec::SMALL_BOUND.iv(p);
    let (mut leaves, mut max_depth, mut max_value) = (0u64, 0u32, None::<Interval>);
    for r in &rec.ranks {
        let cell = SmallCell::new(&s, r.k_lo, r.k_hi);
        let ev = |wl: &Interval, wh: &Interval| cell.eval(wl, wh);
        let f = check_w_cells(&format!("{}, k in [{}, {}]: w-cells", label, r.k_lo, r.k_hi), &r.leaves, n1, &c1, r.k_lo, &b, p, &ev)?;
        leaves += f.leaves;
        max_depth = max_depth.max(f.max_depth);
        max_value = larger(max_value, &f.max_value);
    }
    let mv = max_value.expect("nonempty");
    let cov = SmallCover {
        n0,
        n1,
        rank_slabs: rec.ranks.len() as u64,
        leaves,
        stopped: rec.stop.is_some(),
        stop: rec.stop,
        k_end,
        max_depth,
        max_upper: upper_text(&mv),
    };
    Ok((cov, mv))
}

/// What the cover check of one ratio slab found (large sections).
#[derive(Clone, Debug)]
pub struct LargeCover {
    pub n0: u64,
    pub n1: u64,
    pub omega_cells: u64,
    pub leaves: u64,
    pub max_depth: u32,
    /// The largest upper end of a verified leaf enclosure (`upper_text`).
    pub max_upper: String,
}

/// i / OMEGA_DEN as an exact decimal (OMEGA_DEN is a power of two).
fn omega_dec(i: i64) -> Option<Dec> {
    let mut d = spec::OMEGA_DEN;
    let mut e = 0u32;
    while d > 1 && d % 2 == 0 {
        d /= 2;
        e += 1;
    }
    if d != 1 || i < 0 {
        return None;
    }
    Some(Dec::from_scaled((i as u128) * 5u128.pow(e), e))
}

/// The cover check of the large sections on one ratio slab.
pub fn check_large_slab(rec: &LargeRec, prec: u32) -> Result<LargeCover, String> {
    check_large_slab_with_max(rec, prec).map(|(c, _)| c)
}

/// As `check_large_slab`, also returning the verified leaf enclosure with the
/// largest upper end.
pub fn check_large_slab_with_max(rec: &LargeRec, prec: u32) -> Result<(LargeCover, Interval), String> {
    let p = prec;
    let (n0, n1) = (rec.slab.n0, rec.slab.n1);
    let label = format!("large sections, c in [{}, {}]", Dec::from_scaled(n0 as u128, 2).to_plain(), Dec::from_scaled(n1 as u128, 2).to_plain());
    check_slab_range(n0, n1).map_err(|e| format!("{}: {}", label, e))?;
    let ls = LargeSlab::new(n0, n1, p);
    if !same(&ls.c995, &spec::GAP_FLOOR_LOW.iv(p)) || !same(&ls.c998, &spec::GAP_FLOOR_HIGH.iv(p)) {
        return Err(format!("{}: the gap floors are not the stated .995 and .998", label));
    }
    let mut ocells: Vec<Cell> = Vec::with_capacity(rec.cells.len());
    for oc in &rec.cells {
        let w = format!("{}: omega-cell {}", label, oc.i);
        if oc.i < spec::OMEGA_I_FIRST || oc.i > spec::OMEGA_I_LAST {
            return Err(format!("{}: not one of i = {}..{}", w, spec::OMEGA_I_FIRST, spec::OMEGA_I_LAST));
        }
        let (lo, hi) = (exact_point(&oc.om_lo, &w)?, exact_point(&oc.om_hi, &w)?);
        let (want_lo, want_hi) = (omega_dec(oc.i).ok_or("bad omega denominator")?, omega_dec(oc.i + 1).ok_or("bad omega denominator")?);
        if !lo.eq_dec(&want_lo) || !hi.eq_dec(&want_hi) {
            return Err(format!("{}: its ends are not exactly i/{} and (i+1)/{}", w, spec::OMEGA_DEN, spec::OMEGA_DEN));
        }
        ocells.push((lo, hi));
    }
    let olo = omega_dec(spec::OMEGA_I_FIRST).ok_or("bad omega denominator")?;
    let ohi = omega_dec(spec::OMEGA_I_LAST + 1).ok_or("bad omega denominator")?;
    check_partition(&format!("{}: omega-cells", label), &ocells, &olo, &ohi)?;
    let c1 = ratio(n1 as i64, 100, p);
    let b = spec::LARGE_BOUND.iv(p);
    let (mut leaves, mut max_depth, mut max_value) = (0u64, 0u32, None::<Interval>);
    for oc in &rec.cells {
        let cell = LargeCell::new(&ls, oc.i);
        if !same(&cell.om_lo, &oc.om_lo) || !same(&cell.om_hi, &oc.om_hi) {
            return Err(format!("{}: omega-cell {}: the recorded ends are not those of the cell formula", label, oc.i));
        }
        let ev = |wl: &Interval, wh: &Interval| cell.eval(wl, wh).0;
        let f = check_w_cells(&format!("{}, omega-cell [{}/128, {}/128]: w-cells", label, oc.i, oc.i + 1), &oc.leaves, n1, &c1, spec::K_MIN, &b, p, &ev)?;
        leaves += f.leaves;
        max_depth = max_depth.max(f.max_depth);
        max_value = larger(max_value, &f.max_value);
    }
    let mv = max_value.ok_or_else(|| format!("{}: no omega-cells", label))?;
    let cov = LargeCover { n0, n1, omega_cells: rec.cells.len() as u64, leaves, max_depth, max_upper: upper_text(&mv) };
    Ok((cov, mv))
}

/// The ratio slabs that were run tile [lo, hi] (in hundredths). Returns the
/// exact total length (in units of c).
pub fn check_ratio_tiling(slabs: &[(u64, u64)], lo: u64, hi: u64) -> Result<Dec, String> {
    let cells: Vec<Cell> = slabs.iter().map(|&(a, b)| (Dec::from_scaled(a as u128, 2), Dec::from_scaled(b as u128, 2))).collect();
    check_partition("ratio slabs", &cells, &Dec::from_scaled(lo as u128, 2), &Dec::from_scaled(hi as u128, 2))
}
