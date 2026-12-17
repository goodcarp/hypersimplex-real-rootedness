//! The slab certificate on 22 <= c <= 64: the ten inequalities (S1)-(S10)
//! of the copy (C.10, C.17, D.6; `endpoint6.py` lines 13 to 29 in the copy's
//! description), each certified on every cell of a cover of [22, 64].
//!
//! The formulas are those of the copy (C.17 MACHINE, D.6 MACHINE):
//!   cbar = c - 2
//!   eta2 = 1/((c/2)^3 - 1),  eta3 = 1/(cbar^3/8 + cbar^4/81),  etar = 24/cbar^4
//!   err1 = (1 + 1/c) [ log(c-1)/cbar - log((c+1)/(c-1)) ]          (signed)
//!   err2 = 2(2+c) log(1+c/2) eta2
//!   err3 = c^2 eta3 / 2
//!   errr = c(c-1)/expm1(cbar)
//!   loss2 = 9 c^2 eta2 (1+eta2) / (2(2+c)),  loss3 = c^2 eta3 (1+eta3),
//!   lossr = c^2 etar (1+etar)
//! and the checks
//!   (S1) |err1| < 1/10   (S2) err2 < 1/10   (S3) c eta2 < 1/10
//!   (S4) err3 < 1/10     (S5) errr < 1/10   (S6) (c-1)/(c+1) > 3/4
//!   (S7) loss2 < 1/4     (S8) loss3 < 1/4   (S9) lossr < 1/4
//!   (S10) log(c-1) <= cbar/4.
//! Every expression is evaluated once in interval arithmetic with the whole
//! cell as the argument c, so the enclosure contains the value at every c of
//! the cell (no end of the cell is chosen, no monotonicity is used).
//!
//! The cells are carried as exact integers (`cover::Cell`, [lo/512, hi/512]);
//! the interval evaluated is built from those integers, and every accepted
//! cell is recorded. Before `certify_cover` returns, the exact cover check of
//! `cover.rs` runs on the recorded cells; a failure there is a refusal.

use crate::arith::{require, same, Check, Ctx, Refusal, Rel};
use crate::cover::{self, Cell, CoverCheck, Q, DEN};
use crate::domain;
use ivl::Interval;

pub const N_CHECKS: usize = 10;

/// The ten thresholds. `of_copy` gives the copy's, read from the statement of
/// the domain (domain::SLAB_INEQS); the self-test alters one.
/// For (S10) the right side is cbar/4 - bound[9] per cell: bound[9] is the
/// point 0 in the copy (so the right side is exactly cbar/4), and the
/// self-test raises it to see (S10) refuse.
#[derive(Clone)]
pub struct Thresholds {
    pub bound: [(Interval, String); N_CHECKS],
}

impl Thresholds {
    pub fn of_copy(cx: Ctx) -> Thresholds {
        // the value p/q of the statement: cx.int(p) when q = 1 (the point 0 of
        // (S10)), cx.q(p, q) otherwise (1/10, 3/4, 1/4)
        let b = |k: usize| {
            let t = &domain::SLAB_INEQS[k];
            let v = if t.value.1 == 1 { cx.int(t.value.0) } else { cx.q(t.value.0, t.value.1) };
            (v, t.text.to_string())
        };
        Thresholds {
            bound: [
                b(0), // S1
                b(1), // S2
                b(2), // S3
                b(3), // S4
                b(4), // S5
                b(5), // S6
                b(6), // S7
                b(7), // S8
                b(8), // S9
                b(9), // S10: rhs = cbar/4 - 0, per cell
            ],
        }
    }
}

/// The eleven slab quantities at c (a point or a cell), in this order:
/// |err1|, err2, c*eta2, err3, err_r, (c-1)/(c+1), loss2, loss3, loss_r,
/// log(c-1), cbar/4. These are the functions this crate adds for the slab
/// certificate; tests/suite/functions.rs checks them against 60-digit references.
pub const SLAB_QUANTITIES: [&str; 11] = [
    "|err1|", "err2", "c*eta2", "err3", "err_r", "(c-1)/(c+1)", "loss2", "loss3", "loss_r", "log(c-1)", "cbar/4",
];

pub fn slab_values(c: &Interval, cx: Ctx) -> [Interval; 11] {
    let one = cx.int(1);
    let two = cx.int(2);
    let cbar = c - &two;
    let cm1 = c - &one;
    let cp1 = c + &one;
    let half_c = c / &two;

    // eta2 = 1/((c/2)^3 - 1)
    let eta2 = &one / &(&half_c.powi(3) - &one);
    // eta3 = 1/(cbar^3/8 + cbar^4/81)
    let eta3 = &one / &(&(&cbar.powi(3) / &cx.int(8)) + &(&cbar.powi(4) / &cx.int(81)));
    // etar = 24/cbar^4
    let etar = &cx.int(24) / &cbar.powi(4);

    // err1 = (1 + 1/c) [ log(c-1)/cbar - log((c+1)/(c-1)) ]
    let err1 = &(&one + &(&one / c)) * &(&(&cm1.log() / &cbar) - &(&cp1 / &cm1).log());
    // err2 = 2 (2+c) log(1 + c/2) eta2
    let err2 = &(&(&two * &(&two + c)) * &(&one + &half_c).log()) * &eta2;
    // c eta2
    let ceta2 = c * &eta2;
    // err3 = c^2 eta3 / 2
    let c2 = c.powi(2);
    let err3 = &(&c2 * &eta3) / &two;
    // errr = c (c-1) / expm1(cbar)
    let errr = &(c * &cm1) / &cbar.expm1();
    // (c-1)/(c+1)
    let ratio = &cm1 / &cp1;
    // loss2 = 9 c^2 eta2 (1+eta2) / (2 (2+c))
    let loss2 = &(&(&(&cx.int(9) * &c2) * &eta2) * &(&one + &eta2)) / &(&two * &(&two + c));
    // loss3 = c^2 eta3 (1+eta3)
    let loss3 = &(&c2 * &eta3) * &(&one + &eta3);
    // lossr = c^2 etar (1+etar)
    let lossr = &(&c2 * &etar) * &(&one + &etar);
    // (S10) log(c-1) <= cbar/4
    let logcm1 = cm1.log();
    let cbar4 = &cbar / &cx.int(4);
    [err1.abs(), err2, ceta2, err3, errr, ratio, loss2, loss3, lossr, logcm1, cbar4]
}

/// The ten checks on one cell c (an interval).
pub fn checks_on(c: &Interval, cx: Ctx, th: &Thresholds) -> Vec<Check> {
    let [abs_err1, err2, ceta2, err3, errr, ratio, loss2, loss3, lossr, logcm1, cbar4] = slab_values(c, cx);
    let s10_rhs = &cbar4 - &th.bound[9].0;
    let b = &th.bound;
    vec![
        Check::new("(S1)", "|err1|", abs_err1, Rel::Lt, b[0].0.clone(), &b[0].1),
        Check::new("(S2)", "err2 = 2(2+c)log(1+c/2)eta2", err2, Rel::Lt, b[1].0.clone(), &b[1].1),
        Check::new("(S3)", "c*eta2", ceta2, Rel::Lt, b[2].0.clone(), &b[2].1),
        Check::new("(S4)", "err3 = c^2 eta3/2", err3, Rel::Lt, b[3].0.clone(), &b[3].1),
        Check::new("(S5)", "err_r = c(c-1)/expm1(cbar)", errr, Rel::Lt, b[4].0.clone(), &b[4].1),
        Check::new("(S6)", "(c-1)/(c+1)", ratio, Rel::Gt, b[5].0.clone(), &b[5].1),
        Check::new("(S7)", "loss2 = 9c^2 eta2(1+eta2)/(2(2+c))", loss2, Rel::Lt, b[6].0.clone(), &b[6].1),
        Check::new("(S8)", "loss3 = c^2 eta3(1+eta3)", loss3, Rel::Lt, b[7].0.clone(), &b[7].1),
        Check::new("(S9)", "loss_r = c^2 eta_r(1+eta_r)", lossr, Rel::Lt, b[8].0.clone(), &b[8].1),
        Check::new("(S10)", "log(c-1)", logcm1, Rel::Le, s10_rhs, &b[9].1),
    ]
}

/// Per-check record over the whole cover: the extreme end of the left side
/// (largest upper end for < and <=, least lower end for >), the least
/// certified margin, and the cells where they occur.
#[derive(Clone)]
pub struct Extreme {
    pub label: String,
    pub quantity: String,
    pub rel: crate::arith::Rel,
    pub rhs_text: String,
    pub worst_end: Option<Interval>,
    pub worst_cell: String,
    pub least_margin: Option<Interval>,
    pub margin_cell: String,
}

/// What the cover loop counts and records while it runs.
#[derive(Clone, Debug)]
pub struct Tally {
    pub cells: usize,
    pub max_depth: u32,
    pub cells_at_depth: Vec<usize>,
    /// every accepted cell, as exact integers over DEN, in the order accepted
    pub accepted: Vec<Cell>,
}

pub struct CoverResult {
    pub cells: usize,
    pub max_depth: u32,
    pub cells_at_depth: Vec<usize>,
    pub extremes: Vec<Extreme>,
    pub first_lo: Interval,
    pub last_hi: Interval,
    /// every accepted cell, as exact integers over DEN, in the order accepted
    pub accepted: Vec<Cell>,
    /// the first and last slab index the loop ran over (as the loop had them)
    pub slab_range: (i64, i64),
    /// the exact cover check, run on `accepted` before `certify_cover`
    /// returns (not optional: a CoverResult exists only after it passed)
    pub cover_check: CoverCheck,
}

impl CoverResult {
    /// The counts and the record of accepted cells, as the loop left them.
    pub fn tally(&self) -> Tally {
        Tally {
            cells: self.cells,
            max_depth: self.max_depth,
            cells_at_depth: self.cells_at_depth.clone(),
            accepted: self.accepted.clone(),
        }
    }
}

/// Author's subdivision: none (one ball per 1/32 slab). Ours: one interval
/// per 1/32 slab, and only if a slab fails, bisection up to this depth
/// (4 levels beyond the author's 0; reported if ever used).
pub const MAX_EXTRA_DEPTH: u32 = cover::MAX_EXTRA_DEPTH;

/// The interval evaluated for a cell: [lo/DEN, hi/DEN], built from the exact
/// integers. Both ends must be exact points (they are dyadic with at most 16
/// significant bits); otherwise the cell is refused.
pub fn cell_interval(cell: &Cell, cx: Ctx) -> Result<Interval, Refusal> {
    let lo = cx.q(cell.lo, DEN);
    let hi = cx.q(cell.hi, DEN);
    if !lo.is_point() || !hi.is_point() || !lo.lt(&hi) {
        return Err(Refusal::plain(
            "the cover of [22,64]",
            &format!("cell [{}/{}, {}/{}] is not an exact nonempty interval", cell.lo, DEN, cell.hi, DEN),
        ));
    }
    Ok(lo.hull(&hi))
}

pub fn cell_name(c: &Interval) -> String {
    format!("c-cell {}", c.to_decimal_string(12))
}

fn record(ex: &mut [Extreme], cks: &[Check], c: &Interval) {
    for (e, ck) in ex.iter_mut().zip(cks.iter()) {
        let end = match ck.rel {
            Rel::Lt | Rel::Le => ck.lhs.upper(),
            Rel::Gt | Rel::Ge => ck.lhs.lower(),
        };
        let worse = match &e.worst_end {
            None => true,
            Some(w) => match ck.rel {
                Rel::Lt | Rel::Le => w.lt(&end),
                Rel::Gt | Rel::Ge => end.lt(w),
            },
        };
        if worse {
            e.worst_end = Some(end);
            e.worst_cell = cell_name(c);
        }
        let m = ck.margin().lower();
        let smaller = match &e.least_margin {
            None => true,
            Some(lm) => m.lt(lm),
        };
        if smaller {
            e.least_margin = Some(m);
            e.margin_cell = cell_name(c);
        }
    }
}

fn certify_cell(cell: Cell, cx: Ctx, th: &Thresholds, ex: &mut [Extreme], res: &mut Tally) -> Result<(), Refusal> {
    let depth = cell.depth;
    let c = cell_interval(&cell, cx)?;
    // One source for the box evaluated and for the record: the box must be
    // exactly [cell.lo/DEN, cell.hi/DEN], the cell that is recorded below.
    if !same(&c.lower(), &cx.q(cell.lo, DEN)) || !same(&c.upper(), &cx.q(cell.hi, DEN)) {
        return Err(Refusal::plain(
            "the cover of [22,64]",
            &format!("the box evaluated is not the cell [{}/{}, {}/{}] that would be recorded", cell.lo, DEN, cell.hi, DEN),
        ));
    }
    let cks = checks_on(&c, cx, th);
    let mut first_fail: Option<&Check> = None;
    for ck in &cks {
        if !ck.holds() {
            first_fail = Some(ck);
            break;
        }
    }
    match first_fail {
        None => {
            record(ex, &cks, &c);
            res.cells += 1;
            if depth > res.max_depth {
                res.max_depth = depth;
            }
            while res.cells_at_depth.len() <= depth as usize {
                res.cells_at_depth.push(0);
            }
            res.cells_at_depth[depth as usize] += 1;
            res.accepted.push(cell);
            Ok(())
        }
        Some(ck) => {
            if depth >= MAX_EXTRA_DEPTH {
                let mut r = require(&cell_name(&c), ck).unwrap_err();
                r.note = format!("depth {} reached, the limit (author 0, allowed {})", depth, MAX_EXTRA_DEPTH);
                return Err(r);
            }
            // Bisect at the exact midpoint (an integer over DEN below the
            // depth limit; checked).
            let (left, right) = match cell.halves() {
                Some(h) => h,
                None => {
                    let mut r = require(&cell_name(&c), ck).unwrap_err();
                    r.note = "midpoint not on the grid of 1/512; cannot bisect exactly".to_string();
                    return Err(r);
                }
            };
            certify_cell(left, cx, th, ex, res)?;
            certify_cell(right, cx, th, ex, res)
        }
    }
}

/// The cover of [22, 64] by the 1344 closed slabs [i/32, (i+1)/32],
/// i = 704..=2047. The slab ends are exact dyadic points; the function checks
/// exactly that the first slab starts at 22, the last ends at 64, and each
/// slab ends where the next begins, so the union is [22, 64].
pub fn certify_cover(cx: Ctx, th: &Thresholds) -> Result<CoverResult, Refusal> {
    let proto = checks_on(&cx.q(22, 1), cx, th);
    let mut ex: Vec<Extreme> = proto
        .iter()
        .map(|ck| Extreme {
            label: ck.label.clone(),
            quantity: ck.quantity.clone(),
            rel: ck.rel,
            rhs_text: ck.rhs_text.clone(),
            worst_end: None,
            worst_cell: String::new(),
            least_margin: None,
            margin_cell: String::new(),
        })
        .collect();
    let mut res = Tally { cells: 0, max_depth: 0, cells_at_depth: vec![0], accepted: Vec::new() };
    let mut first_lo = cx.int(0);
    let structural = |what: &str| Refusal::plain("the cover of [22,64]", what);
    let (i_first, i_last) = (22 * 32, 64 * 32 - 1); // 704 ..= 2047
    let mut prev_hi: Option<Interval> = None;
    for i in i_first..=i_last {
        let lo = cx.q(i, 32);
        let hi = cx.q(i + 1, 32);
        if !lo.is_point() || !hi.is_point() {
            return Err(structural("slab end not exactly representable"));
        }
        if !lo.lt(&hi) {
            return Err(structural("slab ends out of order"));
        }
        if let Some(p) = &prev_hi {
            // exact equality of two points: neither is below the other
            if p.lt(&lo) || lo.lt(p) {
                return Err(structural("gap or overlap between consecutive slabs"));
            }
        } else {
            let start = cx.int(22);
            if start.lt(&lo) || lo.lt(&start) {
                return Err(structural("first slab does not start at 22"));
            }
            first_lo = lo.clone();
        }
        prev_hi = Some(hi.clone());
        certify_cell(Cell::slab(i), cx, th, &mut ex, &mut res)?;
    }
    let end = cx.int(64);
    let last = prev_hi.unwrap();
    if end.lt(&last) || last.lt(&end) {
        return Err(structural("last slab does not end at 64"));
    }
    let cover_check = check_cover(&res)?;
    Ok(CoverResult {
        cells: res.cells,
        max_depth: res.max_depth,
        cells_at_depth: res.cells_at_depth,
        extremes: ex,
        first_lo,
        last_hi: last,
        accepted: res.accepted,
        slab_range: (i_first, i_last),
        cover_check,
    })
}

/// The exact cover check on the accepted cells (cover.rs), against the
/// STATED domain [domain::C_LO, domain::C_HI] (not against what the loop ran
/// over), plus the count identities: the number of recorded cells equals the
/// number counted, and the counts per depth, each weighted by its width
/// 2^(MAX_EXTRA_DEPTH - d) in units of 1/512, sum to N_SLABS * 2^MAX_EXTRA_DEPTH
/// (the stated length 42).
pub fn check_cover(res: &Tally) -> Result<CoverCheck, Refusal> {
    let refuse = |why: String| Refusal::plain("the cover of [22,64]", &format!("exact cover check failed: {}", why));
    if res.accepted.len() != res.cells {
        return Err(refuse(format!("{} cells recorded but {} counted", res.accepted.len(), res.cells)));
    }
    let by_depth: usize = res.cells_at_depth.iter().sum();
    if by_depth != res.cells {
        return Err(refuse(format!("cells per depth sum to {}, not {}", by_depth, res.cells)));
    }
    let mut units: i128 = 0;
    for (d, n) in res.cells_at_depth.iter().enumerate() {
        if d as u32 > MAX_EXTRA_DEPTH {
            return Err(refuse(format!("a cell at depth {} beyond the limit {}", d, MAX_EXTRA_DEPTH)));
        }
        units += (*n as i128) << (MAX_EXTRA_DEPTH - d as u32);
    }
    let want_units: i128 = (domain::N_SLABS as i128) * (1i128 << MAX_EXTRA_DEPTH);
    if units != want_units {
        return Err(refuse(format!("weighted cell count {} is not {}", units, want_units)));
    }
    cover::verify_cells(&res.accepted, Q::int(domain::C_LO as i128), Q::int(domain::C_HI as i128)).map_err(refuse)
}
