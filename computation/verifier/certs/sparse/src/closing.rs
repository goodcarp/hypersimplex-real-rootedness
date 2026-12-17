//! The closing of a run: what must hold before CLOSED is printed, and how the
//! RESULT line is assembled. Nothing here takes part in accepting a cell; every
//! function either refuses or formats.
//!
//! - `check_mesh_constants`, `check_gate_constants`: the constants the meshes,
//!   the slab rule and the gates used equal the ones stated in `spec.rs`.
//! - `check_complete`: what ran is the whole of what the domain says (every
//!   ratio slab of the stated rule, in both meshes, exactly once; every omega
//!   cell; every gate and the identity).
//! - `least_margin`: the one function that gives `least`.
//! - `result_line`, `domain_text`: the RESULT line, from the records the cover
//!   check verified and from `spec.rs`.
//! - `all_exit_code`: the exit status of `sparse all`.

use crate::cover::{LargeCover, SmallCover};
use crate::gates::GateReport;
use crate::large::{LargeCell, LargeSlab};
use crate::num::{b_ang, first_end, ratio};
use crate::spec::{self, c_text};
use crate::{large, slabs, small};
use ivl::Interval;

/// True iff a and b are the same interval (same two ends).
pub fn same(a: &Interval, b: &Interval) -> bool {
    a.encloses(b) && b.encloses(a)
}

/// The ratio slabs of the stated rule, computed here from `spec.rs` alone
/// (c0 = 22; while c0 < 10^6: c1 = min(10^6, ceil(103 c0)/100)), in hundredths.
pub fn expected_slabs() -> Vec<(u64, u64)> {
    let mut v = Vec::new();
    let mut n0 = spec::C_LO_HUNDREDTHS;
    while n0 < spec::C_HI_HUNDREDTHS {
        // ceil(103 c0) with c0 = n0/100 is ceil(103 n0 / 100), which is 100 c1
        let n1 = (spec::SLAB_RULE_PERCENT * n0).div_ceil(100).min(spec::C_HI_HUNDREDTHS);
        if n1 <= n0 {
            break;
        }
        v.push((n0, n1));
        n0 = n1;
    }
    v
}

/// The constants inside the meshes' formulas and the slab rule equal the
/// stated ones (at this precision).
pub fn check_mesh_constants(prec: u32) -> Result<(), String> {
    let p = prec;
    if slabs::C_START_HUNDREDTHS != spec::C_LO_HUNDREDTHS || slabs::C_END_HUNDREDTHS != spec::C_HI_HUNDREDTHS {
        return Err("the slab rule's ratio range is not the stated [22, 10^6]".into());
    }
    if !same(&small::mesh_threshold(p), &spec::SMALL_BOUND.iv(p)) {
        return Err("the small mesh's threshold is not the stated .45".into());
    }
    if !same(&large::mesh_threshold(p), &spec::LARGE_BOUND.iv(p)) {
        return Err("the large mesh's threshold is not the stated 1/4".into());
    }
    // the gap floors and where the large cell formula switches between them,
    // on the first ratio slab at w = 1
    let (n0, n1) = expected_slabs()[0];
    let ls = LargeSlab::new(n0, n1, p);
    if !same(&ls.c995, &spec::GAP_FLOOR_LOW.iv(p)) || !same(&ls.c998, &spec::GAP_FLOOR_HIGH.iv(p)) {
        return Err("the large mesh's gap floors are not the stated .995 and .998".into());
    }
    let w = Interval::one(p);
    let low = |i: i64| -> Interval {
        let inv = ratio(spec::OMEGA_DEN, spec::OMEGA_DEN - i, p);
        let num = (-(&w * &inv)).expm1();
        let den = (-&w).expm1();
        &spec::GAP_FLOOR_LOW.iv(p) * &(&num / &den).log()
    };
    let high = (&spec::GAP_FLOOR_HIGH.iv(p) * &(-&w).exp()).log1p();
    for i in [spec::OMEGA_I_FIRST, spec::GAP_SPLIT_I - 1, spec::GAP_SPLIT_I, spec::OMEGA_I_LAST] {
        let cell = LargeCell::new(&ls, i);
        if !same(&cell.om_lo, &ratio(i, spec::OMEGA_DEN, p)) || !same(&cell.om_hi, &ratio(i + 1, spec::OMEGA_DEN, p)) {
            return Err(format!("the large mesh's omega-cell {} is not [{}/{}, {}/{}]", i, i, spec::OMEGA_DEN, i + 1, spec::OMEGA_DEN));
        }
        let (_, gap) = cell.eval(&w, &w);
        let want = if i < spec::GAP_SPLIT_I { low(i) } else { high.clone() };
        if !same(&gap, &want) {
            return Err(format!("the large mesh's gap formula at omega-cell {} is not the stated one (floor .995 below i = 64, .998 from it)", i));
        }
    }
    Ok(())
}

/// The gates are the stated ones: the nineteen inequalities of the copy's
/// table by line, the floors and the budget bound equal to the stated
/// constants, the budget equal to the stated formula, and the identity.
pub fn check_gate_constants(r: &GateReport, prec: u32) -> Result<(), String> {
    let p = prec;
    let lines: Vec<&str> = r.gates.iter().map(|g| g.line).collect();
    if lines != spec::GATE_LINES {
        return Err(format!("the gates run ({} of them, lines {:?}) are not the nineteen of F.22", lines.len(), lines));
    }
    if !r.identity_ok {
        return Err("the identity of line 57 did not hold".into());
    }
    let want = |stmt: &str, c: spec::Rat| -> Result<(), String> {
        let g = r.gates.iter().find(|g| g.statement.starts_with(stmt)).ok_or_else(|| format!("gate '{}' is missing", stmt))?;
        if !same(&g.threshold, &c.iv(p)) {
            return Err(format!("gate '{}' is compared with {} instead of the stated {}", stmt, g.threshold_text, c.text()));
        }
        Ok(())
    };
    want("cos(pi/61)", spec::C_COS)?;
    want("cos(pi/33)", spec::GAP_FLOOR_LOW)?;
    want("cos(pi/65)", spec::GAP_FLOOR_HIGH)?;
    want("budget", spec::BUDGET_BOUND)?;
    let one = Interval::one(p);
    let b12 = b_ang(&spec::BUDGET_OMEGA_K.iv(p));
    let b21 = b_ang(&spec::BUDGET_OMEGA_L.iv(p));
    let large = &(&one + &b21) * &spec::BUDGET_DELTA.iv(p).expm1();
    let budget = &(&b12 + &large) + &spec::BUDGET_TAIL.iv(p);
    if !same(&budget, &r.budget) {
        return Err("the budget computed by the gates is not B_ang(12.01) + (1 + B_ang(21)) expm1(.45) + 1/18".into());
    }
    Ok(())
}

/// What the cover check verified, and the gates that ran.
#[derive(Clone, Debug, Default)]
pub struct Verified {
    pub small: Vec<SmallCover>,
    pub large: Vec<LargeCover>,
    pub gate_lines: Vec<String>,
    pub identity_ok: bool,
}

impl Verified {
    pub fn small_cells(&self) -> u64 {
        self.small.iter().map(|s| s.leaves).sum()
    }
    pub fn large_cells(&self) -> u64 {
        self.large.iter().map(|s| s.leaves).sum()
    }
    pub fn cells(&self) -> u64 {
        self.small_cells() + self.large_cells()
    }
    pub fn depth(&self) -> u32 {
        self.small.iter().map(|s| s.max_depth).chain(self.large.iter().map(|s| s.max_depth)).max().unwrap_or(0)
    }
    pub fn rank_slabs(&self) -> u64 {
        self.small.iter().map(|s| s.rank_slabs).sum()
    }
    pub fn omega_cells(&self) -> u64 {
        self.large.iter().map(|s| s.omega_cells).sum()
    }
    pub fn stops(&self) -> Vec<u128> {
        self.small.iter().filter_map(|s| s.stop).collect()
    }
}

/// What ran is the whole of what the domain says: both meshes on every ratio
/// slab of the stated rule, exactly once and in order; every omega-cell of
/// every slab; the nineteen gates and the identity. (Inside each slab, every
/// rank of the range and every w-cell were verified by the cover check.)
pub fn check_complete(v: &Verified) -> Result<(), String> {
    let want = expected_slabs();
    let got_s: Vec<(u64, u64)> = v.small.iter().map(|s| (s.n0, s.n1)).collect();
    let got_l: Vec<(u64, u64)> = v.large.iter().map(|s| (s.n0, s.n1)).collect();
    if got_s != want {
        return Err(format!("the small sections ran on {} ratio slabs, not on the {} slabs of the stated rule", got_s.len(), want.len()));
    }
    if got_l != want {
        return Err(format!("the large sections ran on {} ratio slabs, not on the {} slabs of the stated rule", got_l.len(), want.len()));
    }
    for s in &v.small {
        if s.rank_slabs == 0 || s.leaves < s.rank_slabs {
            return Err(format!("small sections, slab [{}, {}]: no verified cover", s.n0, s.n1));
        }
    }
    let n_omega = (spec::OMEGA_I_LAST - spec::OMEGA_I_FIRST + 1) as u64;
    for l in &v.large {
        if l.omega_cells != n_omega || l.leaves < n_omega {
            return Err(format!("large sections, slab [{}, {}]: {} omega-cells verified, not {}", l.n0, l.n1, l.omega_cells, n_omega));
        }
    }
    let lines: Vec<&str> = v.gate_lines.iter().map(|s| s.as_str()).collect();
    if lines != spec::GATE_LINES {
        return Err(format!("{} gates ran, not the nineteen of F.22", lines.len()));
    }
    if !v.identity_ok {
        return Err("the identity of line 57 was not certified".into());
    }
    Ok(())
}

/// `least` is the smallest lower end over the margins of everything the
/// certificate certifies: the small mesh's .45 - (largest delta_cell), the
/// large mesh's 1/4 - (largest base_cell), and for each of the nineteen gates
/// threshold - value (for <) or value - threshold (for >). It takes exactly
/// those 2 + 19 margins, in any order, and returns the index of the least and
/// its lower end; Err if the count is wrong or the least is not certified > 0.
pub fn least_margin(margins: &[Interval]) -> Result<(usize, Interval), String> {
    let want = 2 + spec::GATE_LINES.len();
    if margins.len() != want {
        return Err(format!("least: {} margins given, not the {} of the two meshes and the nineteen gates", margins.len(), want));
    }
    let mut best: Option<(usize, Interval)> = None;
    for (i, m) in margins.iter().enumerate() {
        if m.is_undefined() {
            return Err(format!("least: margin {} is UNDEFINED", i));
        }
        let lo = m.lower();
        best = match best {
            Some((j, b)) if !lo.lt(&b) => Some((j, b)),
            _ => Some((i, lo)),
        };
    }
    let (i, l) = best.expect("nonempty");
    if !l.gt(&Interval::zero(l.prec())) {
        return Err("least: the least margin is not certified positive".into());
    }
    Ok((i, l))
}

/// The statement's domain, in words: the numbers from `spec.rs`, the counts
/// from the verified records.
pub fn domain_text(v: &Verified) -> String {
    let stops = v.stops();
    let hyp = spec::HYP.text();
    let stops_txt = if stops.is_empty() {
        "no rank-loop stop".to_string()
    } else {
        format!(
            "rank loop stopped where k_lo c0 > {} e^c1 is certified, at k_lo = {}",
            hyp,
            stops.iter().map(|k| k.to_string()).collect::<Vec<_>>().join(", ")
        )
    };
    let (clo, chi) = (c_text(spec::C_LO_HUNDREDTHS), c_text(spec::C_HI_HUNDREDTHS));
    let (olo, ohi) = spec::omega_range_text();
    let km = spec::K_MAX_COEF;
    let n_gates = v.gate_lines.len();
    format!(
        "c in [{clo}, {chi}] in {} closed ratio slabs [c0, c1], c1 = min({chi}, ceil({} c0)/100); \
small sections (F.12): integer ranks {kmin} <= k <= {km} c^3 with c k e^-c <= {hyp}, in {} closed rank slabs [k_lo, min(ceil({} k_lo/{}), ceil({km} c1^3) + {})] ({}), \
0 <= w <= min({wc}, 2 asinh(sqrt({wm}c/k))), {} w-cells, delta_cell < {} with C_cos = {}; \
large sections (F.16): every integer rank k >= {kmin}, omega in [{olo}, {ohi}] in {} cells [i/{od}, (i+1)/{od}] (i = {}..{} in each ratio slab), \
0 <= w <= min({wc}, 2 asinh(sqrt({wm}c/{kmin}))), {} w-cells, base_cell < {} with gap floors {} (i < {split}) and {} (i >= {split}); \
gates (F.22): budget B_ang({}) + (1 + B_ang({})) expm1({}) + {} < {}, {} further fixed-number inequalities, and (8/4^5)(5 - 4/4)/(1 - 1/4)^2 = {} exactly; \
not checked by this program (hand arguments of the copy): c >= {chi} (F.13, F.17, carried from the gates at c = {chi} by derivative signs), \
k >= {km} c^3 (F.14), w >= {wc} (F.18 to F.20, carried from varpi = 5 by monotonicity), \
and the adverse-end and lemma steps (F.1 to F.11, F.15) that turn these cell bounds into F-T",
        v.small.len(),
        spec::SLAB_RULE_PERCENT,
        v.rank_slabs(),
        spec::RANK_GROWTH_NUM,
        spec::RANK_GROWTH_DEN,
        spec::RANK_CAP_PLUS,
        stops_txt,
        v.small_cells(),
        spec::SMALL_BOUND.text(),
        spec::C_COS.text(),
        v.omega_cells(),
        spec::OMEGA_I_FIRST,
        spec::OMEGA_I_LAST,
        v.large_cells(),
        spec::LARGE_BOUND.text(),
        spec::GAP_FLOOR_LOW.text(),
        spec::GAP_FLOOR_HIGH.text(),
        spec::BUDGET_OMEGA_K.text(),
        spec::BUDGET_OMEGA_L.text(),
        spec::BUDGET_DELTA.text(),
        spec::BUDGET_TAIL.text(),
        spec::BUDGET_BOUND.text(),
        n_gates.saturating_sub(1),
        spec::BUDGET_TAIL.text(),
        kmin = spec::K_MIN,
        km = km,
        hyp = hyp,
        wc = spec::W_CAP,
        wm = spec::W_MAX_COEF,
        od = spec::OMEGA_DEN,
        split = spec::GAP_SPLIT_I,
        clo = clo,
        chi = chi,
        olo = olo,
        ohi = ohi,
    )
}

/// The `least` field: the lower end of the least margin, printed rounded
/// down to 10 significant digits.
pub fn least_text(least: &Interval) -> String {
    first_end(&least.to_decimal_string(10))
}

/// The CLOSED RESULT line: cells and depth from the verified records, least
/// from `least_margin`, the domain from `domain_text`.
pub fn result_line(v: &Verified, least: &Interval, prec: u32) -> String {
    format!(
        "RESULT unit={} certificate={} status=CLOSED cells={} depth={} least={} prec={} domain=\"{}\"",
        spec::UNIT,
        spec::CERTIFICATE,
        v.cells(),
        v.depth(),
        least_text(least),
        prec,
        domain_text(v)
    )
}

/// The status of one certificate of `sparse all`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Status {
    Closed,
    /// Refused or aborted, with its exit code.
    Refused(i32),
    /// A partial run (never produced by `all`; not a closing).
    Partial,
}

/// The exit status of `sparse all`: 0 only if the list is not empty and every
/// certificate closed; otherwise the code of the first one that did not
/// close (3, aborted, if that code is 0 or the run was partial).
pub fn all_exit_code(statuses: &[Status]) -> i32 {
    if statuses.is_empty() {
        return crate::driver::EXIT_ABORTED;
    }
    for s in statuses {
        match *s {
            Status::Closed => {}
            Status::Refused(c) if c != 0 => return c,
            Status::Refused(_) | Status::Partial => return crate::driver::EXIT_ABORTED,
        }
    }
    0
}
