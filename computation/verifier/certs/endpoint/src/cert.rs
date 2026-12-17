//! The certificate driver: every check in the order of the copy, the
//! transcript, and the RESULT line.
//!
//! `certify_with` runs the slab cover (with its exact cover check), the seven
//! gates, the threshold-12 corner and the negative control, and returns the
//! evidence or the first refusal. `Spec::of_copy` is the copy's certificate,
//! read from the statement of the domain (domain.rs); the self-test and the
//! tests alter one field of it to see a refusal through the same path.
//!
//! `close` runs before any CLOSED line: it checks that what the run used and
//! recorded is the whole of what the statement of the domain says, and gives
//! the RESULT fields (cells and depth from the list the cover check verified,
//! least from `least_of`). `run_certificate` is the only maker of a CLOSED
//! line, and it calls `certify` and then `close`.

use crate::arith::{plain_lo, same, show, show_hi, show_lo, Check, Ctx, Refusal, Rel};
use crate::cover::{self, Q};
use crate::domain::{self, Ratio};
use crate::{corner, gates, slabs};
use ivl::Interval;
use std::time::Instant;

/// The unit's name in the RESULT line.
pub const UNIT: &str = "endpoint";

/// The author's precision (C.17 MACHINE: ctx.prec = 100); lower is refused.
pub const AUTHOR_PREC: u32 = 100;

/// The certificates of this unit, as `all` runs them: the transcript
/// endpoint-5 at the author's 100 bits, and the same at 256 bits.
pub const CERTIFICATES: [(&str, u32); 2] = [("endpoint-5", 100), ("endpoint-5-prec256", 256)];

/// The name of the certificate run at `prec` bits.
pub fn certificate_name(prec: u32) -> String {
    match prec {
        100 => "endpoint-5".to_string(),
        p => format!("endpoint-5-prec{}", p),
    }
}

/// The statement's domain, in words, with every number formatted from the
/// statement of the domain (domain.rs). Contains no double quote.
pub fn domain_text() -> String {
    domain::domain_text()
}

/// The value p/q of the statement as the certificate builds it: cx.int(p)
/// when q = 1, cx.q(p, q) otherwise.
pub fn stated(cx: Ctx, r: Ratio) -> Interval {
    if r.1 == 1 {
        cx.int(r.0)
    } else {
        cx.q(r.0, r.1)
    }
}

/// What the certificate is run on. `of_copy` is the copy's.
#[derive(Clone)]
pub struct Spec {
    pub thresholds: slabs::Thresholds,
    /// the point of the gates (64), and its name in refusals ("c = 64")
    pub gate_c: Interval,
    pub gate_c_text: String,
    /// the upper gap whose exponential is r_up (13/5)
    pub upper_gap: Interval,
    /// the gap of the negative control (3/2)
    pub control_gap: Interval,
}

impl Spec {
    pub fn of_copy(cx: Ctx) -> Spec {
        Spec {
            thresholds: slabs::Thresholds::of_copy(cx),
            gate_c: cx.int(domain::GATE_C),
            gate_c_text: format!("c = {}", domain::GATE_C),
            upper_gap: stated(cx, domain::UPPER_GAP),
            control_gap: stated(cx, domain::CONTROL_GAP),
        }
    }
}

pub struct Certified {
    /// what the certificate was run on
    pub spec: Spec,
    pub cover: slabs::CoverResult,
    pub gates: Vec<gates::Gate>,
    pub corner: corner::Corner,
    pub control: Interval,
    pub control_check: Check,
}

/// Run every check; return the evidence or the first refusal. Order as in the
/// copy: slabs (lines 13-29) with the exact cover check, gates (31-37), corner
/// (38-65), then the negative control (67-69).
pub fn certify_with(cx: Ctx, spec: &Spec) -> Result<Certified, Refusal> {
    let cover = slabs::certify_cover(cx, &spec.thresholds)?;
    let gates = gates::gates_at(&spec.gate_c, cx);
    gates::require_gates(&gates, &spec.gate_c_text)?;
    let corner = corner::corner(cx, &spec.upper_gap);
    corner::require_corner(&corner)?;
    let (control, control_check) = corner::negative_control_at(cx, &spec.control_gap);
    corner::require_control(&control_check)?;
    Ok(Certified { spec: spec.clone(), cover, gates, corner, control, control_check })
}

/// The copy's certificate.
pub fn certify(cx: Ctx) -> Result<Certified, Refusal> {
    certify_with(cx, &Spec::of_copy(cx))
}

/// Every certified margin of the certificate, with its label: the least
/// margin over all cells of each of (S1)-(S10), then every gate conjunct,
/// every corner check and the negative control. Each is the point lower end
/// of rhs - lhs (for < and <=) or lhs - rhs (for > and >=), computed from the
/// extreme ends with the subtraction rounded down.
pub fn margins(cert: &Certified) -> Vec<(Interval, String)> {
    let mut v = Vec::new();
    for e in &cert.cover.extremes {
        if let Some(m) = &e.least_margin {
            v.push((m.lower(), e.label.clone()));
        }
    }
    for g in &cert.gates {
        for ck in &g.checks {
            v.push((ck.margin().lower(), ck.label.clone()));
        }
    }
    for ck in &cert.corner.checks {
        v.push((ck.margin().lower(), ck.label.clone()));
    }
    v.push((cert.control_check.margin().lower(), cert.control_check.label.clone()));
    v
}

/// THE least of a list of margins: the first one that no later one is
/// strictly below (an UNDEFINED margin is always taken, so that it cannot be
/// hidden). None for an empty list.
pub fn least_of(ms: &[(Interval, String)]) -> Option<(Interval, String)> {
    let mut best: Option<&(Interval, String)> = None;
    for m in ms {
        let smaller = match best {
            None => true,
            Some((b, _)) => m.0.lt(b) || !m.0.is_finite(),
        };
        if smaller {
            best = Some(m);
        }
    }
    best.cloned()
}

/// The least certified margin over every check of the certificate
/// (`least_of(margins(cert))`), as a point interval that is a lower bound,
/// with the label of the check where it occurs.
pub fn least_margin(cert: &Certified) -> (Interval, String) {
    least_of(&margins(cert)).expect("the certificate has checks")
}

/// What the closing checks established; the RESULT fields come from here.
pub struct Closing {
    /// the number of cells in the list the exact cover check verified
    pub cells: usize,
    /// the largest bisection depth of a cell of that list
    pub depth: u32,
    /// `least_margin`, checked defined and not below 0
    pub least: Interval,
    pub least_label: String,
}

/// THE CLOSING CHECKS, run before a CLOSED line is made. Each failure is a
/// refusal. They check that what the run used and recorded is the whole of
/// what the statement of the domain (domain.rs) says:
/// 1. the certificate was run on the stated specification (thresholds, the
///    gate point, the upper gap, the control gap);
/// 2. the exact cover check verified the stated domain, and the list it
///    verified is the record of accepted cells, cell for cell, in order;
/// 3. the slab loop ran over the stated slab range, from C_LO to C_HI;
/// 4. every slab of the band is covered exactly once by its cells, each
///    cell's width matches its depth, and the counts per depth and the
///    largest depth equal the recorded ones;
/// 5. all ten slab inequalities were recorded over the cover, with the
///    stated relation and threshold;
/// 6. all 16 gate conjuncts of the seven gates, all 19 corner checks and the
///    control are present in order, each holds, and each stated threshold is
///    the one the check used; the corner's recorded inputs (lambda, eps, u0,
///    upper gap) are the stated ones;
/// 7. the least margin is defined and not below 0.
pub fn close(cx: Ctx, cert: &Certified) -> Result<Closing, Refusal> {
    let refuse = |what: String| Refusal::plain("the closing checks", &what);
    let iv = |r: Ratio| stated(cx, r);

    // 1. the specification
    let sp = &cert.spec;
    for (k, t) in domain::SLAB_INEQS.iter().enumerate() {
        let (v, text) = &sp.thresholds.bound[k];
        if !same(v, &iv(t.value)) || text != t.text {
            return Err(refuse(format!("the threshold of {} used ({}) is not the stated {}", t.label, text, t.text)));
        }
    }
    if !same(&sp.gate_c, &cx.int(domain::GATE_C)) || sp.gate_c_text != format!("c = {}", domain::GATE_C) {
        return Err(refuse(format!("the gates were not run at the stated point c = {}", domain::GATE_C)));
    }
    if !same(&sp.upper_gap, &iv(domain::UPPER_GAP)) || !same(&cert.corner.upper_gap, &iv(domain::UPPER_GAP)) {
        return Err(refuse(format!("the upper gap used is not the stated {}", domain::ratio_text(domain::UPPER_GAP))));
    }
    if !same(&sp.control_gap, &iv(domain::CONTROL_GAP)) {
        return Err(refuse(format!("the control gap used is not the stated {}", domain::ratio_text(domain::CONTROL_GAP))));
    }

    // 2. the cover check: the stated domain, and the record of what was accepted
    let cv = &cert.cover;
    let cc = &cv.cover_check;
    let (lo, hi) = (Q::int(domain::C_LO as i128), Q::int(domain::C_HI as i128));
    if cc.domain_lo != lo || cc.domain_hi != hi || cc.total_length != Q::int((domain::C_HI - domain::C_LO) as i128) {
        return Err(refuse(format!(
            "the cover check verified [{}, {}] (length {}), not the stated [{}, {}]",
            cc.domain_lo, cc.domain_hi, cc.total_length, lo, hi
        )));
    }
    let mut record = Vec::with_capacity(cv.accepted.len());
    for c in &cv.accepted {
        match (c.lo_q(), c.hi_q()) {
            (Some(a), Some(b)) => record.push((a, b)),
            _ => return Err(refuse("a recorded cell is not a rational".to_string())),
        }
    }
    if cc.verified != record || cc.cells != record.len() || cv.cells != record.len() {
        return Err(refuse(format!(
            "the cover check verified {} cells that are not the {} cells recorded as accepted ({} counted)",
            cc.verified.len(),
            record.len(),
            cv.cells
        )));
    }

    // 3. the slab loop's range and ends
    if cv.slab_range != (domain::SLAB_FIRST, domain::SLAB_LAST)
        || !same(&cv.first_lo, &cx.int(domain::C_LO))
        || !same(&cv.last_hi, &cx.int(domain::C_HI))
        || (1i64 << cover::SLAB_DEN_LOG2) != domain::SLABS_PER_UNIT
    {
        return Err(refuse(format!(
            "the slab loop ran over i = {}..{}, not the stated {}..{} of [{}, {}] in slabs of 1/{}",
            cv.slab_range.0,
            cv.slab_range.1,
            domain::SLAB_FIRST,
            domain::SLAB_LAST,
            domain::C_LO,
            domain::C_HI,
            domain::SLABS_PER_UNIT
        )));
    }

    // 4. every slab of the band, exactly once; widths, depths and counts
    let w = 1i64 << cover::MAX_EXTRA_DEPTH;
    let mut units = vec![0i64; domain::N_SLABS as usize];
    let mut by_depth = vec![0usize; cover::MAX_EXTRA_DEPTH as usize + 1];
    for c in &cv.accepted {
        if c.depth > cover::MAX_EXTRA_DEPTH || c.hi - c.lo != (w >> c.depth) {
            return Err(refuse(format!("cell [{}, {}]/{} does not have the width of depth {}", c.lo, c.hi, cover::DEN, c.depth)));
        }
        let i = c.lo.div_euclid(w);
        if i < domain::SLAB_FIRST || i > domain::SLAB_LAST || c.hi > (i + 1) * w {
            return Err(refuse(format!("cell [{}, {}]/{} is not inside one slab of the band", c.lo, c.hi, cover::DEN)));
        }
        units[(i - domain::SLAB_FIRST) as usize] += c.hi - c.lo;
        by_depth[c.depth as usize] += 1;
    }
    if let Some(k) = units.iter().position(|&u| u != w) {
        return Err(refuse(format!("slab i = {} is not covered exactly once", domain::SLAB_FIRST + k as i64)));
    }
    let depth = by_depth.iter().rposition(|&n| n > 0).unwrap_or(0) as u32;
    by_depth.truncate(depth as usize + 1);
    let mut recorded = cv.cells_at_depth.clone();
    while recorded.len() > 1 && recorded.last() == Some(&0) {
        recorded.pop();
    }
    if by_depth != recorded || depth != cv.max_depth {
        return Err(refuse(format!(
            "the cells per depth {:?} (largest depth {}) are not the recorded {:?} (largest depth {})",
            by_depth, depth, cv.cells_at_depth, cv.max_depth
        )));
    }

    // 5. the ten slab inequalities
    if cv.extremes.len() != domain::SLAB_INEQS.len() {
        return Err(refuse(format!("{} slab inequalities recorded, not {}", cv.extremes.len(), domain::SLAB_INEQS.len())));
    }
    for (e, t) in cv.extremes.iter().zip(domain::SLAB_INEQS.iter()) {
        let rel = match t.word {
            "below" => Rel::Lt,
            "above" => Rel::Gt,
            _ => Rel::Le,
        };
        if e.label != t.label || e.rel != rel || e.rhs_text != t.text || e.least_margin.is_none() || e.worst_end.is_none() {
            return Err(refuse(format!("the slab inequality {} was not recorded as stated", t.label)));
        }
    }

    // 6. gates, corner, control: every part, each holding, stated thresholds
    let gl: Vec<&str> = cert.gates.iter().flat_map(|g| g.checks.iter().map(|c| c.label.as_str())).collect();
    let numbers: Vec<u32> = cert.gates.iter().map(|g| g.number).collect();
    if gl != domain::GATE_LABELS || numbers != (1..=domain::N_GATES as u32).collect::<Vec<u32>>() {
        return Err(refuse(format!("the gates run are {:?}, not the stated {:?}", gl, domain::GATE_LABELS)));
    }
    for g in &cert.gates {
        for ck in &g.checks {
            if !ck.holds() {
                return Err(refuse(format!("{} does not hold", ck.label)));
            }
            if ck.label == "gate 1c" && !same(&ck.rhs, &iv(domain::GATE_D)) {
                return Err(refuse(format!("d is not the stated {}", domain::ratio_text_unreduced(domain::GATE_D))));
            }
        }
    }
    let want = domain::corner_checks();
    let co = &cert.corner;
    let cl: Vec<&str> = co.checks.iter().map(|c| c.label.as_str()).collect();
    let wl: Vec<&str> = want.iter().map(|w| w.0).collect();
    if cl != wl {
        return Err(refuse(format!("the corner checks run are {:?}, not the stated {:?}", cl, wl)));
    }
    for (ck, (label, value, text)) in co.checks.iter().zip(want.iter()) {
        if !ck.holds() {
            return Err(refuse(format!("{} does not hold", label)));
        }
        if ck.rhs_text != *text || value.map(|v| !same(&ck.rhs, &iv(v))).unwrap_or(false) {
            return Err(refuse(format!("the threshold of {} used ({}) is not the stated {}", label, ck.rhs_text, text)));
        }
    }
    if !same(&co.lam, &cx.int(domain::CORNER_LAMBDA)) || !same(&co.eps, &iv(domain::CORNER_EPS)) || !same(&co.u0, &iv(domain::CORNER_U0)) {
        return Err(refuse(format!("the corner's inputs are not the stated {} with eps = {}", domain::corner_tuple(), domain::ratio_text(domain::CORNER_EPS))));
    }
    let ct = &cert.control_check;
    if ct.label != domain::CONTROL_LABEL || !ct.holds() || !same(&ct.rhs, &cx.int(domain::CONTROL_BOUND)) {
        return Err(refuse("the negative control was not run as stated".to_string()));
    }

    // 7. the least margin
    let (least, least_label) = least_margin(cert);
    if !least.is_finite() || least.lower().lt(&cx.int(0)) {
        return Err(refuse(format!("the least margin ({}) is undefined or below 0", least_label)));
    }
    Ok(Closing { cells: cc.verified.len(), depth, least, least_label })
}

/// The transcript (every line before the RESULT line). Lines 1-2 and the
/// layout are fixed; the cover-check line follows them.
pub fn transcript(cx: Ctx, cert: &Certified, closing: &Closing, secs: f64) -> String {
    let d = 30; // printed significant digits for the corner values
    let mut s = String::new();
    let co = &cert.corner;
    // line 1: the same content as the author's line 1 (this program's format)
    s.push_str(&format!(
        "{} ratio slabs; gaps, nonzero tail, zero, total {} {} {} {} {} {}\n",
        cert.cover.cells_at_depth[0] + cert.cover.cells_at_depth.iter().skip(1).sum::<usize>(),
        show(&co.up, d),
        show(&co.small, d),
        show(&co.lo, d),
        show(&co.tails, d),
        show(&co.zero, d),
        show(&co.total, d)
    ));
    // line 2: the negative control
    s.push_str(&format!(
        "negative control (upper gap {cg} in place of {ug}): 7e^(-{cg})/(1-e^(-{cg})) = {} {} {} certified: the altered upper tail alone exceeds the whole budget\n",
        show(&cert.control, d),
        cert.control_check.rel.symbol(),
        cert.control_check.rhs_text,
        cg = domain::ratio_text(domain::CONTROL_GAP),
        ug = domain::ratio_text(domain::UPPER_GAP),
    ));
    s.push_str("--\n");
    s.push_str(&format!(
        "program: endpoint (blind re-implementation; Rust on ivl/MPFR {}), precision {} bits, outward rounding\n",
        ivl::mpfr_version(),
        cx.prec
    ));
    let cv = &cert.cover;
    s.push_str(&format!(
        "cover: [{}, {}] = slabs [i/{den},(i+1)/{den}], i = {}..{}, ends and adjacency checked exactly; cells accepted {}; cells per depth {:?}; max depth {} (author: 0; bisection fallback allowed to {}, {})\n",
        show_lo(&cv.first_lo, 6),
        show_hi(&cv.last_hi, 6),
        cv.slab_range.0,
        cv.slab_range.1,
        cv.cells,
        cv.cells_at_depth,
        cv.max_depth,
        slabs::MAX_EXTRA_DEPTH,
        if cv.max_depth == 0 { "not used" } else { "USED" },
        den = domain::SLABS_PER_UNIT,
    ));
    s.push_str(&cv.cover_check.line());
    s.push('\n');
    s.push_str("slab inequalities on every cell (extreme end over the cover, outward | certified least margin | cell of the extreme):\n");
    for e in &cv.extremes {
        let end = e.worst_end.as_ref().unwrap();
        let (end_word, end_str) = match e.rel {
            Rel::Lt | Rel::Le => ("largest upper end", show_hi(end, 12)),
            _ => ("least lower end", show_lo(end, 12)),
        };
        let cells = if e.margin_cell == e.worst_cell {
            e.worst_cell.clone()
        } else {
            format!("{} (least margin on {})", e.worst_cell, e.margin_cell)
        };
        s.push_str(&format!(
            "  {:5} {} {} {}: {} {} | margin >= {} | {}\n",
            e.label,
            e.quantity,
            e.rel.symbol(),
            e.rhs_text,
            end_word,
            end_str,
            show_lo(e.least_margin.as_ref().unwrap(), 6),
            cells
        ));
    }
    s.push_str(&format!(
        "gates at c = {}, d = {} (value | relation | threshold | certified margin):\n",
        domain::GATE_C,
        domain::ratio_text_unreduced(domain::GATE_D)
    ));
    for g in &cert.gates {
        for ck in &g.checks {
            s.push_str(&format!(
                "  gate {} {:24} {:9} {} = {} {} {} = {} | margin >= {}\n",
                g.number,
                g.name,
                ck.label,
                ck.quantity,
                show(&ck.lhs, 20),
                ck.rel.symbol(),
                ck.rhs_text,
                show(&ck.rhs, 12),
                show_lo(&ck.margin(), 6)
            ));
        }
    }
    s.push_str(&format!(
        "corner (lambda, c, k, u0) = {}, single evaluations (value | relation | threshold | certified margin):\n",
        domain::corner_tuple()
    ));
    for ck in &co.checks {
        s.push_str(&format!(
            "  {:9} {} = {} {} {} | margin >= {}\n",
            ck.label,
            ck.quantity,
            show(&ck.lhs, 20),
            ck.rel.symbol(),
            ck.rhs_text,
            show_lo(&ck.margin(), 6)
        ));
    }
    s.push_str(&format!(
        "constants of C.15: sqrt(2*2pi e(1+1/780)/(3/4)) = {} < 7; sqrt(2pi e(1+1/780)) = {} < 5\n",
        show(&co.c15_seven, 20),
        show(&co.c15_five, 20)
    ));
    s.push_str(&format!(
        "least margin of the transcript's printed budget: {} - total >= {}\n",
        domain::ratio_text(domain::TOTAL_BOUND),
        show_lo(&(&stated(cx, domain::TOTAL_BOUND) - &co.total.upper()), 8)
    ));
    let (lm, lm_label) = (&closing.least, &closing.least_label);
    s.push_str(&format!(
        "least certified margin of all checks: {} ({}), rounded down\n",
        plain_lo(lm, 10),
        lm_label
    ));
    s.push_str(&format!("seconds: {:.3}\n", secs));
    s
}

/// The closing line of a certificate that closed: cells and depth from the
/// list the cover check verified, least from `least_of` (all via `close`),
/// the domain text formatted from the statement of the domain.
pub fn result_closed(name: &str, closing: &Closing, prec: u32) -> String {
    format!(
        "RESULT unit={} certificate={} status=CLOSED cells={} depth={} least={} prec={} domain=\"{}\"",
        UNIT,
        name,
        closing.cells,
        closing.depth,
        plain_lo(&closing.least, 10),
        prec,
        crate::arith::one_line(&domain_text())
    )
}

/// The closing line of a certificate that was refused.
pub fn result_refused(name: &str, reason: &str) -> String {
    format!(
        "RESULT unit={} certificate={} status=REFUSED reason=\"{}\"",
        UNIT,
        name,
        crate::arith::one_line(reason)
    )
}

/// What one certificate run produced, as plain strings (so that it can be
/// passed from the worker thread: MPFR values cannot leave their thread).
#[derive(Clone, Debug)]
pub struct Report {
    pub name: String,
    pub prec: u32,
    /// every line before the RESULT line
    pub transcript: String,
    /// the RESULT line (without a line break)
    pub result_line: String,
    pub cells: usize,
    pub max_depth: u32,
}

/// Run the copy's certificate at `prec` bits, run the closing checks, and
/// render it. The only maker of a CLOSED line.
pub fn run_certificate(name: &str, prec: u32) -> Result<Report, Refusal> {
    let cx = Ctx { prec };
    let t0 = Instant::now();
    let cert = certify(cx)?;
    let closing = close(cx, &cert)?;
    let secs = t0.elapsed().as_secs_f64();
    Ok(Report {
        name: name.to_string(),
        prec,
        transcript: transcript(cx, &cert, &closing, secs),
        result_line: result_closed(name, &closing, prec),
        cells: closing.cells,
        max_depth: closing.depth,
    })
}
