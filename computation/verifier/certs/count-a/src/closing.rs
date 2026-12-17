//! The closing of a certificate, and its RESULT line.
//!
//! Every part of a certificate that has run (a single evaluation, or one
//! orientation of a cover or of the analytic slabs) leaves one `PartRecord`.
//! A cover's record can only be made by `rect_record`, `sec_record` or
//! `slab_record`, which run the exact cover check (`tiling.rs`) themselves on
//! the list of accepted cells and refuse when it fails; the record's cell
//! count, depth and least margin are computed from that verified list. The
//! record's key names the part, its orientation and the constants the check
//! (and the step) used, formatted by the `*_key` functions below.
//!
//! `close` then compares the records with the parts the statement requires
//! (`LowSpec::parts`, `HighSpec::parts`, built from the same `*_key` functions
//! applied to the constants of `spec.rs`): every required part exactly once,
//! nothing else. Only then are cells, depth and least formed, and the least
//! must be positive. `result_closed` assembles the RESULT line from that
//! summary alone. `exit_code` gives the exit code of a run from the list of
//! the certificates' statuses.

use crate::cover::{refuse, CellDesc, CoverResult, Refusal};
use crate::num::{dec_cmp, least_of, Margin};
use crate::q::Q;
use crate::rect::Rect;
use crate::secant::Sec;
use crate::single::{E11Params, RowE6, Single};
use crate::spec::{Domain2, SecSpec};
use crate::tiling;
use std::io::Write;

pub const UNIT: &str = "count-a";

/// Which part, which orientation (None for a single evaluation), and the
/// constants it was run and checked with.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PartKey {
    pub part: String,
    pub orientation: Option<bool>,
    pub constants: String,
}

impl PartKey {
    pub fn single(part: &str, constants: String) -> PartKey {
        PartKey { part: part.to_string(), orientation: None, constants }
    }
    pub fn cover(part: &str, rev: bool, constants: String) -> PartKey {
        PartKey { part: part.to_string(), orientation: Some(rev), constants }
    }
    pub fn text(&self) -> String {
        let o = match self.orientation {
            None => String::new(),
            Some(false) => " forward".to_string(),
            Some(true) => " reversed".to_string(),
        };
        format!("{}{} ({})", self.part, o, self.constants)
    }
}

/// What one part proved: its key, the number of accepted cells (or slabs, or
/// 1 for a single evaluation), the largest depth, and its least margin with
/// the place it was certified at.
#[derive(Clone, Debug)]
pub struct PartRecord {
    pub key: PartKey,
    pub cells: u64,
    pub depth: u32,
    pub least: (Margin, String),
}

// ------------------------------------------------------------------ keys

pub fn rect_key(dom: &Domain2, thr: Q) -> String {
    format!("[{},{}] x [{},{}], threshold {}", dom.cl, dom.ch, dom.il, dom.ih, thr)
}

pub fn sec_key(sp: &SecSpec) -> String {
    let cells: Vec<String> = sp.cells.iter().map(|c| format!("[{},{}] m={}", c.cl, c.ch, c.m)).collect();
    format!(
        "cells {}; j_act {:?}; lambda0 {}; prefactor {}; first two {}; threshold {}",
        cells.join(" "),
        sp.js,
        sp.lam0,
        sp.pref,
        sp.first_two,
        sp.thr
    )
}

pub fn slab_key(lo: Q, hi: Q, w: Q, thr: Q) -> String {
    format!("[{},{}] in slabs of width {}, threshold {}", lo, hi, w, thr)
}

pub fn e1_key(n: i64, z: Q, pm_thr: Q, pref_thr: Q) -> String {
    format!("n {}, z {}, point mass < {}, prefactor < {}", n, z, pm_thr, pref_thr)
}

pub fn e11_key(p: &E11Params, thr: Q) -> String {
    format!("c0 {}, lambda0 {}, eps {}, p* {}, looser trig {}, budget < {}", p.c0, p.lam0, p.eps, p.pstar, p.loose, thr)
}

pub fn e6_key(r: &RowE6) -> String {
    format!(
        "n_fl {}, z_fl {}, v* {}, beta_lo {}, s_max {}/100, low > {}, p* {}",
        r.nfl, r.zfl, r.vstar, r.beta_lo, r.smax_hundredths, r.low_floor, r.pstar
    )
}

// --------------------------------------------------------------- records

fn check_refusal(what: &str, e: String) -> Refusal {
    refuse(what, "cover check", e)
}

/// The common part of a cover's record: the driver's counts must agree with
/// the verified list, and cells, depth and least come from that list.
fn cover_summary<J: CellDesc>(what: &str, r: &CoverResult<J>) -> Result<(u64, u32, (Margin, String)), Refusal> {
    if r.cells.len() as u64 != r.leaves || r.margins.len() != r.cells.len() {
        return Err(check_refusal(
            what,
            format!("the driver counted {} leaves, listed {} cells and {} margins", r.leaves, r.cells.len(), r.margins.len()),
        ));
    }
    let depth = r.cells.iter().map(|c| c.depth()).max().unwrap_or(0);
    let least = least_of(r.cells.iter().zip(r.margins.iter()).map(|(c, m)| (m.clone(), c.desc())))
        .ok_or_else(|| check_refusal(what, "no accepted cell".into()))?;
    Ok((r.cells.len() as u64, depth, least))
}

/// A 2-D cover of `dom` in orientation `rev`, accepted against `thr`: the
/// exact cover check is run here, and a failure is a refusal. Returns the
/// record and the check's description.
pub fn rect_record(part: &str, what: &str, dom: &Domain2, thr: Q, rev: bool, r: &CoverResult<Rect>) -> Result<(PartRecord, String), Refusal> {
    let passed = tiling::check_rects(dom, rev, &r.cells).map_err(|e| check_refusal(what, e))?;
    let (cells, depth, least) = cover_summary(what, r)?;
    Ok((PartRecord { key: PartKey::cover(part, rev, rect_key(dom, thr)), cells, depth, least }, passed))
}

/// The secant covers of `sp` in orientation `rev`.
pub fn sec_record(part: &str, what: &str, sp: &SecSpec, rev: bool, r: &CoverResult<Sec>) -> Result<(PartRecord, String), Refusal> {
    let passed = tiling::check_secants(sp, rev, &r.cells).map_err(|e| check_refusal(what, e))?;
    let (cells, depth, least) = cover_summary(what, r)?;
    Ok((PartRecord { key: PartKey::cover(part, rev, sec_key(sp)), cells, depth, least }, passed))
}

/// The analytic slabs of [lo, hi]: they must tile [lo, hi], each of width w,
/// with one margin recorded per slab.
pub fn slab_record(
    part: &str,
    what: &str,
    lo: Q,
    hi: Q,
    w: Q,
    thr: Q,
    rev: bool,
    slabs: &[(Q, Q)],
    margins: &[(Margin, String)],
) -> Result<(PartRecord, String), Refusal> {
    let passed = tiling::check_intervals(lo, hi, slabs).map_err(|e| check_refusal(what, e))?;
    if let Some(&(a, b)) = slabs.iter().find(|&&(a, b)| b - a != w) {
        return Err(check_refusal(what, format!("slab [{}, {}] is not of width {}", a, b, w)));
    }
    if margins.len() != slabs.len() {
        return Err(check_refusal(what, format!("{} slabs but {} margins", slabs.len(), margins.len())));
    }
    let least = least_of(margins.iter().cloned()).ok_or_else(|| check_refusal(what, "no slab".into()))?;
    Ok((PartRecord { key: PartKey::cover(part, rev, slab_key(lo, hi, w, thr)), cells: slabs.len() as u64, depth: 0, least }, passed))
}

/// A single evaluation with its gates (every gate passed, or it would have
/// refused). `label` names it in the least margin's place.
pub fn single_record(part: &str, constants: String, s: &Single, label: &str) -> Result<PartRecord, Refusal> {
    let least = least_of(s.gates.iter().map(|g| (Margin::of(&g.margin), format!("{}: gate {}", label, g.name))))
        .ok_or_else(|| refuse(label, "single evaluation", "no gate was evaluated"))?;
    Ok(PartRecord { key: PartKey::single(part, constants), cells: 1, depth: 0, least })
}

// ---------------------------------------------------------------- closing

/// What a closed certificate reports.
#[derive(Clone, Debug)]
pub struct Closed {
    pub cells: u64,
    pub depth: u32,
    pub least: Margin,
    pub at: String,
}

/// Compares what ran with what the statement requires and forms the RESULT
/// fields. Err (in plain words) unless every required part was run exactly
/// once, with the stated constants, and nothing else was run, and the least
/// margin is positive.
pub fn close(required: &[PartKey], records: &[PartRecord]) -> Result<Closed, String> {
    if required.is_empty() {
        return Err("the statement requires no part".into());
    }
    for (i, k) in required.iter().enumerate() {
        if required[..i].contains(k) {
            return Err(format!("the statement names the part {} twice", k.text()));
        }
        let n = records.iter().filter(|r| &r.key == k).count();
        if n != 1 {
            return Err(format!("the part {} of the statement was run {} times, not once", k.text(), n));
        }
    }
    if let Some(r) = records.iter().find(|r| !required.contains(&r.key)) {
        return Err(format!("the part {} is not a part of the statement", r.key.text()));
    }
    let mut cells: u64 = 0;
    let mut depth = 0;
    for r in records {
        cells = cells.checked_add(r.cells).ok_or("the cell count overflows")?;
        depth = depth.max(r.depth);
    }
    let (least, at) = least_of(records.iter().map(|r| r.least.clone())).ok_or("no certified margin was recorded")?;
    // Every accepted cell and gate passed a definite comparison, so the lower
    // end of every margin must be positive; one that is not means an
    // acceptance test that is wrong.
    if dec_cmp(&least.key, "0") != std::cmp::Ordering::Greater {
        return Err(format!("an accepted cell or gate has a margin that is not positive ({} at {})", least.shown, at));
    }
    Ok(Closed { cells, depth, least, at })
}

// ------------------------------------------------------------ RESULT lines

/// Plain words for a RESULT field: no double quotes, no line breaks.
pub fn plain(s: &str) -> String {
    s.replace('"', "'").replace(['\n', '\r'], " ")
}

pub fn result_closed(cert: &str, c: &Closed, prec: u32, domain: &str) -> String {
    format!(
        "RESULT unit={} certificate={} status=CLOSED cells={} depth={} least={} prec={} domain=\"{}\"",
        UNIT,
        cert,
        c.cells,
        c.depth,
        c.least.shown,
        prec,
        plain(domain)
    )
}

pub fn result_refused(cert: &str, reason: &str) -> String {
    format!("RESULT unit={} certificate={} status=REFUSED reason=\"{}\"", UNIT, cert, plain(reason))
}

// ------------------------------------------------------------- exit code

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Status {
    Closed,
    Refused,
    /// a partial run (--only): no RESULT line, not a certificate
    Partial,
}

/// The exit code of `low`, `high` or `all` from the statuses of the
/// certificates run: 0 only if at least one ran and every one closed; 2 if
/// any refused (or none ran); otherwise 1 (a partial run).
pub fn exit_code(statuses: &[Status]) -> i32 {
    if statuses.is_empty() || statuses.contains(&Status::Refused) {
        2
    } else if statuses.contains(&Status::Partial) {
        1
    } else {
        0
    }
}

// -------------------------------------------------------------- transcript

/// Writes one transcript line and flushes it; false if either failed (the
/// caller then refuses the certificate whose line it was).
pub fn write_line<W: Write>(w: &mut W, s: &str) -> bool {
    writeln!(w, "{}", s).is_ok() && w.flush().is_ok()
}
