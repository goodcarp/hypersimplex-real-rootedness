//! The closing checks of both certificates and the assembly of the RESULT
//! line. They run after every gate, the cover checks and the reference check
//! have passed, and before anything is printed. They only refuse: nothing here
//! changes an enclosure, a comparison, a threshold or a subdivision.
//!
//! The statement check verifies the records of the run against the statement
//! of the domain (domain.rs), not against the list of what happened to run:
//!   - the constants of the statement agree with each other (domain::self_check);
//!   - the bands: exactly the stated bands [i/2, (i+1)/2], i = 4..11, each once,
//!     in order; each record's ends are the stated ends; G was evaluated at the
//!     very point the record names (v_lo) and the radius was built from the very
//!     point the record names (v_hi), compared as intervals; each band's gate
//!     'd5.band<i>.gap' is in the log exactly once (so every listed band was
//!     evaluated, and every evaluated band is listed);
//!   - the wave sums: exactly the stated three, by name, with the stated start
//!     indices and the stated tail index;
//!   - the constants that the formulas write as literals (sqrt(d_min) = 30, the
//!     bound 4 of |a| <= 4 sqrt n) and H_J, e0, U, Y: the noted quantities that
//!     contain them are recomputed from the statement and must meet the
//!     program's enclosures;
//!   - density-tail-5: the final bounds are gated with the stated thresholds.
//!
//! The RESULT line: cells and depth come from the list of corners the
//! statement check verified (one corner, depth 0, no subdivision); least,
//! the gate list and the gate and guard counts all come from the one log the
//! line is assembled from (`result_line`), so they cannot be taken from
//! different runs.

use crate::cover::{BandRecord, Q};
use crate::density::DensityBalls;
use crate::domain::{self, A_OVER_SQRT_N, C_MIN, D_MIN, SQRT_D_MIN, U_CUT, WAVES, WAVE_TAIL_FROM, Y_CUT};
use crate::funcs::Ctx;
use crate::gates::{lower_text, GateRecord, Log};
use crate::refcheck::meets;
use ivl::Interval as I;

/// What the closing check verified: the corners evaluated, the depth of each
/// (0: no subdivision), and how many bands and wave sums were checked.
#[derive(Clone, Debug)]
pub struct Verified {
    pub corners: Vec<(i64, i64, i64)>,
    pub depths: Vec<usize>,
    pub bands: usize,
    pub waves: usize,
}

impl Verified {
    pub fn cells(&self) -> usize {
        self.corners.len()
    }
    pub fn depth(&self) -> usize {
        self.depths.iter().copied().max().unwrap_or(0)
    }
}

/// The same interval (same two endpoints).
fn same(a: &I, b: &I) -> bool {
    a.encloses(b) && b.encloses(a)
}

/// The same rational (both denominators positive).
fn q_eq(a: Q, b: Q) -> bool {
    a.1 > 0 && b.1 > 0 && (a.0 as i128) * (b.1 as i128) == (b.0 as i128) * (a.1 as i128)
}

fn the_note<'a>(log: &'a Log, key: &str) -> Result<&'a I, String> {
    let v: Vec<&I> = log.notes.iter().filter(|n| n.key == key).map(|n| &n.value).collect();
    if v.len() != 1 {
        return Err(format!("the quantity {} is noted {} times, not once", key, v.len()));
    }
    Ok(v[0])
}

fn the_gate<'a>(log: &'a Log, key: &str) -> Result<&'a GateRecord, String> {
    let v: Vec<&GateRecord> = log.records.iter().filter(|r| r.key == key).collect();
    if v.len() != 1 {
        return Err(format!("the gate {} is in the log {} times, not once", key, v.len()));
    }
    if v[0].is_guard {
        return Err(format!("{} is a guard, not a gate", key));
    }
    Ok(v[0])
}

fn must_meet(what: &str, program: &I, stated: &I) -> Result<(), String> {
    if meets(program, stated) {
        Ok(())
    } else {
        Err(format!(
            "{}: the program's enclosure {} and the value from the statement of the domain {} differ",
            what,
            program.to_decimal_string(20),
            stated.to_decimal_string(20)
        ))
    }
}

fn check_band(cx: &Ctx, log: &Log, k: usize, want: (i64, Q, Q), r: &BandRecord, pts: &(I, I)) -> Result<(), String> {
    let (i, lo, hi) = want;
    if r.i != i || !q_eq(r.lo, lo) || !q_eq(r.hi, hi) {
        return Err(format!("band {}: the record is band {} [{}/{}, {}/{}], the statement says band {}", k + 1, r.i, r.lo.0, r.lo.1, r.hi.0, r.hi.1, i));
    }
    if !q_eq(r.g_at, lo) || !q_eq(r.rho_at, hi) {
        return Err(format!("band {}: G or the radius is not at the stated end", i));
    }
    if !same(&pts.0, &cx.rat(r.g_at.0, r.g_at.1)) {
        return Err(format!("band {}: G was evaluated at a point other than the record's {}/{}", i, r.g_at.0, r.g_at.1));
    }
    if !same(&pts.1, &cx.rat(r.rho_at.0, r.rho_at.1)) {
        return Err(format!("band {}: the radius was built from a point other than the record's {}/{}", i, r.rho_at.0, r.rho_at.1));
    }
    let g = the_gate(log, &format!("d5.band{}.gap", i))?;
    if g.relation != ">" {
        return Err(format!("band {}: its gate is not a '>' gate", i));
    }
    Ok(())
}

/// The statement check of the density-5 chain (run in both certificates).
pub fn check_density_chain(cx: &Ctx, log: &Log, db: &DensityBalls) -> Result<Verified, String> {
    domain::self_check()?;
    // the bands
    let want = domain::bands();
    if db.band_records.len() != want.len() || db.band_points.len() != want.len() {
        return Err(format!(
            "{} band records and {} evaluated band points, the statement has {} bands",
            db.band_records.len(),
            db.band_points.len(),
            want.len()
        ));
    }
    for (k, ((w, r), pts)) in want.iter().zip(db.band_records.iter()).zip(db.band_points.iter()).enumerate() {
        check_band(cx, log, k, *w, r, pts)?;
    }
    let band_gates = log.records.iter().filter(|r| r.key.starts_with("d5.band") && r.key.ends_with(".gap")).count();
    if band_gates != want.len() {
        return Err(format!("{} band gates in the log, the statement has {} bands", band_gates, want.len()));
    }
    // the wave sums
    if db.wave_records.len() != WAVES.len() {
        return Err(format!("{} wave sums recorded, the statement has {}", db.wave_records.len(), WAVES.len()));
    }
    for (w, (name, start)) in db.wave_records.iter().zip(WAVES.iter()) {
        let full: Vec<i64> = (*start..WAVE_TAIL_FROM).collect();
        if w.name != *name || w.start != *start || w.tail_from != WAVE_TAIL_FROM || w.summed != full {
            return Err(format!(
                "wave sum {}: start {}, tail from {}, the statement says {} from {}, tail from {}",
                w.name, w.start, w.tail_from, name, start, WAVE_TAIL_FROM
            ));
        }
    }
    // the constants inside the formulas, recomputed from the statement
    let hj = cx.dec(domain::H_J);
    if !same(the_note(log, "d5.H_J")?, &hj) {
        return Err("H_J is not the stated H_J".to_string());
    }
    let sqrt_d = cx.int(SQRT_D_MIN);
    let a = cx.int(A_OVER_SQRT_N);
    must_meet("e0 = H_J/(2 d_min)", the_note(log, "d5.e0")?, &(&hj / &cx.int(2 * D_MIN)))?;
    must_meet(
        "rho_loc = 6 sqrt(1 + U^2)/sqrt(d_min)",
        the_note(log, "d5.rho_loc")?,
        &(&(&cx.int(6) * &cx.int(1 + U_CUT * U_CUT).sqrt()) / &sqrt_d),
    )?;
    must_meet("P = .5 + 10 H_J/sqrt(d_min)", &the_gate(log, "d5.P")?.value, &(&cx.dec(".5") + &(&(&cx.int(10) * &hj) / &sqrt_d)))?;
    must_meet(
        "kappa = 3/8 - 4(.512)/sqrt(d_min), 4 the bound of |a|/sqrt n",
        the_note(log, "d5.kappa")?,
        &(&cx.rat(3, 8) - &(&(&a * &cx.dec(".512")) / &sqrt_d)),
    )?;
    must_meet(
        "phase correction .5 * 2 H_J * 4/sqrt(d_min), 4 the bound of |a|/sqrt n",
        the_note(log, "d5.phase_corr")?,
        &(&(&(&(&cx.dec(".5") * &cx.int(2)) * &hj) * &a) / &sqrt_d),
    )?;
    let corners = domain::corners();
    let depths = vec![0; corners.len()];
    Ok(Verified { corners, depths, bands: want.len(), waves: WAVES.len() })
}

/// The statement check of density-tail-5's own gates.
pub fn check_tail(cx: &Ctx, log: &Log) -> Result<(), String> {
    domain::self_check()?;
    let sqrt_d = cx.int(SQRT_D_MIN);
    let a = cx.int(A_OVER_SQRT_N);
    must_meet(
        "rho_loc = 6 sqrt(1 + U^2)/sqrt(d_min)",
        the_note(log, "t5.rho_loc")?,
        &(&(&cx.int(6) * &cx.int(1 + U_CUT * U_CUT).sqrt()) / &sqrt_d),
    )?;
    must_meet(
        "rho_Y = 4.001 sqrt(1 + Y^2)/sqrt(d_min)",
        the_note(log, "t5.rho_Y")?,
        &(&(&cx.dec("4.001") * &cx.int(1 + Y_CUT * Y_CUT).sqrt()) / &sqrt_d),
    )?;
    must_meet(
        "saddle residual .34 - 2/(d_min c_min) - 4(.512)/sqrt(d_min)",
        &the_gate(log, "t5.residual")?.value,
        &(&(&cx.dec(".34") - &(&cx.int(2) / &cx.int(D_MIN * C_MIN))) - &(&(&a * &cx.dec(".512")) / &sqrt_d)),
    )?;
    for (key, rel, text) in [("t5.lower_final", ">", domain::M_LOWER), ("t5.M_upper", "<", domain::M_UPPER)] {
        let g = the_gate(log, key)?;
        if g.relation != rel || g.threshold_text != text || !same(&g.threshold, &cx.dec(text)) {
            return Err(format!("{}: gated as {} {}, the statement says {} {}", key, g.relation, g.threshold_text, rel, text));
        }
    }
    Ok(())
}

/// least: the smallest certified absolute margin (threshold - value for '<',
/// value - threshold for '>') over the non-guard gates of `log`, the lower end
/// of that margin printed rounded down to 20 significant digits; "none" if
/// the log has no gate.
pub fn least(log: &Log) -> String {
    match log.least_margin() {
        Some(r) => lower_text(&r.margin, 20),
        None => "none".to_string(),
    }
}

/// The closing RESULT line of a certificate that closed. Cells and depth come
/// from `v`; least, the gate list and the counts in the domain text come from
/// the one log `log` (the domain text is built by `domain` from that log).
pub fn result_line(name: &str, log: &Log, v: &Verified, prec: u32, domain: &dyn Fn(&Log) -> String) -> Result<String, String> {
    if log.n_gates() == 0 {
        return Err("the log has no gate".to_string());
    }
    if v.cells() == 0 {
        return Err("no corner was verified".to_string());
    }
    Ok(crate::cert::result_closed(name, v.cells(), v.depth(), &least(log), prec, &domain(log)))
}
