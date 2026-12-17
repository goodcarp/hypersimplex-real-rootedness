//! The two certificates as complete runs: gates, cover checks, reference
//! check, transcript lines and the closing RESULT line; and the guard that
//! runs a certificate in a worker thread with a time limit, so that a panic
//! or a hang ends in a REFUSED result and a nonzero exit, never a hang.

use crate::closing::{self, Verified};
use crate::cover::qtext;
use crate::density::{self, DensityBalls};
use crate::domain;
use crate::funcs::Ctx;
use crate::gates::{ball, lower_text, show, Log, Refusal};
use crate::refcheck;
use crate::tail::{self, TailBalls};
use std::sync::mpsc;
use std::thread;
use std::time::{Duration, Instant};

pub const UNIT: &str = "density";
/// The certificates of this unit, in the order `all` runs them.
pub const CERTIFICATES: [&str; 2] = ["density-5", "density-tail-5"];
/// The least precision a certificate accepts (the author's, H.1).
pub const MIN_PREC: u32 = 104;
pub const DEFAULT_PREC: u32 = 128;
/// Default time limit per certificate, in seconds.
pub const DEFAULT_TIME_LIMIT: u64 = 600;

fn header(name: &str, author: &str, prec: u32) -> Vec<String> {
    vec![
        format!("certificate {} (re-establishes the author's {}; blind re-implementation on ivl/MPFR)", name, author),
        format!("precision: {} bits (outward rounding; the author's run: Arb at 104 bits)", prec),
        domain::header_text(),
    ]
}

fn finish(lines: &mut Vec<String>, log: &Log, cells: &str, t0: Instant) {
    lines.push(format!("cells: {}", cells));
    lines.push(format!(
        "inequalities certified: {} gates of the copy + {} domain guards of hcur/jabs",
        log.n_gates(),
        log.n_guards()
    ));
    if let Some(r) = log.least_margin() {
        lines.push(format!(
            "least absolute margin: {} (gate '{}', {} {} {})",
            lower_text(&r.margin, 20),
            r.gate,
            r.quantity,
            r.relation,
            r.threshold_text
        ));
    }
    if let Some((r, rel)) = log.least_relative_margin() {
        lines.push(format!(
            "least relative margin (margin/|threshold|): {} (gate '{}', {} {} {})",
            lower_text(&rel, 12),
            r.gate,
            r.quantity,
            r.relation,
            r.threshold_text
        ));
    }
    // f64 only for printing the elapsed time.
    lines.push(format!("seconds: {:.4}", t0.elapsed().as_secs_f64()));
}

/// The closing line of a certificate that closed.
pub fn result_closed(name: &str, cells: usize, depth: usize, least: &str, prec: u32, domain: &str) -> String {
    format!(
        "RESULT unit={} certificate={} status=CLOSED cells={} depth={} least={} prec={} domain=\"{}\"",
        UNIT,
        name,
        cells,
        depth,
        least,
        prec,
        domain.replace('"', "'")
    )
}

/// The closing line of a certificate that refused.
pub fn result_refused(name: &str, reason: &str) -> String {
    format!(
        "RESULT unit={} certificate={} status=REFUSED reason=\"{}\"",
        UNIT,
        name,
        reason.replace('"', "'").replace('\n', " ")
    )
}

fn gate_list(log: &Log) -> String {
    log.records
        .iter()
        .filter(|r| !r.is_guard)
        .map(|r| format!("{} {} {}", r.quantity, r.relation, r.threshold_text))
        .collect::<Vec<_>>()
        .join("; ")
}

fn ref_table() -> Result<Vec<refcheck::RefEntry>, Refusal> {
    refcheck::table().map_err(|e| Refusal::other("density", "reference table", &e))
}

pub struct Cert5 {
    /// The transcript, ending with the RESULT line.
    pub lines: Vec<String>,
    pub db: DensityBalls,
    pub log: Log,
    /// What the closing check verified.
    pub verified: Verified,
}

pub struct CertT {
    pub lines: Vec<String>,
    pub db: DensityBalls,
    pub tb: TailBalls,
    pub dlog: Log,
    pub log: Log,
    pub verified: Verified,
}

/// Certificate density-5. All output is held back until every gate, both
/// cover checks and the reference check have passed.
pub fn density5(cx: &Ctx) -> Result<Cert5, Refusal> {
    let t0 = Instant::now();
    let tab = ref_table()?;
    let mut log = Log::new("density-5");
    let db = density::run(cx, &mut log)?;
    let rep = refcheck::check_log(&log, "d5", &tab).map_err(|e| Refusal::other("density-5", "reference check", &e))?;
    let verified = closing::check_density_chain(cx, &log, &db)
        .map_err(|e| Refusal::other("density-5", "closing check against the statement of the domain", &e))?;
    let mut lines = header("density-5", "density-5.txt (density6.py)", cx.prec);
    lines.extend(log.render());
    lines.push("values:".to_string());
    lines.push(format!("  H_J = {}, e0^up = H_J/{} = {}", domain::H_J, 2 * domain::D_MIN, show(&db.e0)));
    lines.push(format!("  hcur(6 sqrt5/30) = {}   (copy: 2715/32041 = .0847352)", show(&db.hcur_loc)));
    lines.push(format!("  P = {}   Q = {}", show(&db.p_lin), show(&db.q_quad)));
    lines.push(format!("  8 (3/8 - 4(.512)/30)^2 = {}", show(&db.var_reserve)));
    for (name, part, eg, ratio, geo) in &db.mass_parts {
        lines.push(format!(
            "  {}: sum h<=9 = {}; e_geo = {}; ratio = {}; geometric tail h>=10 <= {}",
            name,
            show(part),
            show(eg),
            show(ratio),
            show(geo)
        ));
    }
    lines.push(format!("  E_in = {}", show(&db.e_in)));
    for (i, v_lo, rho, g, gap) in &db.bands {
        lines.push(format!(
            "  band {}: v_lo = {}, rho_band = {}, G(v_lo) = {}, gap = {}",
            i - 3,
            show(v_lo),
            show(rho),
            show(g),
            show(gap)
        ));
    }
    lines.push("transcript lines (the author's format; mine as midpoint +/- radius of my interval):".to_string());
    lines.push(format!("M0 M1 other [{}] [{}] [{}]", ball(&db.m0), ball(&db.m1), ball(&db.tail)));
    lines.push(format!(
        "c>=8, n>=900 c^2, phase [{}] local error [{}] margin before remote terms [{}]",
        ball(&db.phase),
        ball(&db.err),
        ball(&db.margin)
    ));
    lines.extend(db.cover_lines.iter().cloned());
    lines.push(rep.line("density-5"));
    lines.push(closing_line(&verified, ""));
    let stated = domain::bands();
    let (u, y) = (domain::U_CUT, domain::Y_CUT);
    finish(
        &mut lines,
        &log,
        &format!(
            "{} (the corner; no subdivision). Wave sums: h = {}..{} term by term (h = {}..{} for S_oth) plus one \
             geometric tail for h >= {}. Bands: {} cells [i/{}, (i+1)/{}], i = {}..{}, covering [U, Y] = [{}, {}] \
             (the band cover check above, in exact rational arithmetic). Depth {}.",
            verified.cells(),
            domain::WAVES[0].1,
            domain::WAVE_TAIL_FROM - 1,
            domain::WAVES[2].1,
            domain::WAVE_TAIL_FROM - 1,
            domain::WAVE_TAIL_FROM,
            stated.len(),
            domain::BAND_DEN,
            domain::BAND_DEN,
            u * domain::BAND_DEN,
            y * domain::BAND_DEN - 1,
            u,
            y,
            verified.depth()
        ),
        t0,
    );
    let n_bands = stated.len();
    let bands: Vec<String> = stated.iter().map(|(_, lo, hi)| format!("[{}, {}]", qtext(*lo), qtext(*hi))).collect();
    let text = |log: &Log| {
        format!(
            "the single corner {}, with {}; the {} gates: {}; the {} bands {} cover [U, Y] = [{}, {}], G taken at \
             each lower end and the radius at each upper end; the wave sums take {}; {} guards: r^2/36 < 1 for \
             hcur at r = {} and 0 < r < 2 pi for jabs at the {} band radii; {}",
            domain::corner_text(),
            domain::cuts_text(),
            log.n_gates(),
            gate_list(log),
            n_bands,
            bands.join(", "),
            u,
            y,
            domain::waves_text(),
            log.n_guards(),
            domain::rho_loc_text(),
            n_bands,
            domain::extension_text()
        )
    };
    let result = closing::result_line("density-5", &log, &verified, cx.prec, &text)
        .map_err(|e| Refusal::other("density-5", "RESULT line", &e))?;
    lines.push(result);
    Ok(Cert5 { lines, db, log, verified })
}

/// The transcript line of the closing check.
fn closing_line(v: &Verified, extra: &str) -> String {
    format!(
        "closing check against the statement of the domain (src/domain.rs): the corner {}, the {} stated bands \
         (each evaluated once, G and the radius at the record's own points), the {} stated wave sums, and the \
         constants inside the formulas{}: PASSED",
        domain::corner_text(),
        v.bands,
        v.waves,
        extra
    )
}

/// Certificate density-tail-5 (recomputes the density-5 chain first).
pub fn density_tail5(cx: &Ctx) -> Result<CertT, Refusal> {
    let t0 = Instant::now();
    let tab = ref_table()?;
    // The tail certificate uses the density chain's enclosures; it recomputes
    // them here (its gates are logged under density-5 and must all pass,
    // with its cover checks and its reference check).
    let mut dlog = Log::new("density-5 (inside density-tail-5)");
    let db = density::run(cx, &mut dlog)?;
    let drep = refcheck::check_log(&dlog, "d5", &tab)
        .map_err(|e| Refusal::other("density-tail-5", "reference check of the density-5 chain", &e))?;
    let verified = closing::check_density_chain(cx, &dlog, &db).map_err(|e| {
        Refusal::other("density-tail-5", "closing check of the density-5 chain against the statement of the domain", &e)
    })?;
    let mut log = Log::new("density-tail-5");
    let tb = tail::run(cx, &mut log, &db)?;
    let rep = refcheck::check_log(&log, "t5", &tab).map_err(|e| Refusal::other("density-tail-5", "reference check", &e))?;
    closing::check_tail(cx, &log)
        .map_err(|e| Refusal::other("density-tail-5", "closing check against the statement of the domain", &e))?;
    let mut lines = header("density-tail-5", "density-tail-5.txt (density_tail6.py)", cx.prec);
    lines.push(format!(
        "imports: the density-5 chain was recomputed in this process; its {} gates and {} guards passed",
        dlog.n_gates(),
        dlog.n_guards()
    ));
    lines.push(format!(
        "imports (checks): the chain's band cover and wave index cover checks passed, and its {}",
        drep.line("the density-5 chain")
    ));
    lines.extend(log.render());
    lines.push("values:".to_string());
    lines.push(format!("  rho_loc = 6 sqrt5/30 = {}", show(&tb.rho_loc)));
    lines.push(format!("  rho_Y = 4.001 sqrt37/30 = {}", show(&tb.rho_y)));
    lines.push(format!("  floor 2/30 + 16/21600 = {}", show(&tb.floor)));
    lines.push(format!("  m_fac/c bound = {}", show(&tb.mfac_over_c)));
    lines.push(format!("  G(1) = {}   G(2) = {}", show(&tb.g1), show(&tb.g2)));
    lines.push(format!("  E_out = {}", show(&tb.e_out)));
    lines.push(format!("  E_2^up = {}", tb.cost.to_decimal_string(12)));
    lines.push(format!("  remote 1000 n^3 e^(-.001n) at n=57600 = {}", tb.remote.to_decimal_string(12)));
    lines.push(format!("  M upper = {}", show(&tb.m_upper)));
    lines.push(format!("  qt(8) = {}", show(&tb.qt8)));
    lines.push(format!("  saddle residual = {}", show(&tb.residual)));
    lines.push(format!("  v G'(v) at U = {}", show(&tb.ugprime)));
    lines.push(format!("  sqrt2 * 1.1/.01 = {}", show(&tb.tail_const)));
    lines.push(format!("  e^(e0 pi^2) + S_oth = {}", show(&tb.centre)));
    lines.push(format!("  final lower bound margin - E_2 - .0001 = {}", show(&tb.lower_final)));
    lines.push(format!("  remote prefactor / n^2 = {}", show(&tb.prefactor)));
    lines.push("transcript line (the author's format; mine as midpoint +/- radius of my interval):".to_string());
    lines.push(format!(
        "density scalar upper rates, Taylor exterior and reciprocal [{}] [{}] [{}]",
        ball(&tb.rate_t),
        ball(&tb.rate_e),
        ball(&tb.rate_f)
    ));
    lines.push(rep.line("density-tail-5"));
    lines.push(closing_line(
        &verified,
        &format!(
            " (of the recomputed density-5 chain); the radii at U and Y, the saddle residual, and the final bounds \
             gated as > {} and < {}",
            domain::M_LOWER,
            domain::M_UPPER
        ),
    ));
    finish(&mut lines, &log, &format!("{} (the corner; no subdivision). Depth {}.", verified.cells(), verified.depth()), t0);
    let (d_gates, d_guards) = (dlog.n_gates(), dlog.n_guards());
    let text = |log: &Log| {
        format!(
            "the single corner {}, with {}, the density-5 chain recomputed in this process ({} gates, {} guards, \
             its cover and reference checks passed); the {} gates: {}; {} guards: 0 < r < 2 pi for jabs at r = 1, \
             {} and {}; so at the corner the certified lower bound of M exceeds {} and its certified upper bound \
             is below {}; {}",
            domain::corner_text(),
            domain::cuts_text(),
            d_gates,
            d_guards,
            log.n_gates(),
            gate_list(log),
            log.n_guards(),
            domain::rho_loc_text(),
            domain::rho_y_text(),
            domain::M_LOWER,
            domain::M_UPPER,
            domain::extension_text()
        )
    };
    let result = closing::result_line("density-tail-5", &log, &verified, cx.prec, &text)
        .map_err(|e| Refusal::other("density-tail-5", "RESULT line", &e))?;
    lines.push(result);
    Ok(CertT { lines, db, tb, dlog, log, verified })
}

/// The outcome of one certificate run.
pub enum Outcome {
    /// The full transcript, its last line the RESULT line.
    Closed(Vec<String>),
    /// The detailed refusal (for stderr) and the RESULT line.
    Refused { detail: String, result: String },
}

impl Outcome {
    pub fn closed(&self) -> bool {
        matches!(self, Outcome::Closed(_))
    }
}

pub fn refused(name: &str, r: &Refusal) -> Outcome {
    Outcome::Refused { detail: r.to_string(), result: result_refused(name, &r.plain()) }
}

/// The precisions of the cross-precision check, and those at which every
/// checked enclosure must contain its reference value itself.
pub const CROSS_PRECS: [u32; 3] = [MIN_PREC, DEFAULT_PREC, 256];
pub const CONTAINS_PRECS: [u32; 2] = [MIN_PREC, DEFAULT_PREC];

/// The cross-precision check (a refusal only): the certificate `name` must
/// also close, with all its checks, at each precision of CROSS_PRECS, and at
/// each precision of CONTAINS_PRECS every checked value and threshold of its
/// logs must contain its stored reference value itself. A slip in a rounding
/// direction (an endpoint used where the interval belongs) that is wider than
/// the 60-digit reference bracket makes some enclosure miss its reference at
/// one of these precisions (such a slip can pass at 104 bits), so the
/// one command `all` refuses it without the test suite. Returns the
/// transcript line.
pub fn cross_precision(name: &str) -> Result<String, Refusal> {
    let tab = ref_table()?;
    let fail = |what: String| Refusal::other(name, "cross-precision check", &what);
    let mut contained = 0usize;
    for &p in CROSS_PRECS.iter() {
        let cx = Ctx { prec: p };
        let logs: Vec<(Log, &str)> = match name {
            "density-5" => {
                let c = density5(&cx).map_err(|r| fail(format!("at {} bits: {}", p, r.plain())))?;
                vec![(c.log, "d5")]
            }
            "density-tail-5" => {
                let c = density_tail5(&cx).map_err(|r| fail(format!("at {} bits: {}", p, r.plain())))?;
                vec![(c.dlog, "d5"), (c.log, "t5")]
            }
            other => return Err(fail(format!("no such certificate {}", other))),
        };
        if CONTAINS_PRECS.contains(&p) {
            for (log, key) in &logs {
                let rep = refcheck::check_log(log, key, &tab).map_err(|e| fail(format!("at {} bits: {}", p, e)))?;
                if rep.literal != rep.checked {
                    return Err(fail(format!(
                        "at {} bits only {} of the {} checked values and thresholds ({}) contain their reference value",
                        p, rep.literal, rep.checked, key
                    )));
                }
                contained += rep.checked;
            }
        }
    }
    let ps: Vec<String> = CROSS_PRECS.iter().map(|p| p.to_string()).collect();
    let cs: Vec<String> = CONTAINS_PRECS.iter().map(|p| p.to_string()).collect();
    Ok(format!(
        "cross-precision check: the certificate also closes, with every gate and check, at {} bits, and at {} \
         bits every checked value and threshold ({} in all) contains its reference value itself: PASSED",
        ps.join(", "),
        cs.join(" and "),
        contained
    ))
}

/// Insert the cross-precision line just before the RESULT line (the last line).
fn with_cross_line(mut lines: Vec<String>, cross: String) -> Result<Vec<String>, String> {
    match lines.last() {
        Some(l) if l.starts_with("RESULT ") && l.contains(" status=CLOSED ") => {
            let k = lines.len() - 1;
            lines.insert(k, cross);
            Ok(lines)
        }
        _ => Err("the transcript does not end with its CLOSED RESULT line".to_string()),
    }
}

/// Run a certificate by name at `prec` bits (no precision floor here: the
/// caller enforces it), then its cross-precision check. Returns its outcome.
pub fn certify(name: &str, prec: u32) -> Outcome {
    let cx = Ctx { prec };
    let lines = match name {
        "density-5" => density5(&cx).map(|c| c.lines),
        "density-tail-5" => density_tail5(&cx).map(|c| c.lines),
        other => return refused(other, &Refusal::other(other, "certificate name", "no such certificate in this unit")),
    };
    let lines = match lines {
        Ok(l) => l,
        Err(r) => return refused(name, &r),
    };
    let cross = match cross_precision(name) {
        Ok(c) => c,
        Err(r) => return refused(name, &r),
    };
    match with_cross_line(lines, cross) {
        Ok(l) => Outcome::Closed(l),
        Err(e) => refused(name, &Refusal::other(name, "transcript", &e)),
    }
}

fn panic_text(p: &(dyn std::any::Any + Send)) -> String {
    if let Some(s) = p.downcast_ref::<&str>() {
        s.to_string()
    } else if let Some(s) = p.downcast_ref::<String>() {
        s.clone()
    } else {
        "a panic without a message".to_string()
    }
}

/// Run `f` in a worker thread and wait at most `limit`. A panic in the worker
/// gives a refusal ("the worker thread panicked: ..."); a run that does not
/// end in time gives a refusal ("time limit of ... exceeded"); the worker is
/// then abandoned (the process exits when main is done). Never hangs.
pub fn run_guarded<F>(name: &str, limit: Duration, f: F) -> Outcome
where
    F: FnOnce() -> Outcome + Send + 'static,
{
    let (tx, rx) = mpsc::channel::<Outcome>();
    let spawned = thread::Builder::new().name(format!("certificate {}", name)).spawn(move || {
        let o = f();
        let _ = tx.send(o);
    });
    let handle = match spawned {
        Ok(h) => h,
        Err(e) => {
            let r = Refusal::other(name, "worker thread", &format!("the worker thread could not be started: {}", e));
            return refused(name, &r);
        }
    };
    match rx.recv_timeout(limit) {
        Ok(o) => {
            let _ = handle.join();
            o
        }
        Err(mpsc::RecvTimeoutError::Timeout) => {
            let r = Refusal::other(
                name,
                "time limit",
                &format!("the time limit of {} seconds was exceeded; the certificate was abandoned", limit.as_secs()),
            );
            refused(name, &r)
        }
        Err(mpsc::RecvTimeoutError::Disconnected) => {
            let why = match handle.join() {
                Err(p) => format!("the worker thread panicked: {}", panic_text(p.as_ref())),
                Ok(()) => "the worker thread ended without a result".to_string(),
            };
            refused(name, &Refusal::other(name, "worker thread", &why))
        }
    }
}

/// Run every certificate of the unit in turn (each guarded). Returns the
/// outcomes in order; `exit_status` gives the exit status for them.
pub fn run_all(prec: u32, limit: Duration) -> Vec<(String, Outcome)> {
    CERTIFICATES
        .iter()
        .map(|name| {
            let n = name.to_string();
            let o = run_guarded(name, limit, move || certify(&n, prec));
            (name.to_string(), o)
        })
        .collect()
}

/// The status of one certificate, as the RESULT line states it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Status {
    Closed,
    Refused,
}

/// Exit status for a list of statuses: 0 only if the list holds every
/// certificate of the unit (CERTIFICATES.len() of them, or one for a single
/// certificate command) and every one closed; 2 otherwise.
pub fn exit_code(statuses: &[Status]) -> i32 {
    if !statuses.is_empty() && statuses.iter().all(|s| *s == Status::Closed) {
        0
    } else {
        2
    }
}

/// Exit status for a list of outcomes (see `exit_code`).
pub fn exit_status(outcomes: &[Outcome]) -> i32 {
    let s: Vec<Status> = outcomes.iter().map(|o| if o.closed() { Status::Closed } else { Status::Refused }).collect();
    exit_code(&s)
}

/// Exit status of `all`: 0 only if the outcomes are exactly the certificates
/// of the unit, in order, and every one closed.
pub fn exit_status_all(outcomes: &[(String, Status)]) -> i32 {
    let names: Vec<&str> = outcomes.iter().map(|(n, _)| n.as_str()).collect();
    if names != CERTIFICATES.to_vec() {
        return 2;
    }
    let s: Vec<Status> = outcomes.iter().map(|(_, s)| *s).collect();
    exit_code(&s)
}
