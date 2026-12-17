//! count-a: the command line of the blind re-implementation, on the `ivl`
//! MPFR interval layer, of the counting certificates count-low-6 (`low`) and
//! count-high-5 (`high`); `all` runs both in turn.
//!
//!   count-a all  [--prec N] [--threads N] [--time-limit S]
//!   count-a low  [--prec N] [--threads N] [--time-limit S] [--only PART] [--grad-depth N] [--first-two-depth N]
//!   count-a high [--prec N] [--threads N] [--time-limit S] [--only PART]
//!   count-a probe [--prec N]
//!
//! Every certified quantity is an outward-rounded interval. A check that does
//! not close stops that certificate with a line starting with "REFUSED:" that
//! names the cell and the quantity. After each certificate the LAST line for
//! it is one RESULT line (status=CLOSED or status=REFUSED). The closing, the
//! RESULT line and the exit code are computed in the library
//! (`count_a::closing`): CLOSED only if every part the statement requires ran
//! exactly once with the stated constants and passed its exact cover check,
//! and only if every line of the transcript was written; the exit code is 0
//! only if every certificate that was run closed.

use count_a::closing::{self, e11_key, e1_key, e6_key, result_closed, result_refused, PartRecord, Status};
use count_a::cover::{panic_message, run_cover, CoverResult, Refusal};
use count_a::gradient::{self, grad_step, GradRule};
use count_a::num::{iv, Num};
use count_a::q::Q;
use count_a::rect::Rect;
use count_a::secant::{self, sec_step, Sec};
use count_a::single::{self, Single};
use count_a::spec::{HighSpec, LowSpec, SecSpec, ORIENTATIONS};
use count_a::variance;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Mutex;
use std::time::{Duration, Instant};

struct Opts {
    prec: u32,
    threads: usize,
    only: Option<String>,
    grad_depth: u32,
    first_two_depth: u32,
    time_limit: u64,
}

// ------------------------------------------------------------------ output

static OUT: Mutex<()> = Mutex::new(());

/// Set when a line of the transcript could not be written or flushed; the
/// certificate being run is then refused (reset at the start of each).
static WRITE_FAILED: AtomicBool = AtomicBool::new(false);

fn out(s: &str) {
    let _g = OUT.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
    let mut so = std::io::stdout().lock();
    if !closing::write_line(&mut so, s) {
        WRITE_FAILED.store(true, Ordering::SeqCst);
    }
}

// ---------------------------------------------------------------- watchdog

/// The certificate being run: (name, hard deadline, time limit in s,
/// names of the certificates still to run after it).
static WATCH: Mutex<Option<(String, Instant, u64, Vec<String>)>> = Mutex::new(None);

/// Slack after the time limit before the watchdog stops the process. The
/// covers refuse by themselves at the limit (they check it before each
/// cell); the watchdog is for a cell that never returns.
const GRACE: Duration = Duration::from_secs(60);

fn start_watchdog() {
    std::thread::spawn(|| loop {
        std::thread::sleep(Duration::from_millis(250));
        // The deadline is compared and the lines are printed while WATCH is
        // held, so once `unwatch` has returned for a certificate the watchdog
        // can no longer print a REFUSED line for it.
        let w = WATCH.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
        if let Some((name, hard, limit, rest)) = w.as_ref() {
            if Instant::now() >= *hard {
                out(&format!("REFUSED: certificate {} ; time limit of {} s exceeded and a cell did not return; the process is stopped", name, limit));
                out(&result_refused(name, &format!("time limit of {} s exceeded; a cell did not return, so the process was stopped", limit)));
                for r in rest {
                    out(&result_refused(r, "not run: an earlier certificate exceeded the time limit and the process was stopped"));
                }
                std::process::exit(3);
            }
        }
        drop(w);
    });
}

fn watch(name: &str, limit: u64, rest: &[&str]) -> Instant {
    let soft = Instant::now() + Duration::from_secs(limit);
    *WATCH.lock().unwrap_or_else(std::sync::PoisonError::into_inner) =
        Some((name.to_string(), soft + GRACE, limit, rest.iter().map(|s| s.to_string()).collect()));
    soft
}

fn unwatch() {
    *WATCH.lock().unwrap_or_else(std::sync::PoisonError::into_inner) = None;
}

fn print_single(title: &str, s: &Single) {
    out(title);
    for (name, v) in &s.shown {
        out(&format!("  value {:<44} {}", name, iv(v, 32)));
    }
    for g in &s.gates {
        out(&g.line());
    }
}

fn print_cover<J>(label: &str, r: &CoverResult<J>, transcript: Option<u64>, secs: f64) {
    let tr = match transcript {
        Some(t) => format!(" (transcript {})", t),
        None => String::new(),
    };
    out(&format!(
        "  {:<9} leaves {}{}, cells evaluated {}, max depth {}, seconds {:.1}",
        label, r.leaves, tr, r.nodes, r.max_depth, secs
    ));
    out(&format!("            leaves by depth {:?}", r.depth_hist));
    if let Some(l) = &r.least {
        out(&format!("            least certified margin >= {} at {} (accepted value {})", l.margin.shown, l.desc, l.value_s));
    }
}

/// Prints the cover check's line and keeps the record; the record exists
/// only if the check passed (`closing::rect_record` and the others run it).
fn keep(rec: Result<(PartRecord, String), Refusal>, records: &mut Vec<PartRecord>) -> Result<(), Refusal> {
    match rec {
        Ok((r, passed)) => {
            out(&format!("            cover check (exact rationals): PASSED: {}", passed));
            records.push(r);
            Ok(())
        }
        Err(e) => {
            out(&format!("            cover check (exact rationals): FAILED: {}", e.detail));
            Err(e)
        }
    }
}

fn want(o: &Opts, part: &str) -> bool {
    match &o.only {
        None => true,
        Some(p) => p == part,
    }
}

fn past(deadline: Instant) -> Result<(), Refusal> {
    if Instant::now() >= deadline {
        return Err(count_a::cover::refuse("(certificate)", "time limit", "the time limit was reached"));
    }
    Ok(())
}

fn sec_starts(sp: &SecSpec, rev: bool) -> Vec<Sec> {
    let mut starts = Vec::new();
    for c in &sp.cells {
        for &j in &sp.js {
            starts.push(Sec { cl: c.cl, ch: c.ch, m: c.m, j, rev, lam0: sp.lam0, pref: sp.pref, first_two: sp.first_two, depth: 0 });
        }
    }
    starts
}

fn fallback_line() {
    let (n, z) = secant::fallback_counts();
    out(&format!(
        "entropy bisection steps decided by the exact rational fallback: {} distinct (L, beta, trial r) (of which exact roots: {}); counted once whichever thread met them",
        n, z
    ));
}

// ------------------------------------------------------------ count-low-6

fn run_low(o: &Opts, deadline: Instant) -> Result<Vec<PartRecord>, Refusal> {
    let spec = LowSpec::reading_copy();
    let num = Num::new(o.prec);
    let t_all = Instant::now();
    let mut recs: Vec<PartRecord> = Vec::new();
    let mut counts: [[Option<u64>; 3]; 2] = [[None; 3]; 2];
    secant::reset_fallback_counts();

    if want(o, "e1") {
        let t = Instant::now();
        let (n, z, pm, pr) = (spec.n_e1, spec.z_e1, spec.pm_thr, spec.pref1_thr);
        let s = single::e1_e2(&num, n, z, pm, pr)?;
        print_single("[E.1, E.2] universal point-mass upper bound and row-one prefactor (n = 132, z = 65/3; transcript 0.419107339260124453008308361, 3.00193499886461062282885896)", &s);
        out(&format!("  seconds {:.2}", t.elapsed().as_secs_f64()));
        recs.push(closing::single_record("e1", e1_key(n, z, pm, pr), &s, "E.1/E.2")?);
    }
    if want(o, "e11") {
        past(deadline)?;
        let t = Instant::now();
        let (p, thr) = (&spec.e11, spec.e11_thr);
        let s = single::e11(&num, p, thr, "row one: c0=2, lambda0=8, eps=0.19, looser trig, p*=3.05")?;
        print_single("[E.10, E.11] row-one budget large(2, 8, .19), looser trig, p* = 3.05 (transcript 0.8523891512950656940344788170)", &s);
        out(&format!("  seconds {:.2}", t.elapsed().as_secs_f64()));
        recs.push(closing::single_record("e11", e11_key(p, thr), &s, "E.10/E.11")?);
    }
    if want(o, "gradient") {
        out(&format!(
            "[D.11] gradient |Delta| < 0.19 on c in [2,4], iota = 1/v in [0,1/7], start rectangles [2,5/2],[5/2,3],[3,7/2],[7/2,4]; depth limit {}; split in c iff dc/8 > 7 d(iota)",
            o.grad_depth
        ));
        let g = spec.grad_domain;
        for (k, rev) in ORIENTATIONS.into_iter().enumerate() {
            past(deadline)?;
            let t = Instant::now();
            let starts: Vec<Rect> =
                spec.grad_starts.iter().map(|&(a, b)| Rect { cl: a, ch: b, il: g.il, ih: g.ih, rev, depth: 0 }).collect();
            let rule = GradRule::Low { max_depth: o.grad_depth };
            let eps = spec.grad_eps;
            let r = run_cover(starts, o.threads, o.prec, Some(deadline), |n, j| grad_step(n, j, eps, &rule))?;
            print_cover(if rev { "reversed" } else { "forward" }, &r, Some(if rev { 15199 } else { 3005 }), t.elapsed().as_secs_f64());
            keep(closing::rect_record("gradient", "D.11 gradient cover [2,4] x [0,1/7]", &g, eps, rev, &r), &mut recs)?;
            counts[k][0] = Some(r.leaves);
        }
    }
    if want(o, "secants") {
        out("[E.13] secants (E.12.2) < 0.99, j_act = 3..7, row one (lambda0 = 8, p* = 3.05) on {2} (m=2), [2,3] (m=3), [3,4] (m=4); width limit 2^-16");
        for (k, rev) in ORIENTATIONS.into_iter().enumerate() {
            past(deadline)?;
            let t = Instant::now();
            let sp = &spec.secants;
            let thr = sp.thr;
            let r = run_cover(sec_starts(sp, rev), o.threads, o.prec, Some(deadline), |n, s| sec_step(n, s, thr, 0))?;
            print_cover(if rev { "reversed" } else { "forward" }, &r, Some(if rev { 1097 } else { 674 }), t.elapsed().as_secs_f64());
            keep(closing::sec_record("secants", "E.13 row-one secant covers", sp, rev, &r), &mut recs)?;
            counts[k][1] = Some(r.leaves);
        }
    }
    if want(o, "first-two") {
        out(&format!(
            "[E.13 (c), E.14] first two indices j_act = 1, 2: (E.12.2) variant < 0.99 with k0 = 65, prefactor 11, on {{2}} (m=2) and [m-1,m], m = 3..22; depth limit {}",
            o.first_two_depth
        ));
        for (k, rev) in ORIENTATIONS.into_iter().enumerate() {
            past(deadline)?;
            let t = Instant::now();
            let sp = &spec.first_two;
            let thr = sp.thr;
            let d = o.first_two_depth;
            let r = run_cover(sec_starts(sp, rev), o.threads, o.prec, Some(deadline), move |n, s| sec_step(n, s, thr, d))?;
            print_cover(if rev { "reversed" } else { "forward" }, &r, Some(if rev { 1069 } else { 192 }), t.elapsed().as_secs_f64());
            keep(closing::sec_record("first-two", "E.13 (c)/E.14 first-two covers", sp, rev, &r), &mut recs)?;
            counts[k][2] = Some(r.leaves);
        }
    }
    if o.only.is_none() {
        for (k, name) in ["False", "True"].iter().enumerate() {
            let c = counts[k];
            out(&format!(
                "gradient, secants, first two {} {} {} {}",
                name,
                c[0].unwrap_or(0),
                c[1].unwrap_or(0),
                c[2].unwrap_or(0)
            ));
        }
        out("  (transcript count-low-6.txt lines 3-4: False 3005 674 192 / True 15199 1097 1069)");
    }
    fallback_line();
    out(&format!("precision {} bits, threads {}, total seconds {:.1}", o.prec, o.threads, t_all.elapsed().as_secs_f64()));
    Ok(recs)
}

// ----------------------------------------------------------- count-high-5

fn run_high(o: &Opts, deadline: Instant) -> Result<Vec<PartRecord>, Refusal> {
    let spec = HighSpec::reading_copy();
    let num = Num::new(o.prec);
    let t_all = Instant::now();
    let mut recs: Vec<PartRecord> = Vec::new();
    let mut counts: [[Option<u64>; 3]; 2] = [[None; 3]; 2];
    secant::reset_fallback_counts();

    if want(o, "e6") {
        let t = Instant::now();
        let row = &spec.e6;
        let s = single::e6(&num, row, "9..22: nfl=1161, zfl=86, v*=2/3, beta_lo=1/22, smax=3")?;
        print_single("[E.6] row 9..22 mean lower and prefactor (transcript 0.390750716061327734931532109, 1.33209370820380289725748926)", &s);
        out(&format!("  seconds {:.2}", t.elapsed().as_secs_f64()));
        recs.push(closing::single_record("e6", e6_key(row), &s, "E.6")?);
    }
    if want(o, "e11") {
        past(deadline)?;
        let t = Instant::now();
        let (p, thr) = (&spec.e11, spec.e11_thr);
        let s = single::e11(&num, p, thr, "larger(5.5, .115): c0=5.5, lambda0=4, eps=0.115, p*=1.4")?;
        print_single("[E.10, E.11] budget larger(5.5, .115), sharp trig, p* = 1.4, used for rows [5.5,6], [9,22], c>=22 (transcript 0.8658354492655736380100851787)", &s);
        out(&format!("  seconds {:.2}", t.elapsed().as_secs_f64()));
        recs.push(closing::single_record("e11", e11_key(p, thr), &s, "E.10/E.11")?);
    }
    if want(o, "variance") {
        out("[E.3] variance floor Var/V > 2/3 on [m-1,m] x [iota 0..1], m = 10..22 (one start rectangle per m); split in c iff dc/3 > d(iota), iota width limit 2^-16");
        let v = spec.var_domain;
        for (k, rev) in ORIENTATIONS.into_iter().enumerate() {
            past(deadline)?;
            let t = Instant::now();
            let starts: Vec<Rect> =
                spec.var_starts.iter().map(|&(a, b)| Rect { cl: a, ch: b, il: v.il, ih: v.ih, rev, depth: 0 }).collect();
            let floor = spec.var_floor;
            let r = run_cover(starts, o.threads, o.prec, Some(deadline), |n, j| variance::var_step(n, j, floor))?;
            print_cover(if rev { "reversed" } else { "forward" }, &r, Some(if rev { 19 } else { 162 }), t.elapsed().as_secs_f64());
            keep(closing::rect_record("variance", "E.3 variance cover [9,22] x [0,1]", &v, floor, rev, &r), &mut recs)?;
            counts[k][0] = Some(r.leaves);
        }
    }
    if want(o, "gradient") {
        out("[D.11] gradient |Delta| < 0.115 on c in [9,11], iota in [0,1/7], start rectangles [9,10] and [10,11]; split in c iff dc/3 > 7 d(iota), iota width limit 2^-16");
        let g = spec.grad_domain;
        for (k, rev) in ORIENTATIONS.into_iter().enumerate() {
            past(deadline)?;
            let t = Instant::now();
            let starts: Vec<Rect> =
                spec.grad_starts.iter().map(|&(a, b)| Rect { cl: a, ch: b, il: g.il, ih: g.ih, rev, depth: 0 }).collect();
            let eps = spec.grad_eps;
            let r = run_cover(starts, o.threads, o.prec, Some(deadline), |n, j| grad_step(n, j, eps, &GradRule::Rows))?;
            print_cover(if rev { "reversed" } else { "forward" }, &r, Some(if rev { 17486 } else { 3324 }), t.elapsed().as_secs_f64());
            keep(closing::rect_record("gradient", "D.11 gradient cover [9,11] x [0,1/7]", &g, eps, rev, &r), &mut recs)?;
            counts[k][1] = Some(r.leaves);
        }
        out("[D.11] analytic gradient bounds < 0.115 on [11,22], 352 closed slabs of width 1/32 per orientation (forward c^2/(2((1+(c-2)/7)^8-1)), reversed c(c-1)/expm1(c-2))");
        for rev in ORIENTATIONS {
            past(deadline)?;
            let t = Instant::now();
            let (lo, hi, w, eps) = (spec.slab_lo, spec.slab_hi, spec.slab_w, spec.slab_eps);
            let sr = gradient::analytic_slabs(&num, lo, hi, w, eps, rev)?;
            out(&format!(
                "  {:<9} slabs {} all < 0.115; least certified margin >= {} at {} (value {}), seconds {:.2}",
                if rev { "reversed" } else { "forward" },
                sr.slabs.len(),
                sr.least.shown,
                sr.least_desc,
                sr.least_value,
                t.elapsed().as_secs_f64()
            ));
            keep(closing::slab_record("slabs", "D.11 analytic slabs [11,22]", lo, hi, w, eps, rev, &sr.slabs, &sr.margins), &mut recs)?;
        }
    }
    if want(o, "secants") {
        out("[E.13] secants (E.12.2) < 0.99, j_act = 3..7, row five (lambda0 = 4, p* = 1.4) on [m-1,m], m = 10..22; width limit 2^-16");
        for (k, rev) in ORIENTATIONS.into_iter().enumerate() {
            past(deadline)?;
            let t = Instant::now();
            let sp = &spec.secants;
            let thr = sp.thr;
            let r = run_cover(sec_starts(sp, rev), o.threads, o.prec, Some(deadline), |n, s| sec_step(n, s, thr, 0))?;
            print_cover(if rev { "reversed" } else { "forward" }, &r, Some(if rev { 4207 } else { 1085 }), t.elapsed().as_secs_f64());
            keep(closing::sec_record("secants", "E.13 row-five secant covers", sp, rev, &r), &mut recs)?;
            counts[k][2] = Some(r.leaves);
        }
    }
    if o.only.is_none() {
        for (k, name) in ["False", "True"].iter().enumerate() {
            let c = counts[k];
            out(&format!(
                "variance, gradient, secants {} {} {} {}",
                name,
                c[0].unwrap_or(0),
                c[1].unwrap_or(0),
                c[2].unwrap_or(0)
            ));
        }
        out("  (transcript count-high-5.txt lines 3-4: False 162 3324 1085 / True 19 17486 4207)");
    }
    fallback_line();
    out(&format!("precision {} bits, threads {}, total seconds {:.1}", o.prec, o.threads, t_all.elapsed().as_secs_f64()));
    Ok(recs)
}

/// Runs one certificate and prints its closing lines; its status.
fn certificate(o: &Opts, cmd: &str, rest: &[&str]) -> Status {
    let (name, domain, required, consistency) = if cmd == "low" {
        let s = LowSpec::reading_copy();
        ("count-low-6", s.domain_text(), s.parts(), s.consistency())
    } else {
        let s = HighSpec::reading_copy();
        ("count-high-5", s.domain_text(), s.parts(), s.consistency())
    };
    WRITE_FAILED.store(false, Ordering::SeqCst);
    out(&format!(
        "count-a {}  (blind re-implementation; ivl on MPFR {}; precision {} bits; threads {}{})",
        cmd,
        ivl::mpfr_version(),
        o.prec,
        o.threads,
        match &o.only {
            Some(p) => format!("; PARTIAL RUN, only {}", p),
            None => String::new(),
        }
    ));
    let deadline = watch(name, o.time_limit, rest);
    let res = catch_unwind(AssertUnwindSafe(|| if cmd == "low" { run_low(o, deadline) } else { run_high(o, deadline) }));
    unwatch();
    let res = match res {
        Ok(r) => r,
        Err(p) => Err(count_a::cover::refuse("(certificate)", "program", format!("a panic: {}", panic_message(p.as_ref())))),
    };
    match res {
        Ok(records) => {
            if o.only.is_some() {
                out("PARTIAL: only the named part was run; a partial run is not a certificate and prints no RESULT line");
                return Status::Partial;
            }
            // Completeness: every part of the statement exactly once, with
            // the stated constants, and nothing else (closing::close).
            let closed = match consistency.and_then(|()| closing::close(&required, &records)) {
                Ok(c) => c,
                Err(e) => {
                    out(&format!("REFUSED: certificate {} ; {}", name, e));
                    out(&result_refused(name, &e));
                    return Status::Refused;
                }
            };
            out(&format!("least certified margin of the certificate >= {} at {}", closed.least.shown, closed.at));
            if WRITE_FAILED.load(Ordering::SeqCst) {
                out(&result_refused(name, "a line of the transcript could not be written"));
                return Status::Refused;
            }
            out("CLOSED: every check of this command is certified");
            out(&result_closed(name, &closed, o.prec, &domain));
            if WRITE_FAILED.load(Ordering::SeqCst) {
                eprintln!("certificate {}: a line of the transcript could not be written; refused", name);
                return Status::Refused;
            }
            Status::Closed
        }
        Err(r) => {
            out(&format!("{}", r));
            eprintln!("{}", r);
            if o.only.is_some() {
                return Status::Refused;
            }
            let reason = if r.quantity == "time limit" {
                format!("the time limit of {} s was reached before the certificate closed", o.time_limit)
            } else if r.detail.contains("panicked") || r.quantity == "program" {
                format!("a panic in the program, at {}: {}", r.cell, r.detail)
            } else if r.quantity == "cover check" {
                format!("the cover check failed for {}: {}", r.cell, r.detail)
            } else {
                format!("{} was not certified on {}: {}", r.quantity, r.cell, r.detail)
            };
            out(&result_refused(name, &reason));
            Status::Refused
        }
    }
}

// ------------------------------------------------------------------ probe

/// Diagnostic only (certifies nothing): enclosures on tiny cells, to be
/// compared with an independent floating-point computation of the true
/// quantities.
fn run_probe(o: &Opts) -> Result<(), Refusal> {
    let mut num = Num::new(o.prec);
    let tiny = Q::new(1, 1 << 40);
    for &(cn, cd, vv, rev) in &[(261i64, 100i64, 7i64, true), (261, 100, 7, false), (6, 1, 7, false), (10, 1, 7, true), (3, 1, 50, true), (8, 3, 7, true)] {
        let c = Q::ratio(cn, cd);
        let io = Q::ratio(1, vv);
        let r = Rect { cl: c, ch: c + tiny, il: io - tiny, ih: io, rev, depth: 0 };
        let d = gradient::bound(&mut num, &r)?;
        out(&format!("probe Delta c={} v={} {} : {}", c, vv, if rev { "rev" } else { "fwd" }, iv(&d, 20)));
        let vr = variance::ratio(&mut num, &Rect { cl: c, ch: c + tiny, il: io - tiny, ih: io, rev, depth: 0 });
        if let Some(vr) = vr {
            out(&format!("probe Var/V lower c={} v={} {} : {}", c, vv, if rev { "rev" } else { "fwd" }, iv(&vr, 20)));
        }
    }
    for &(l, bn, bd) in &[(5i64, 1i64, 3i64), (12, 7, 4), (29, 13, 7), (2, 1, 5), (9, 8, 3)] {
        let e = secant::entropy(&mut num, l, Q::ratio(bn, bd))?;
        out(&format!("probe entropy L={} beta={}/{} : {}", l, bn, bd, iv(&e, 20)));
    }
    for &(m, j, rev, cn, cd) in &[(17i64, 7i64, true, 533i64, 32i64), (4, 7, true, 109, 32), (3, 2, true, 41, 16), (20, 5, false, 79, 4)] {
        let c = Q::ratio(cn, cd);
        let s = Sec { cl: c, ch: c + tiny, m, j, rev, lam0: if m <= 4 { 8 } else { 4 }, pref: if j <= 2 { Q::int(11) } else if m <= 4 { Q::ratio(61, 20) } else { Q::ratio(7, 5) }, first_two: j <= 2, depth: 0 };
        match secant::value(&mut num, &s)? {
            Some((v, parts)) => {
                out(&format!("probe secant c={} m={} j={} {} : value {}", c, m, j, if rev { "rev" } else { "fwd" }, iv(&v, 16)));
                for (n, x) in parts {
                    out(&format!("    {} {}", n, iv(&x, 16)));
                }
            }
            None => out(&format!("probe secant c={} m={} j={} : refused", c, m, j)),
        }
    }
    Ok(())
}

// ------------------------------------------------------------------- main

fn usage() -> ! {
    eprintln!("usage: count-a (all|low|high|probe) [--prec N>=100] [--threads N<=6] [--time-limit SECONDS] [--only PART] [--grad-depth N] [--first-two-depth N]");
    eprintln!("  all: count-low-6 then count-high-5; exit 0 only if both close");
    eprintln!("  low parts:  e1 e11 gradient secants first-two");
    eprintln!("  high parts: e6 e11 variance gradient secants");
    std::process::exit(64);
}

fn main() {
    // A panic message names its source file and line only by the file's
    // last component, so no path of the build machine is printed.
    std::panic::set_hook(Box::new(|info| {
        let loc = info
            .location()
            .map(|l| format!("{}:{}", std::path::Path::new(l.file()).file_name().and_then(|f| f.to_str()).unwrap_or("?"), l.line()))
            .unwrap_or_default();
        eprintln!("panic at {}: {}", loc, panic_message(info.payload()));
    }));
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 2 {
        usage();
    }
    let cmd = args[1].clone();
    // the depth limits are those of the statement (spec.rs); they only decide
    // when a cell is refused, never what is accepted
    let low = LowSpec::reading_copy();
    let mut o = Opts { prec: 128, threads: 6, only: None, grad_depth: low.grad_depth, first_two_depth: low.first_two.max_depth, time_limit: 3600 };
    let mut i = 2;
    while i < args.len() {
        let v = args.get(i + 1).cloned().unwrap_or_else(|| usage());
        match args[i].as_str() {
            "--prec" => o.prec = v.parse().unwrap_or_else(|_| usage()),
            "--threads" => o.threads = v.parse().unwrap_or_else(|_| usage()),
            "--only" => o.only = Some(v),
            "--grad-depth" => o.grad_depth = v.parse().unwrap_or_else(|_| usage()),
            "--first-two-depth" => o.first_two_depth = v.parse().unwrap_or_else(|_| usage()),
            "--time-limit" => o.time_limit = v.parse().unwrap_or_else(|_| usage()),
            _ => usage(),
        }
        i += 2;
    }
    if o.prec < 100 {
        eprintln!("precision below the author's 100 bits is not allowed");
        std::process::exit(64);
    }
    if o.time_limit == 0 {
        eprintln!("the time limit must be at least 1 second");
        std::process::exit(64);
    }
    o.threads = o.threads.clamp(1, 6);
    match cmd.as_str() {
        "probe" => {
            out(&format!("count-a probe  (blind re-implementation; ivl on MPFR {}; precision {} bits; threads {})", ivl::mpfr_version(), o.prec, o.threads));
            match run_probe(&o) {
                Ok(()) => out("PROBE: diagnostic enclosures only; nothing is certified by this command"),
                Err(r) => {
                    out(&format!("{}", r));
                    std::process::exit(2);
                }
            }
        }
        "low" | "high" | "all" => {
            if cmd == "all" && o.only.is_some() {
                eprintln!("--only cannot be used with all");
                std::process::exit(64);
            }
            start_watchdog();
            let list: Vec<&str> = if cmd == "all" { vec!["low", "high"] } else { vec![cmd.as_str()] };
            let names: Vec<&str> = list.iter().map(|c| if *c == "low" { "count-low-6" } else { "count-high-5" }).collect();
            let mut statuses = Vec::new();
            for (k, c) in list.iter().enumerate() {
                statuses.push(certificate(&o, c, &names[k + 1..]));
            }
            std::process::exit(closing::exit_code(&statuses));
        }
        _ => usage(),
    }
}
