//! The certificate driver: ranks on at most 6 worker threads, the closing
//! checks, the transcript and the RESULT line.
//!
//! Threads: each worker takes whole ranks and builds all its own intervals
//! (ivl::Interval is neither Send nor Sync, so the compiler keeps them inside
//! the thread). A worker sends back only text and integers. A panic in a
//! worker is caught and turned into a refusal; a time limit is enforced by
//! the main thread, which stops waiting at the deadline (main.rs then exits,
//! which ends the workers). Nothing waits on a thread without a deadline.

use crate::cell::{self, CellTrace, DMode, Orient, OrientConsts, RankConsts};
use crate::check;
use crate::count;
use crate::cover;
use crate::domain;
use crate::fmtx;
use ivl::Interval;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{mpsc, Arc};
use std::time::{Duration, Instant};

/// Printed significant digits in the summary lines.
pub const DIG: usize = 10;
/// Digits used to carry a bound between threads (rounded in the safe direction).
pub const EXACT_DIG: usize = 40;

#[derive(Clone, Copy, Debug)]
pub struct Opts {
    pub prec: u32,
    pub threads: usize,
    pub max_depth: u32,
    pub dmode: DMode,
    pub cells: bool,
    /// Seconds allowed for one certificate; the run is refused when exceeded.
    pub time_limit_secs: u64,
    /// Testing only: make the worker of this rank panic.
    pub test_panic_rank: Option<i64>,
    /// Testing only: add a refusal at this rank (it can only refuse).
    pub test_refuse_rank: Option<i64>,
}

impl Default for Opts {
    fn default() -> Opts {
        Opts {
            prec: 96,
            threads: 6,
            max_depth: domain::DEFAULT_MAX_DEPTH,
            dmode: DMode::Branch,
            cells: true,
            time_limit_secs: 3600,
            test_panic_rank: None,
            test_refuse_rank: None,
        }
    }
}

/// What the closing checks verified for one orientation of one rank. The
/// cells, depth and worst sum are taken from the list of accepted cells that
/// the cover check verified (not from the counters of the bisection).
#[derive(Clone, Debug)]
pub struct OrientRecord {
    pub rev: bool,
    /// The U_min and eta the evaluation used.
    pub u_min: i64,
    pub eta: i64,
    /// The number of verified cells and their greatest depth.
    pub cells: usize,
    pub depth: u32,
    /// The greatest up(Sum_0+Sum_+) over the verified cells, rounded up with
    /// EXACT_DIG digits.
    pub worst_up: String,
    /// Every closing check of this orientation passed.
    pub passed: bool,
}

/// Everything a worker reports for one rank: text and plain data only.
pub struct RankReport {
    pub k: i64,
    /// The summary line (absent if some gate was not certified).
    pub summary: Option<String>,
    /// Detail lines (gates, checks, cells).
    pub detail: Vec<String>,
    /// Failures, each naming the rank, the cell or count index and the quantity.
    pub failures: Vec<String>,
    /// Upper end of the largest count budget, printed rounded up (None if J_k = 0).
    pub count_up: Option<String>,
    /// The J_k the rank used (count::j_k).
    pub jk: i64,
    /// The count indices i whose budget passed the gate, in order.
    pub count_indices: Vec<i64>,
    /// One record per orientation run, in order.
    pub orient: Vec<OrientRecord>,
    /// The least margin of the rank, check::least_of over every budget's
    /// lo(99/100) - up(bud) and every orientation's lo(999/1000) - up(worst
    /// sum), printed rounded down with EXACT_DIG digits.
    pub least: Option<String>,
    pub secs: f64,
}

pub fn run_rank(k: i64, o: &Opts) -> RankReport {
    if o.test_panic_rank == Some(k) {
        panic!("test panic injected at rank {} (--test-panic-rank)", k);
    }
    let t0 = Instant::now();
    let prec = o.prec;
    let mut detail = Vec::new();
    let mut failures = Vec::new();
    let mut margins: Vec<Interval> = Vec::new();
    // The closing re-checks use the thresholds stated in domain.rs, not the
    // ones held by count.rs and cell.rs.
    let gate_count = Interval::from_ratio(domain::COUNT_GATE.0, domain::COUNT_GATE.1, prec);
    let thr_cell = Interval::from_ratio(domain::SUM_GATE.0, domain::SUM_GATE.1, prec);
    let mut count_indices: Vec<i64> = Vec::new();
    let mut count_sizes: Vec<i64> = Vec::new();

    // ---- K.11: the count budgets at n = 22k ----
    let jk = count::j_k(k);
    let mut count_max: Option<Interval> = None;
    for i in 1..=jk {
        match count::budget(k, i, prec) {
            Ok(b) => {
                let ok = count::below_gate(&b.bud, prec) && b.bud.lt(&gate_count);
                let margin = check::margin(domain::COUNT_GATE.0, domain::COUNT_GATE.1, &b.bud, prec);
                if ok {
                    count_indices.push(b.i);
                }
                count_sizes.push(b.n);
                detail.push(format!(
                    "  count k={} i={} n=22k={}: S_i={} > 0 | P_up={} < 1 | Q_down={} < 1 | {}L_cap={} | bud={} < 99/100 {} (margin >= {})",
                    b.k,
                    b.i,
                    22 * k,
                    fmtx::iv(&b.s, 12),
                    fmtx::iv(&b.p_up, 12),
                    fmtx::iv(&b.q_down, 12),
                    match &b.lost {
                        Some(l) => format!("lost={} < 1 | ", fmtx::iv(l, 12)),
                        None => String::new(),
                    },
                    fmtx::iv(&b.l_cap, 12),
                    fmtx::iv(&b.bud, 12),
                    if ok { "CERTIFIED" } else { "NOT CERTIFIED" },
                    fmtx::lo(&margin, 6)
                ));
                if !ok {
                    failures.push(format!(
                        "REFUSED rank {} count index i={}: bud = {} not definitely below 99/100",
                        k,
                        i,
                        fmtx::iv(&b.bud, 20)
                    ));
                }
                margins.push(margin);
                count_max = Some(match count_max {
                    None => b.bud.clone(),
                    Some(m) => m.max(&b.bud),
                });
            }
            Err(f) => failures.push(format!(
                "REFUSED rank {} count index i={}: gate '{}' not certified, value {}",
                f.k, f.i, f.gate, f.value
            )),
        }
    }
    if jk == 0 {
        detail.push(format!("  count k={}: J_k = 0, no counting node", k));
    }
    // Closing check of the counts against the stated domain: J_k, every
    // index 1 to J_k exactly once, each evaluated at n = 22k, the gate 99/100.
    let jk_stated = domain::jk(k);
    if jk_stated != Some(jk) {
        failures.push(format!("REFUSED rank {}: J_k = {} used, the domain states {:?}", k, jk, jk_stated));
    }
    let want_idx: Vec<i64> = (1..=jk_stated.unwrap_or(-1)).collect();
    if count_indices != want_idx {
        failures.push(format!("REFUSED rank {}: the count indices certified are {:?}, the domain states {:?}", k, count_indices, want_idx));
    }
    if count_sizes.iter().any(|&n| n != domain::C_MIN * k) || count_sizes.len() != want_idx.len() {
        failures.push(format!("REFUSED rank {}: the budgets were evaluated at n = {:?}, the domain states n = {}k = {}", k, count_sizes, domain::C_MIN, domain::C_MIN * k));
    }
    if count::COUNT_THRESHOLD != domain::COUNT_GATE {
        failures.push(format!("REFUSED rank {}: the count gate {:?} is not the stated {:?}", k, count::COUNT_THRESHOLD, domain::COUNT_GATE));
    }
    let count_up = count_max.as_ref().map(|m| fmtx::up(m, EXACT_DIG));
    let count_field = match &count_max {
        None => "0".to_string(),
        Some(m) => fmtx::iv(m, DIG),
    };

    // ---- K.25: the two covers ----
    let rc = RankConsts::new(k, prec);
    let mut orient = Vec::new();
    let mut fields = Vec::new();
    if o.test_refuse_rank == Some(k) {
        failures.push(format!("REFUSED rank {}: refusal injected for testing (--test-refuse-rank)", k));
    }
    for or in Orient::both(k) {
        let oc = OrientConsts::new(&rc, or);
        let rev = or.rev;
        match cover::cover(&rc, &oc, o.max_depth, o.dmode) {
            Ok(rep) => {
                let wl = &rep.leaves[rep.worst_idx];
                // The cells, depth and worst sum of the record, from the list of
                // accepted cells that the checks below verify.
                let v_cells = rep.leaves.len();
                let v_depth = rep.leaves.iter().map(|l| l.d).max().unwrap_or(0);
                let mut v_worst = rc.zero.clone();
                for l in &rep.leaves {
                    v_worst = v_worst.max(&l.total.upper());
                }
                let margin = check::margin(domain::SUM_GATE.0, domain::SUM_GATE.1, &v_worst, prec);
                // the exact cover check, the ends, every sum against a rebuilt 999/1000
                let cc = match check::leaf_ends(&rep.leaves) {
                    Some(e) => check::check_cover(&e),
                    None => check::CoverCheck { cells: rep.leaves.len(), inside: false, disjoint: false, measure_one: false, measure: None },
                };
                let ends_ok = check::ends_exact(&rep.leaves);
                let sums_ok = check::sums_below_999(&rep.leaves, prec);
                let worst_ok = rep.worst.lt(&thr_cell) && v_worst.lt(&thr_cell);
                // The records are what was evaluated, the constants
                // are the stated ones, the counters agree with the verified list
                let reeval_ok = check::leaves_reevaluate(&rc, &oc, &rep.leaves, o.dmode);
                let consts_bad = check::constants_as_stated(&rc, &oc, o.dmode);
                let agree = check::same(&v_worst, &rep.worst) && v_depth == rep.max_depth && v_cells == cc.cells && v_depth <= o.max_depth;
                let closed = rep.contiguous && worst_ok && cc.ok() && ends_ok && sums_ok && reeval_ok && consts_bad.is_empty() && agree;
                if !reeval_ok {
                    failures.push(format!("REFUSED rank {} {}: an accepted cell evaluated again at its stored ends does not give its stored sums", k, or.name()));
                }
                for b in &consts_bad {
                    failures.push(format!("REFUSED rank {} {}: {}", k, or.name(), b));
                }
                if !agree {
                    failures.push(format!(
                        "REFUSED rank {} {}: the bisection's counters (depth {}, worst {}) disagree with the verified cells (cells {}, depth {}, worst {})",
                        k,
                        or.name(),
                        rep.max_depth,
                        fmtx::up(&rep.worst, 20),
                        v_cells,
                        v_depth,
                        fmtx::up(&v_worst, 20)
                    ));
                }
                detail.push(format!(
                    "  {} (U_min={}, eta={}): cells {}, greatest depth {}, evaluated {}, splits {} (refused {}, sum not below .999 {}), tiling of [0,1] exact: {}, greatest up(Sum_0+Sum_+) = {} < 999/1000 on [{},{}] (margin >= {})",
                    or.name(),
                    oc.o.u_min,
                    oc.o.eta,
                    rep.leaves.len(),
                    rep.max_depth,
                    rep.evaluated,
                    rep.split_refused + rep.split_over,
                    rep.split_refused,
                    rep.split_over,
                    rep.contiguous,
                    fmtx::up(&rep.worst, 20),
                    fmtx::dyadic(wl.a, wl.d),
                    fmtx::dyadic(wl.a + 1, wl.d),
                    fmtx::lo(&margin, 6)
                ));
                let opt = |x: &Option<Interval>, lower: bool| match x {
                    None => "none".to_string(),
                    Some(v) => {
                        if lower {
                            fmtx::lo(v, 6)
                        } else {
                            fmtx::up(v, 6)
                        }
                    }
                };
                detail.push(format!(
                    "  {} decision distances (diagnostic, not a gate): least lo(Sum)-999/1000 over splits for the sum {}; greatest failing lower end over refusals {} (straddling or undefined: {}); least lo(D_low) {} and least g {} over the roots of accepted cells",
                    or.name(),
                    opt(&rep.over_excess_min, true),
                    opt(&rep.refusal_lo_max, false),
                    rep.refusal_straddle,
                    opt(&rep.acc_min_dlow, true),
                    opt(&rep.acc_min_g, true)
                ));
                detail.push(format!(
                    "  {} cover check (exact rationals): {} cells, all inside [0,1]: {}, pairwise interior-disjoint: {}, lengths sum to {}, equal to 1, the length of [0,1]: {}; ends evaluated exactly at a/2^d and (a+1)/2^d: {}; every up(Sum_0+Sum_+) < 999/1000 rebuilt: {}; check passed: {}",
                    or.name(),
                    cc.cells,
                    cc.inside,
                    cc.disjoint,
                    match cc.measure {
                        Some(m) => format!("{}/{}", m.num(), m.den()),
                        None => "(overflow)".to_string(),
                    },
                    cc.measure_one,
                    ends_ok,
                    sums_ok,
                    cc.ok() && ends_ok && sums_ok
                ));
                if o.cells {
                    for l in &rep.leaves {
                        detail.push(format!(
                            "    cell {} k={} [{},{}] depth {} Sum_0={} Sum_+={} up(total)={} < 0.999",
                            if rev { "rev" } else { "fwd" },
                            k,
                            fmtx::dyadic(l.a, l.d),
                            fmtx::dyadic(l.a + 1, l.d),
                            l.d,
                            fmtx::iv(&l.sum0, 12),
                            fmtx::iv(&l.sump, 12),
                            fmtx::up(&l.total, 12)
                        ));
                    }
                }
                if !closed {
                    failures.push(format!(
                        "REFUSED rank {} {}: cover check failed (tiling {}, exact rational check {}, ends exact {}, every sum below 999/1000 {}, worst {})",
                        k,
                        or.name(),
                        rep.contiguous,
                        cc.ok(),
                        ends_ok,
                        sums_ok && worst_ok,
                        fmtx::up(&rep.worst, 12)
                    ));
                }
                margins.push(margin);
                fields.push(format!("{} {} {} {}", or.name(), rep.leaves.len(), rep.max_depth, fmtx::up(&rep.worst, DIG)));
                orient.push(OrientRecord {
                    rev,
                    u_min: oc.o.u_min,
                    eta: oc.o.eta,
                    cells: v_cells,
                    depth: v_depth,
                    worst_up: fmtx::up(&v_worst, EXACT_DIG),
                    passed: closed,
                });
            }
            Err(f) => {
                failures.push(format!(
                    "REFUSED rank {} {}: cell [{},{}] at depth {} (the depth limit {}) is rejected: {}",
                    k,
                    or.name(),
                    fmtx::dyadic(f.a, f.d),
                    fmtx::dyadic(f.a + 1, f.d),
                    f.d,
                    o.max_depth,
                    f.reason
                ));
            }
        }
    }
    let summary = if failures.is_empty() {
        Some(format!(
            "rank {} c>= 22 forward-count {} count-max {} {} {}",
            k, jk, count_field, fields[0], fields[1]
        ))
    } else {
        None
    };
    RankReport {
        k,
        summary,
        detail,
        failures,
        count_up,
        jk,
        count_indices,
        orient,
        least: check::least_of(&margins).map(|m| fmtx::lo(&m, EXACT_DIG)),
        secs: t0.elapsed().as_secs_f64(),
    }
}

/// How a certificate ended.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Status {
    /// A whole certificate of domain::CERTS closed.
    Closed,
    /// A run of a subrange of ranks (`ranks A B`) closed. Its RESULT line says
    /// status=PARTIAL, never CLOSED: it is not a certificate (exit 0).
    Partial,
    /// Some gate or closing check was not certified, or the transcript could
    /// not be written (exit 2).
    Refused(String),
    /// The time limit was exceeded (exit 3).
    TimedOut(String),
    /// A worker panicked or stopped without reporting (exit 4).
    Panicked(String),
}

impl Status {
    pub fn exit_code(&self) -> u8 {
        match self {
            Status::Closed | Status::Partial => 0,
            Status::Refused(_) => 2,
            Status::TimedOut(_) => 3,
            Status::Panicked(_) => 4,
        }
    }
}

/// The exit code of a run from the statuses of what it ran: 1 for an empty
/// list, else the largest code of the list (0 only if every entry closed).
pub fn exit_code(statuses: &[Status]) -> u8 {
    match statuses.iter().map(|s| s.exit_code()).max() {
        None => 1,
        Some(c) => c,
    }
}

/// The exit code of `all`: 0 only if there is one status per certificate of
/// domain::CERTS and every one is Closed; otherwise nonzero (at least 2).
pub fn exit_code_all(statuses: &[Status]) -> u8 {
    let c = exit_code(statuses);
    if c == 0 && (statuses.len() != domain::CERTS.len() || statuses.iter().any(|s| *s != Status::Closed)) {
        2
    } else {
        c
    }
}

/// What a run covers: a whole certificate of domain::CERTS, or a subrange.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Scope {
    Whole(domain::Cert),
    Part { a: i64, b: i64 },
}

impl Scope {
    pub fn name(&self) -> String {
        match self {
            Scope::Whole(c) => c.name.to_string(),
            Scope::Part { a, b } => format!("ranks-{}-{}", a, b),
        }
    }
    /// The ranks of the scope: for a whole certificate, as domain.rs states them.
    pub fn ranks(&self) -> (i64, i64) {
        match self {
            Scope::Whole(c) => (c.k_lo, c.k_hi),
            Scope::Part { a, b } => (*a, *b),
        }
    }
}

pub struct CertRun {
    /// The name printed in the RESULT line.
    pub name: String,
    /// The transcript, ending with the RESULT line.
    pub lines: Vec<String>,
    pub status: Status,
}

/// Turn a run into a refusal (for example when its transcript could not be
/// written): the RESULT line, the last line, is replaced by a REFUSED line,
/// and a run that had closed gets the status Refused. A run that had already
/// failed keeps its status and its line.
pub fn refuse_run(run: &mut CertRun, why: &str) {
    if matches!(run.status, Status::Closed | Status::Partial) {
        let line = result_refused(&run.name, why);
        match run.lines.last_mut() {
            Some(l) if l.starts_with("RESULT") => *l = line,
            _ => run.lines.push(line),
        }
        run.status = Status::Refused(why.to_string());
    }
}

enum Msg {
    Done(RankReport),
    Panicked(i64, String),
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

/// Run the ranks on o.threads workers; wait at most until `deadline`.
fn run_pool(ranks: Vec<i64>, o: &Opts, deadline: Instant) -> Result<Vec<RankReport>, Status> {
    let total = ranks.len();
    let ranks = Arc::new(ranks);
    let next = Arc::new(AtomicUsize::new(0));
    let stop = Arc::new(AtomicBool::new(false));
    let (tx, rx) = mpsc::channel::<Msg>();
    for _ in 0..o.threads.clamp(1, 6) {
        let ranks = Arc::clone(&ranks);
        let next = Arc::clone(&next);
        let stop = Arc::clone(&stop);
        let tx = tx.clone();
        let o = *o;
        std::thread::spawn(move || loop {
            if stop.load(Ordering::SeqCst) {
                break;
            }
            let idx = next.fetch_add(1, Ordering::SeqCst);
            if idx >= ranks.len() {
                break;
            }
            let k = ranks[idx];
            let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| run_rank(k, &o)));
            let msg = match r {
                Ok(rep) => Msg::Done(rep),
                Err(p) => Msg::Panicked(k, panic_text(&*p)),
            };
            if tx.send(msg).is_err() {
                break;
            }
        });
    }
    drop(tx);
    let mut out = Vec::new();
    while out.len() < total {
        let now = Instant::now();
        if now >= deadline {
            stop.store(true, Ordering::SeqCst);
            return Err(Status::TimedOut(format!(
                "the time limit of {} seconds was exceeded after {} of {} ranks",
                o.time_limit_secs,
                out.len(),
                total
            )));
        }
        match rx.recv_timeout(deadline - now) {
            Ok(Msg::Done(r)) => out.push(r),
            Ok(Msg::Panicked(k, m)) => {
                stop.store(true, Ordering::SeqCst);
                return Err(Status::Panicked(format!("a worker thread panicked at rank {}: {}", k, m)));
            }
            Err(mpsc::RecvTimeoutError::Timeout) => continue,
            Err(mpsc::RecvTimeoutError::Disconnected) => {
                return Err(Status::Panicked(format!(
                    "the worker threads stopped after reporting {} of {} ranks",
                    out.len(),
                    total
                )));
            }
        }
    }
    Ok(out)
}

/// The statement's domain in words (domain::domain_text).
pub fn domain_words(a: i64, b: i64, max_depth: u32) -> String {
    domain::domain_text(a, b, max_depth)
}

fn sanitize(s: &str) -> String {
    s.replace('"', "'").replace('\n', " ")
}

pub fn result_closed(name: &str, cells: usize, depth: u32, least: &str, prec: u32, domain: &str) -> String {
    result_line(name, "CLOSED", cells, depth, least, prec, domain)
}

/// The RESULT line of a subrange run: the same fields, status=PARTIAL.
pub fn result_partial(name: &str, cells: usize, depth: u32, least: &str, prec: u32, domain: &str) -> String {
    result_line(name, "PARTIAL", cells, depth, least, prec, domain)
}

fn result_line(name: &str, status: &str, cells: usize, depth: u32, least: &str, prec: u32, domain: &str) -> String {
    format!(
        "RESULT unit={} certificate={} status={} cells={} depth={} least={} prec={} domain=\"{}\"",
        domain::UNIT,
        name,
        status,
        cells,
        depth,
        least,
        prec,
        sanitize(domain)
    )
}

pub fn result_refused(name: &str, reason: &str) -> String {
    format!("RESULT unit=lowrank certificate={} status=REFUSED reason=\"{}\"", name, sanitize(reason))
}

/// Run one certificate (or a subrange): ranks a..=b, both orientations,
/// every gate, then the closing checks of completeness.
pub fn run_certificate(scope: Scope, o: &Opts) -> CertRun {
    let name_s = scope.name();
    let name = name_s.as_str();
    let (a, b) = scope.ranks();
    let t0 = Instant::now();
    let deadline = t0 + Duration::from_secs(o.time_limit_secs);
    let prec = o.prec;
    let mut lines: Vec<String> = Vec::new();
    lines.push(format!("# lowrank {}: ranks {} to {} (blind re-implementation of part K, K.11 and K.14 to K.25)", name, a, b));
    lines.push(format!(
        "# arithmetic: ivl outward MPFR intervals, precision {} bits; depth limit {}; D2 end choice: {}; threads {}",
        prec,
        o.max_depth,
        match o.dmode {
            DMode::Branch => "interval test C >= 0",
            DMode::Min => "branch-free minimum",
        },
        o.threads
    ));
    lines.push("# gates: S_i > 0, lost < 1, P_up < 1, Q_down < 1, every bud < 99/100; every accepted cell up(Sum_0+Sum_+) < lo(999/1000)".to_string());
    lines.push("# summary line: rank k c>= 22 forward-count J_k count-max [lo,hi] forward <cells> <depth> <worst up> reverse <cells> <depth> <worst up>".to_string());
    let rc3 = RankConsts::new(3, prec);
    lines.push(format!(
        "# thresholds held by the program: a cell is accepted when up(Sum_0+Sum_+) < lo({}) (cell::SUM_THRESHOLD = {}/{}); a budget passes when up(bud) < lo({}) (count::COUNT_THRESHOLD = {}/{}); the closing checks rebuild 999/1000 and 99/100 from the statement of the domain (domain.rs)",
        rc3.thr.to_decimal_string(30),
        cell::SUM_THRESHOLD.0,
        cell::SUM_THRESHOLD.1,
        Interval::from_ratio(count::COUNT_THRESHOLD.0, count::COUNT_THRESHOLD.1, prec).to_decimal_string(30),
        count::COUNT_THRESHOLD.0,
        count::COUNT_THRESHOLD.1
    ));
    lines.push(format!("# time limit for this certificate: {} s", o.time_limit_secs));

    let refused_early = |lines: &mut Vec<String>, why: String| {
        lines.push(format!("# REFUSED certificate {}: {}", name, why));
        lines.push(format!("# certificate {}: NOT CLOSED; seconds {:.2}", name, t0.elapsed().as_secs_f64()));
        lines.push(result_refused(name, &why));
    };
    // A whole certificate runs exactly the ranks domain.rs states for it.
    if let Scope::Whole(c) = scope {
        if domain::cert(c.name) != Some(c) {
            let why = format!("certificate {} is not one of the stated certificates", c.name);
            refused_early(&mut lines, why.clone());
            return CertRun { name: name_s.clone(), lines, status: Status::Refused(why) };
        }
    }
    if !(domain::RANK_MIN <= a && a <= b && b <= domain::RANK_MAX) {
        let why = format!("the ranks {} to {} are not inside the stated ranks {} to {}", a, b, domain::RANK_MIN, domain::RANK_MAX);
        refused_early(&mut lines, why.clone());
        return CertRun { name: name_s.clone(), lines, status: Status::Refused(why) };
    }

    // Larger ranks first, for load balance.
    let ranks: Vec<i64> = (a..=b).rev().collect();
    let mut results = match run_pool(ranks, o, deadline) {
        Ok(r) => r,
        Err(st) => {
            let why = match &st {
                Status::TimedOut(s) | Status::Panicked(s) | Status::Refused(s) => s.clone(),
                Status::Closed | Status::Partial => String::new(),
            };
            lines.push(format!("# REFUSED certificate {}: {}", name, why));
            lines.push(format!("# certificate {}: NOT CLOSED; seconds {:.2}", name, t0.elapsed().as_secs_f64()));
            lines.push(result_refused(name, &why));
            return CertRun { name: name_s.clone(), lines, status: st };
        }
    };
    results.sort_by_key(|r| r.k);

    let mut all_ok = true;
    let mut first_failure: Option<String> = None;
    let mut n_fail = 0usize;
    let mut fail = |f: String, first_failure: &mut Option<String>, all_ok: &mut bool| {
        *all_ok = false;
        n_fail += 1;
        if first_failure.is_none() {
            *first_failure = Some(f);
        }
    };
    let thr = Interval::from_ratio(domain::SUM_GATE.0, domain::SUM_GATE.1, prec);
    let gate_count = Interval::from_ratio(domain::COUNT_GATE.0, domain::COUNT_GATE.1, prec);
    let mut least_cover: Option<(Interval, String)> = None;
    let mut least_count: Option<(Interval, String)> = None;
    // the rank margins, for check::least_of
    let mut rank_least: Vec<Interval> = Vec::new();
    // the verified records of the certificate, from which cells and depth come
    let mut verified: Vec<OrientRecord> = Vec::new();
    for r in &results {
        if let Some(sl) = &r.summary {
            lines.push(sl.clone());
        }
        lines.extend(r.detail.iter().cloned());
        for f in &r.failures {
            lines.push(format!("# {}", f));
            eprintln!("{}", f);
            fail(f.clone(), &mut first_failure, &mut all_ok);
        }
        lines.push(format!("  rank {} seconds {:.2}", r.k, r.secs));
        if r.failures.is_empty() {
            // completeness of the rank: a summary, J_k as stated, the count
            // indices 1 to J_k, and both halves, forward then reversed, each
            // with every closing check passed
            let halves: Vec<bool> = r.orient.iter().map(|x| x.rev).collect();
            let want_idx: Vec<i64> = (1..=domain::jk(r.k).unwrap_or(-1)).collect();
            if r.summary.is_none()
                || domain::jk(r.k) != Some(r.jk)
                || r.count_indices != want_idx
                || halves != domain::HALVES.to_vec()
                || !r.orient.iter().all(|x| x.passed && domain::u_min_eta(r.k, x.rev) == Some((x.u_min, x.eta)))
            {
                fail(format!("rank {}: the rank's records are incomplete or differ from the stated domain", r.k), &mut first_failure, &mut all_ok);
                continue;
            }
            for x in &r.orient {
                // margin from the rounded-up print of the worst sum (a valid upper bound)
                let wi = Interval::from_decimal(&x.worst_up, prec).unwrap_or_else(|_| Interval::undefined(prec));
                let m = (&thr.lower() - &wi.upper()).lower();
                let better = match &least_cover {
                    None => true,
                    Some((cur, _)) => m.lt(cur),
                };
                if better {
                    least_cover = Some((m, format!("rank {} {}", r.k, if x.rev { "reverse" } else { "forward" })));
                }
                verified.push(x.clone());
            }
            if let Some(cu) = &r.count_up {
                let ci = Interval::from_decimal(cu, prec).unwrap_or_else(|_| Interval::undefined(prec));
                let m = (&gate_count.lower() - &ci.upper()).lower();
                let better = match &least_count {
                    None => true,
                    Some((cur, _)) => m.lt(cur),
                };
                if better {
                    least_count = Some((m, format!("rank {}", r.k)));
                }
            }
            // the rank's least margin, printed rounded down: its lower end is a lower bound
            match r.least.as_deref().map(|s| Interval::from_decimal(s, 256)) {
                Some(Ok(v)) if v.is_finite() => rank_least.push(v.lower()),
                _ => fail(format!("rank {}: no margin was recorded", r.k), &mut first_failure, &mut all_ok),
            }
        }
    }
    // Completeness of the certificate: every rank of a..=b exactly once, and
    // two verified halves per rank, before anything is closed.
    let got: Vec<i64> = results.iter().map(|r| r.k).collect();
    if let Err(e) = check::ranks_complete(a, b, &got) {
        lines.push(format!("# REFUSED certificate {}: {}", name, e));
        fail(e, &mut first_failure, &mut all_ok);
    }
    let n_ranks = (b - a + 1) as usize;
    let n_orient = domain::HALVES.len() * n_ranks;
    if all_ok && (verified.len() != n_orient || rank_least.len() != n_ranks) {
        fail(
            format!("the closing checks passed at {} of {} rank-orientations and {} of {} ranks", verified.len(), n_orient, rank_least.len(), n_ranks),
            &mut first_failure,
            &mut all_ok,
        );
    }
    let secs = t0.elapsed().as_secs_f64();
    if all_ok {
        let cells_f: usize = verified.iter().filter(|x| !x.rev).map(|x| x.cells).sum();
        let cells_r: usize = verified.iter().filter(|x| x.rev).map(|x| x.cells).sum();
        let depth = verified.iter().map(|x| x.depth).max().unwrap_or(0);
        lines.push(format!(
            "# closing checks: every budget re-checked against 99/100; at {} of {} rank-orientations the cover of [0,1] was checked in exact rationals (inside, pairwise interior-disjoint, lengths summing to 1), the cell ends were checked exact and every accepted sum was re-checked against 999/1000",
            verified.len(),
            n_orient
        ));
        lines.push(format!(
            "# closing checks of completeness: the ranks {} to {} each reported exactly once; at every rank J_k, the count indices 1 to J_k and n = {}k of every budget as stated; both halves, with U_min, eta, the prefactor exponents, the floor Z_min the cells computed and the threshold as stated; every accepted cell evaluated again at its ends with its stored sums",
            a,
            b,
            domain::C_MIN
        ));
        let whole = matches!(scope, Scope::Whole(_));
        lines.push(format!(
            "# certificate {}: {}. ranks {} to {}: every count budget below 99/100, both covers of [0,1] closed; cells forward {} reverse {}",
            name,
            if whole { "CLOSED" } else { "CLOSED ON THIS SUBRANGE ONLY (not a certificate)" },
            a,
            b,
            cells_f,
            cells_r
        ));
        if let Some((m, w)) = &least_cover {
            lines.push(format!("# least cover margin 999/1000 - worst sum >= {} ({})", fmtx::lo(m, 8), w));
        }
        if let Some((m, w)) = &least_count {
            lines.push(format!("# least count margin 99/100 - count-max >= {} ({})", fmtx::lo(m, 8), w));
        }
        lines.push(format!("# seconds {:.2}", secs));
        let least = match &check::least_of(&rank_least) {
            Some(m) => fmtx::plain_lo(m, 10),
            None => "none".to_string(),
        };
        let dom = domain::domain_text(a, b, o.max_depth);
        if whole {
            lines.push(result_closed(name, cells_f + cells_r, depth, &least, prec, &dom));
            CertRun { name: name_s.clone(), lines, status: Status::Closed }
        } else {
            lines.push(result_partial(name, cells_f + cells_r, depth, &least, prec, &dom));
            CertRun { name: name_s.clone(), lines, status: Status::Partial }
        }
    } else {
        lines.push(format!("# certificate {}: NOT CLOSED (see the REFUSED lines); seconds {:.2}", name, secs));
        let reason = match &first_failure {
            Some(f) if n_fail > 1 => format!("{} gates not certified; the first: {}", n_fail, f.trim_start_matches("REFUSED ")),
            Some(f) => f.trim_start_matches("REFUSED ").to_string(),
            None => "a gate was not certified".to_string(),
        };
        lines.push(result_refused(name, &reason));
        CertRun { name: name_s.clone(), lines, status: Status::Refused(reason) }
    }
}

/// The worked numbers of K.26 and the K.11 table rows (a check, not a certificate).
pub fn worked_lines(o: &Opts) -> (Vec<String>, bool) {
    let prec = o.prec;
    let mut out = Vec::new();
    out.push(format!("# worked numbers of K.26 and the K.11 table rows, precision {} bits", prec));
    let rc = RankConsts::new(3, prec);
    let oc = OrientConsts::new(&rc, Orient::forward(3));
    let xlo = Interval::zero(prec);
    let xhi = Interval::from_ratio(1, 4, prec);
    let mut tr = CellTrace::new(prec);
    out.push("k=3 forward cell [0,1/4]:".to_string());
    match cell::eval(&rc, &oc, &xlo, &xhi, o.dmode, Some(&mut tr)) {
        cell::Outcome::Sums { sum0, sump, .. } => {
            for t in &tr.roots {
                out.push(format!(
                    "  q={} h={} l={} D1={} D2={} Dlow.lo={} d={} g={} Z*={} charge={}",
                    t.q,
                    t.h,
                    t.l,
                    t.d1.to_decimal_string(12),
                    t.d2.to_decimal_string(12),
                    fmtx::lo(&t.dlow, 12),
                    fmtx::lo(&t.d, 12),
                    fmtx::lo(&t.g, 12),
                    t.zstar.to_decimal_string(12),
                    t.ch.to_decimal_string(13)
                ));
            }
            out.push(format!(
                "  r_lo={} r_hi={} Z_min={} R2max={}",
                tr.r_lo.to_decimal_string(12),
                tr.r_hi.to_decimal_string(12),
                tr.z_min.to_decimal_string(12),
                tr.r2max.to_decimal_string(12)
            ));
            out.push(format!("  Sum_0 = {}  (copy: < .012910; Arb cell [0.01290909607 +/- 1.7e-12])", fmtx::iv(&sum0, 13)));
            out.push(format!("  Sum_+ = {}  (copy: < .432596; Arb cell [0.4325953988 +/- 3.2e-11])", fmtx::iv(&sump, 13)));
            out.push(format!("  total = {}  (copy: 0.4455044949)", fmtx::iv(&(&sum0 + &sump), 13)));
        }
        cell::Outcome::Refused { q, h, what, value } => {
            out.push(format!("  refused at ({},{}): {} = {}", q, h, what, value.to_decimal_string(12)));
            return (out, false);
        }
    }
    for (k, i) in [(5, 1), (9, 1), (10, 1), (10, 2), (64, 1), (64, 2)] {
        match count::budget(k, i, prec) {
            Ok(b) => out.push(format!(
                "k={} i={}: S_i={} P_up={} Q_down={} L_cap={} bud={}",
                k,
                i,
                fmtx::iv(&b.s, 11),
                fmtx::iv(&b.p_up, 11),
                fmtx::iv(&b.q_down, 11),
                fmtx::iv(&b.l_cap, 11),
                fmtx::iv(&b.bud, 11)
            )),
            Err(f) => out.push(format!("k={} i={}: gate {} failed, {}", k, i, f.gate, f.value)),
        }
    }
    (out, true)
}
