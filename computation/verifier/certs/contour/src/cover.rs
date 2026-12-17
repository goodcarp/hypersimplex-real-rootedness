//! The cover of a prism (I.1 MACHINE items 1 to 5; J.19), run on at most
//! six std::threads. The tree is deterministic: whether a cell is accepted
//! depends only on the cell, so the order in which threads take cells
//! changes nothing but the order of work.
//!
//! `ivl::Interval` is not Send, so every thread owns its own `Ctx`, tasks
//! are exact rationals, and results come back as decimal strings printed in
//! the adverse direction (a lower end rounded down, an upper end rounded up),
//! which the main thread reads back with `Interval::from_decimal`.
//!
//! Failure handling. A panic inside a worker (an `expect`, an
//! i128 overflow under overflow-checks, anything) is caught and sent to the
//! main thread, which stops the run with a refusal. The main thread waits
//! for messages with a timeout of 250 ms and tests the time limit on every
//! wake-up, so a lost or stuck cell cannot hang the run. On a refusal the
//! main thread does not wait for the workers. After the last cell the main
//! thread checks the finished cover in exact rationals (src/check.rs) and
//! refuses the run if the check fails.

use crate::cert::{accepts, cert, lo_str, s, up_str, CellIn, CertOut, Ctx, I};
use crate::check::{check_cover, Cell, Domain, Report};
use crate::q::Q;
use std::collections::BTreeMap;
use std::io::Write;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::mpsc::{self, RecvTimeoutError};
use std::sync::{Arc, Condvar, Mutex};
use std::time::{Duration, Instant};

#[derive(Clone, Copy, Debug)]
pub struct Task {
    pub clo: Q,
    pub chi: Q,
    pub r1: Q,
    pub r2: Q,
    pub t1: Q,
    pub t2: Q,
    pub depth: u32,
    pub rc: usize,
}

impl Task {
    pub fn show(&self) -> String {
        format!("[{},{}] x [{},{}] x [{},{}]", self.clo, self.chi, self.r1, self.r2, self.t1, self.t2)
    }

    pub fn cell(&self) -> Cell {
        Cell { clo: self.clo, chi: self.chi, r1: self.r1, r2: self.r2, t1: self.t1, t2: self.t2 }
    }

    /// The split of I.1 item 4: the first coordinate attaining the largest
    /// of 5 (c_hi - c_lo), r2 - r1, (t2 - t1)/4 is halved at its exact
    /// midpoint; (lower half, upper half), one level deeper.
    pub fn split(&self) -> (Task, Task) {
        let wc = Q::int(5).mul(self.chi.sub(self.clo));
        let wr = self.r2.sub(self.r1);
        let wt = self.t2.sub(self.t1).mul(Q::new(1, 4));
        let mut a = *self;
        let mut b = *self;
        a.depth += 1;
        b.depth += 1;
        if wc >= wr && wc >= wt {
            let m = self.clo.mid(self.chi);
            a.chi = m;
            b.clo = m;
        } else if wr >= wt {
            let m = self.r1.mid(self.r2);
            a.r2 = m;
            b.r1 = m;
        } else {
            let m = self.t1.mid(self.t2);
            a.t2 = m;
            b.t1 = m;
        }
        (a, b)
    }
}

#[derive(Clone, Debug)]
pub struct Prism {
    pub name: &'static str,
    pub cl: Q,
    pub ch: Q,
    pub kfl: i64,
    pub tlo: Q,
    pub thi: Q,
    /// The constant M_P of Table I.1 (the chapter 10 value), as written.
    pub mp: &'static str,
}

impl Prism {
    pub fn domain(&self) -> Domain {
        Domain { cl: self.cl, ch: self.ch, tlo: self.tlo, thi: self.thi }
    }

    pub fn mp_q(&self) -> Q {
        Q::parse(self.mp).expect("M_P of Table I.1")
    }
}

/// The ten prisms of Table I.1, built from their statement
/// (src/statement.rs, where every domain constant is written once).
pub fn prisms() -> Vec<Prism> {
    crate::statement::TABLE.iter().map(|r| r.prism()).collect()
}

/// The least of a list of lower ends: the index of the first smallest entry
/// (an entry replaces the one kept so far only when it is certainly smaller,
/// `lt`; of equal entries the first is kept). The RESULT field least is the
/// entry at this index of the lower ends of the accepted leaves' margins,
/// in the order the leaves were booked.
pub fn least_index(lowers: &[I]) -> Option<usize> {
    let mut best: Option<usize> = None;
    for (i, x) in lowers.iter().enumerate() {
        match best {
            None => best = Some(i),
            Some(b) => {
                if x.lt(&lowers[b]) {
                    best = Some(i)
                }
            }
        }
    }
    best
}

/// The points N_lo, N_hi of a cell (I.1 item 3): N_lo the lower end of
/// r1/sqrt(k_fl c_hi), N_hi the upper end of r2/sqrt(k_fl c_lo).
pub fn cell_in(cx: &Ctx, kfl: i64, t: &Task) -> CellIn {
    let k = cx.k(kfl);
    let nlo = (&cx.qq(&t.r1) / &(&k * &cx.qq(&t.chi)).sqrt()).lower();
    let nhi = (&cx.qq(&t.r2) / &(&k * &cx.qq(&t.clo)).sqrt()).upper();
    CellIn { clo: t.clo, chi: t.chi, nlo, nhi, t1: t.t1, t2: t.t2 }
}

/// Gate names, and whether the adverse end is the upper ('U', value must
/// stay below the threshold) or the lower ('L', value must stay above).
pub const GATES: [(&str, char, &str); 15] = [
    ("margin (lower end)", 'L', "> 0"),
    ("near - loss (lower end)", 'L', "> 0"),
    ("n_box (lower end)", 'L', "> e and > 2"),
    ("logit search steps per side", 'U', "<= 8"),
    ("|tN sigma| seen by hp (upper end)", 'U', "< 6"),
    ("lower ends of [d-], [d+]", 'L', "> 0"),
    ("V_lo (lower end)", 'L', "> 0"),
    ("R_sq / B_loc^2 (upper end)", 'U', "< 1"),
    ("y_A sqrt(n_box V_lo) (lower end)", 'L', "> 4"),
    ("r_loc (upper end)", 'U', "< 5"),
    ("g_loc (lower end)", 'L', "> 0"),
    ("rbar of H_J^ref (upper end)", 'U', "< 6"),
    ("1/(2B_loc^2) - e_loc (lower end)", 'L', "> 0"),
    ("g_lg (lower end)", 'L', "> 0"),
    ("weight test of J.11 (upper end)", 'U', "< 1"),
];

pub fn gate_strings(o: &CertOut) -> Vec<String> {
    let g = &o.gates;
    vec![
        lo_str(&o.margin, 40),
        lo_str(&g.near_loss, 40),
        lo_str(&g.nbox, 40),
        format!("{}", g.logit_steps),
        up_str(&g.hp_arg, 40),
        lo_str(&g.dpos, 40),
        lo_str(&g.vlo, 40),
        up_str(&g.rsq_ratio, 40),
        lo_str(&g.ya_check, 40),
        up_str(&g.rloc, 40),
        lo_str(&g.gloc, 40),
        up_str(&g.rbar, 40),
        lo_str(&g.rem, 40),
        lo_str(&g.glg, 40),
        up_str(&g.wtest, 40),
    ]
}

/// A full printout of the terms of one cell (the copy's worked table, J.20).
pub fn detail(o: &CertOut, ci: &CellIn) -> String {
    let mut v = Vec::new();
    v.push(format!("N in [{}, {}]", s(&ci.nlo), s(&ci.nhi)));
    v.push(format!("n_box {}  B_loc {}  r_loc(upper) {}", s(&o.gates.nbox), s(&o.bloc), s(&o.gates.rloc)));
    v.push(format!("logits lgt+ {}  lgt- {}  [sigma] {}", o.lgt.0, o.lgt.1, s(&o.sigma)));
    v.push(format!("V_lo {}  V_hi {}  m_sc {}  rate(4) {}", s(&o.gates.vlo), s(&o.vhi), s(&o.msc), s(&o.rate4)));
    v.push(format!("y_A {}  y_F {}  bands {}  wins(opt1,opt2,opt3) {:?}", s(&o.ya), s(&o.yf), o.nbands, o.wins));
    v.push(format!(
        "g_loc(lower) {}  g_lg(lower) {}  eta_sq {}",
        s(&o.gates.gloc),
        s(&o.gates.glg),
        s(&o.eta)
    ));
    v.push(format!("W1_box {}  K_ang {}", s(&o.wbox1), s(&o.kang)));
    v.push(format!("m0 {}  (AM-GM {}, log {})", s(&o.m0), s(&o.m0c1), s(&o.m0c2)));
    v.push(format!("near {}", s(&o.near)));
    v.push(format!("loss {}  (tail0 {})", s(&o.loss), s(&o.tail0)));
    v.push(format!("middle {}  (last {})", s(&o.middle), s(&o.last)));
    v.push(format!("trunc {}  outer {}", s(&o.trunc), s(&o.outer)));
    v.push(format!("margin {}", o.margin.to_decimal_string(16)));
    v.push(format!("upper {}  (peak {})", s(&o.upper), s(&o.peak)));
    v.join("\n  ")
}

enum Msg {
    /// One evaluated cell. `kfl` and `floor` are the rank floor and the
    /// acceptance floor the worker used, `record` the box the worker gave to
    /// the certifier (c and t from the certifier's input, r from the task);
    /// the main thread refuses the run unless they are the run's.
    Done {
        task: Task,
        accepted: bool,
        lower: String,
        upper: String,
        gates: Vec<String>,
        detail: String,
        why: String,
        kind: String,
        kfl: i64,
        floor: Q,
        record: Cell,
    },
    /// A panic in a worker: the cell it was working on (if any) and the
    /// panic's message. The run is refused.
    Panicked { task: Option<Task>, what: String },
}

struct Shared {
    stack: Vec<Task>,
    done: bool,
}

pub struct Options {
    pub prec: u32,
    pub maxdepth: u32,
    pub threads: usize,
    /// Acceptance threshold for the lower end of the margin: 0 (the copy's
    /// rule, I.1 item 3), or a given rational floor (for instance the
    /// chapter 10 constant M_P of the prism), in which case every leaf
    /// certifies M > floor.
    pub floor: Q,
    /// Wall-clock limit of one run, in seconds (the run stops, unclosed and
    /// refused, when it is reached).
    pub time_limit: u64,
    /// If set, one line per evaluated cell ("CELL ACC|REF depth c1 c2 r1 r2
    /// t1 t2 lower | cause") is written to this file, for the independent
    /// check tests/cover_check.py.
    pub leaf_log: Option<std::path::PathBuf>,
}

/// What a closed run returns (for the RESULT line). `leaves` and `depth`
/// are those of the list the exact cover check verified (`report`), and
/// `least` is taken by `least_index` from the records of that same list.
/// `kfl` and `floor` are the rank floor and acceptance floor that every
/// cell record carried.
pub struct Closed {
    pub leaves: usize,
    pub depth: u32,
    /// The least lower end of the accepted margins (a point, at most the
    /// true least lower end: read back from a decimal rounded down).
    pub least: I,
    pub seconds: f64,
    pub report: Report,
    pub kfl: i64,
    pub floor: Q,
}

/// Test hooks (environment variables read once per run; they can only make
/// a run refuse, never accept): CONTOUR_TEST_PANIC_AT=n makes the worker
/// that starts the n-th cell of the run panic; CONTOUR_TEST_STALL_AT=n makes
/// it sleep for about twelve days instead. tests/cli.rs uses them to show
/// that a panic or a stuck cell ends the run with a refusal, not a hang.
#[derive(Clone, Copy, Default)]
struct Hooks {
    panic_at: Option<usize>,
    stall_at: Option<usize>,
}

impl Hooks {
    fn from_env() -> Hooks {
        let get = |k: &str| std::env::var(k).ok().and_then(|v| v.trim().parse::<usize>().ok());
        Hooks { panic_at: get("CONTOUR_TEST_PANIC_AT"), stall_at: get("CONTOUR_TEST_STALL_AT") }
    }
}

fn panic_text(e: &(dyn std::any::Any + Send)) -> String {
    if let Some(s) = e.downcast_ref::<&str>() {
        s.to_string()
    } else if let Some(s) = e.downcast_ref::<String>() {
        s.clone()
    } else {
        "a panic without a message".to_string()
    }
}

/// One cell in a worker: the certifier, and the message for the main thread.
fn evaluate(cx: &Ctx, kfl: i64, task: &Task, floor: &Q, floor_i: &I) -> Msg {
    let ci = cell_in(cx, kfl, task);
    let record = Cell { clo: ci.clo, chi: ci.chi, r1: task.r1, r2: task.r2, t1: ci.t1, t2: ci.t2 };
    match cert(cx, &ci) {
        Ok(o) => {
            let accepted = accepts(&o, floor_i);
            let why = if accepted {
                String::new()
            } else {
                format!("margin {} upper {}", o.margin.to_decimal_string(16), s(&o.upper))
            };
            Msg::Done {
                task: *task,
                accepted,
                lower: lo_str(&o.margin, 40),
                upper: up_str(&o.upper, 40),
                gates: gate_strings(&o),
                detail: detail(&o, &ci),
                why,
                kind: if accepted { String::new() } else { "margin not certified > floor".to_string() },
                kfl,
                floor: *floor,
                record,
            }
        }
        Err(r) => Msg::Done {
            task: *task,
            accepted: false,
            lower: String::new(),
            upper: String::new(),
            gates: vec![],
            detail: format!("N in [{}, {}]", s(&ci.nlo), s(&ci.nhi)),
            why: r.detail,
            kind: r.kind.to_string(),
            kfl,
            floor: *floor,
            record,
        },
    }
}

/// Runs the cover of one prism and writes the transcript to `out`. Returns
/// Err(reason) if the run is refused: a cell not accepted at the depth limit,
/// the time limit, a panic, or a failed cover check (no summary line is
/// written then).
pub fn run_prism(pr: &Prism, opt: &Options, out: &mut dyn Write) -> Result<Closed, String> {
    let start = Instant::now();
    let cx = Ctx::new(opt.prec);
    let hooks = Hooks::from_env();
    let _ = writeln!(
        out,
        "contour {}: Rust + ivl (MPFR, outward rounding) re-implementation from the reading copy, Parts I and J",
        pr.name
    );
    let _ = writeln!(out, "prism: ratio band [{},{}], ranks >= {}, scaled radii [{},{}]", pr.cl, pr.ch, pr.kfl, pr.tlo, pr.thi);
    let _ = writeln!(
        out,
        "diagnostic ball emulation (CONTOUR_EMULATE_BALL): {}",
        if std::env::var_os("CONTOUR_EMULATE_BALL").is_some() { "ON (wider enclosures; still valid)" } else { "off" }
    );
    let _ = writeln!(
        out,
        "acceptance: lower end of margin > {}{}",
        opt.floor,
        if opt.floor.is_zero() { " (the copy's rule)" } else { " (a floor stronger than the copy's rule)" }
    );
    let _ = writeln!(
        out,
        "precision {} bits; depth limit {}; threads {} (main thread + {} workers)",
        opt.prec,
        opt.maxdepth,
        opt.threads,
        opt.threads.saturating_sub(1).max(1)
    );
    if hooks.panic_at.is_some() || hooks.stall_at.is_some() {
        let _ = writeln!(out, "test hooks: panic at cell {:?}, stall at cell {:?} (these can only refuse)", hooks.panic_at, hooks.stall_at);
    }
    let mut leaf_log = match &opt.leaf_log {
        None => None,
        Some(p) => match std::fs::File::create(p) {
            Ok(f) => Some(std::io::BufWriter::new(f)),
            Err(e) => return Err(format!("cannot write the leaf log {}: {}", p.display(), e)),
        },
    };

    // ratio cells (I.1 item 2)
    let mut roots: Vec<Task> = Vec::new();
    let mut rcs: Vec<(Q, Q)> = Vec::new();
    let i0 = Q::int(8).mul(pr.cl).floor();
    let i1 = Q::int(8).mul(pr.ch).floor();
    for i in i0..=i1 {
        let c0 = pr.cl.max(Q::new(i, 8));
        let c1 = pr.ch.min(Q::new(i + 1, 8));
        if c0 < c1 {
            let rc = rcs.len();
            rcs.push((c0, c1));
            roots.push(Task { clo: c0, chi: c1, r1: Q::int(0), r2: Q::int(1), t1: pr.tlo, t2: pr.thi, depth: 0, rc });
        }
    }

    let shared = Arc::new((Mutex::new(Shared { stack: Vec::new(), done: false }), Condvar::new()));
    let (tx, rx) = mpsc::channel::<Msg>();
    {
        let (m, cv) = &*shared;
        let mut g = m.lock().unwrap_or_else(|e| e.into_inner());
        for t in roots.iter().rev() {
            g.stack.push(*t);
        }
        cv.notify_all();
    }
    let started = Arc::new(AtomicUsize::new(0));
    let mut handles = Vec::new();
    // `threads` counts every thread of the run: the main thread (which only
    // books results) and threads - 1 workers.
    let workers = opt.threads.saturating_sub(1).max(1);
    for _ in 0..workers {
        let sh = Arc::clone(&shared);
        let started = Arc::clone(&started);
        let tx = tx.clone();
        let tx_outer = tx.clone();
        let prec = opt.prec;
        let kfl = pr.kfl;
        let floor = opt.floor;
        handles.push(std::thread::spawn(move || {
            let body = catch_unwind(AssertUnwindSafe(move || {
                let cx = Ctx::new(prec);
                let floor_i = cx.qq(&floor);
                loop {
                    let task = {
                        let (m, cv) = &*sh;
                        let mut g = m.lock().unwrap_or_else(|e| e.into_inner());
                        loop {
                            if g.done {
                                break None;
                            }
                            if let Some(t) = g.stack.pop() {
                                break Some(t);
                            }
                            g = cv.wait(g).unwrap_or_else(|e| e.into_inner());
                        }
                    };
                    let task = match task {
                        Some(t) => t,
                        None => return,
                    };
                    let n = started.fetch_add(1, Ordering::SeqCst) + 1;
                    let r = catch_unwind(AssertUnwindSafe(|| {
                        if hooks.panic_at == Some(n) {
                            panic!("test hook CONTOUR_TEST_PANIC_AT={}", n);
                        }
                        if hooks.stall_at == Some(n) {
                            std::thread::sleep(Duration::from_secs(1 << 20));
                        }
                        evaluate(&cx, kfl, &task, &floor, &floor_i)
                    }));
                    let (msg, fatal) = match r {
                        Ok(m) => (m, false),
                        Err(e) => (Msg::Panicked { task: Some(task), what: panic_text(&*e) }, true),
                    };
                    if tx.send(msg).is_err() || fatal {
                        return;
                    }
                }
            }));
            if let Err(e) = body {
                let _ = tx_outer.send(Msg::Panicked { task: None, what: panic_text(&*e) });
            }
        }));
    }
    drop(tx);

    let mut outstanding = roots.len();
    let mut evaluated = 0usize;
    let mut leaves = vec![0usize; rcs.len()];
    let mut evaluated_rc = vec![0usize; rcs.len()];
    let mut maxdepth_rc = vec![0u32; rcs.len()];
    // the accepted leaves, in the order they were booked: (task, lower end
    // of the margin read back, the leaf's printout). The cover check, the
    // RESULT fields and the least leaf are all taken from this one list.
    let mut leaf_recs: Vec<(Task, I, String)> = Vec::new();
    let mut leaf_log_failed: Option<String> = None;
    let mut greatest: Option<I> = None;
    let mut gate_ext: Vec<Option<I>> = vec![None; GATES.len()];
    let mut refusals: BTreeMap<String, usize> = BTreeMap::new();
    let mut depth_hist: BTreeMap<u32, usize> = BTreeMap::new();
    let mut refused_cells: Vec<(Cell, u32)> = Vec::new();
    let read = |txt: &str| -> I { I::from_decimal(txt, opt.prec).unwrap_or_else(|_| I::undefined(opt.prec)) };
    let mut failure: Option<String> = None;
    let mut last_report = Instant::now();
    let limit = Duration::from_secs(opt.time_limit);
    while outstanding > 0 {
        if start.elapsed() >= limit {
            let lv: usize = leaves.iter().sum();
            failure = Some(format!(
                "TIME LIMIT: {} stopped after {:.0} s (limit {} s) with {} cells evaluated, {} leaves accepted, {} cells outstanding",
                pr.name,
                start.elapsed().as_secs_f64(),
                opt.time_limit,
                evaluated,
                lv,
                outstanding
            ));
            break;
        }
        if last_report.elapsed().as_secs() >= 30 {
            let lv: usize = leaves.iter().sum();
            eprintln!(
                "progress {}: evaluated {} leaves {} outstanding {} elapsed {:.0} s",
                pr.name,
                evaluated,
                lv,
                outstanding,
                start.elapsed().as_secs_f64()
            );
            last_report = Instant::now();
        }
        let msg = match rx.recv_timeout(Duration::from_millis(250)) {
            Ok(m) => m,
            Err(RecvTimeoutError::Timeout) => continue,
            Err(RecvTimeoutError::Disconnected) => {
                failure = Some("WORKERS STOPPED: every worker thread ended before the cover was closed".to_string());
                break;
            }
        };
        let (task, accepted, lower, upper, gates, detail, why, kind) = match msg {
            Msg::Panicked { task, what } => {
                failure = Some(format!(
                    "WORKER PANIC: a worker thread panicked{}: {}",
                    match task {
                        Some(t) => format!(" on cell {} at depth {}", t.show(), t.depth),
                        None => String::new(),
                    },
                    what
                ));
                break;
            }
            Msg::Done { task, accepted, lower, upper, gates, detail, why, kind, kfl, floor, record } => {
                if kfl != pr.kfl || floor != opt.floor || record != task.cell() {
                    failure = Some(format!(
                        "RECORD MISMATCH: the cell {} was evaluated with rank floor {} and floor {} on the box [{},{}] x [{},{}] x [{},{}]; the run has rank floor {} and floor {}",
                        task.show(),
                        kfl,
                        floor,
                        record.clo,
                        record.chi,
                        record.r1,
                        record.r2,
                        record.t1,
                        record.t2,
                        pr.kfl,
                        opt.floor
                    ));
                    break;
                }
                (task, accepted, lower, upper, gates, detail, why, kind)
            }
        };
        outstanding -= 1;
        evaluated += 1;
        if let Some(f) = leaf_log.as_mut() {
            if let Err(e) = writeln!(
                f,
                "CELL {} {} {} {} {} {} {} {} {} | {}",
                if accepted { "ACC" } else { "REF" },
                task.depth,
                task.clo,
                task.chi,
                task.r1,
                task.r2,
                task.t1,
                task.t2,
                if lower.is_empty() { "-" } else { lower.as_str() },
                kind
            ) {
                leaf_log_failed.get_or_insert(format!("LEAF LOG WRITE FAILED: {}", e));
            }
        }
        evaluated_rc[task.rc] += 1;
        if accepted {
            leaves[task.rc] += 1;
            maxdepth_rc[task.rc] = maxdepth_rc[task.rc].max(task.depth);
            *depth_hist.entry(task.depth).or_insert(0) += 1;
            let lo = read(&lower).lower();
            let up = read(&upper).upper();
            leaf_recs.push((task, lo, detail));
            greatest = Some(match greatest {
                None => up,
                Some(g) => g.max(&up),
            });
            for (k, (_, dir, _)) in GATES.iter().enumerate() {
                let v = read(&gates[k]);
                let v = if *dir == 'U' { v.upper() } else { v.lower() };
                gate_ext[k] = Some(match gate_ext[k].take() {
                    None => v,
                    Some(old) => {
                        if *dir == 'U' {
                            old.max(&v)
                        } else {
                            old.min(&v)
                        }
                    }
                });
            }
        } else {
            *refusals.entry(kind.clone()).or_insert(0) += 1;
            refused_cells.push((task.cell(), task.depth));
            if task.depth >= opt.maxdepth {
                failure = Some(format!(
                    "REFUSED: {} cell {} at depth {} ({}) not accepted: {}: {}",
                    pr.name,
                    task.show(),
                    task.depth,
                    detail,
                    kind,
                    why
                ));
                break;
            }
            // split (I.1 item 4): the first coordinate attaining the largest
            // of 5 (c_hi - c_lo), r2 - r1, (t2 - t1)/4; halve it.
            let (a, b) = task.split();
            {
                let (m, cv) = &*shared;
                let mut g = m.lock().unwrap_or_else(|e| e.into_inner());
                g.stack.push(b); // the lower half is taken first
                g.stack.push(a);
                cv.notify_all();
            }
            outstanding += 2;
        }
    }
    {
        let (m, cv) = &*shared;
        let mut g = m.lock().unwrap_or_else(|e| e.into_inner());
        g.done = true;
        g.stack.clear();
        cv.notify_all();
    }
    drop(rx);
    if let Some(f) = leaf_log.as_mut() {
        if let Err(e) = f.flush() {
            leaf_log_failed.get_or_insert(format!("LEAF LOG WRITE FAILED: {}", e));
        }
    }
    if failure.is_none() {
        failure = leaf_log_failed;
    }
    let secs = start.elapsed().as_secs_f64();
    if let Some(f) = failure {
        // The workers are not waited for: one may be inside a long or stuck
        // cell. They stop at their next message (the channel is closed).
        drop(handles);
        let _ = writeln!(out, "{}", f);
        let _ = writeln!(out, "cells evaluated before the refusal: {}; seconds {:.1}", evaluated, secs);
        let _ = writeln!(out, "NO SUMMARY LINE: the cover of {} was not closed", pr.name);
        return Err(f);
    }
    for h in handles {
        let _ = h.join();
    }

    // The exact cover check, before the summary line.
    let dom = pr.domain();
    let leaf_cells: Vec<(Cell, u32)> = leaf_recs.iter().map(|(t, _, _)| (t.cell(), t.depth)).collect();
    let checked = catch_unwind(AssertUnwindSafe(|| check_cover(&dom, &leaf_cells, &refused_cells)));
    let report = match checked {
        Ok(Ok(r)) => r,
        Ok(Err(e)) => {
            let f = format!("COVER CHECK FAILED: {}", e);
            let _ = writeln!(out, "{}", f);
            let _ = writeln!(out, "NO SUMMARY LINE: the cover of {} was not closed", pr.name);
            return Err(f);
        }
        Err(e) => {
            let f = format!("COVER CHECK FAILED: the check panicked: {}", panic_text(&*e));
            let _ = writeln!(out, "{}", f);
            let _ = writeln!(out, "NO SUMMARY LINE: the cover of {} was not closed", pr.name);
            return Err(f);
        }
    };
    let _ = writeln!(out, "{}", report.line(&dom));

    for (k, (c0, c1)) in rcs.iter().enumerate() {
        let _ = writeln!(
            out,
            "ratio cell {} {} leaves {}   (cells evaluated {}, max leaf depth {})",
            c0, c1, leaves[k], evaluated_rc[k], maxdepth_rc[k]
        );
    }
    // cells and depth of the verified list; the per-ratio-cell counters
    // above must agree with them
    let total = report.leaves;
    let maxdepth = report.max_depth;
    let counted: usize = leaves.iter().sum();
    let counted_depth = maxdepth_rc.iter().copied().max().unwrap_or(0);
    if total != leaf_recs.len() || counted != total || counted_depth != maxdepth {
        let f = format!(
            "BOOKKEEPING MISMATCH: the cover check verified {} leaves of depth at most {}; the records hold {}, the ratio cells count {} of depth at most {}",
            total,
            maxdepth,
            leaf_recs.len(),
            counted,
            counted_depth
        );
        let _ = writeln!(out, "{}", f);
        let _ = writeln!(out, "NO SUMMARY LINE: the cover of {} was not closed", pr.name);
        return Err(f);
    }
    let lowers: Vec<I> = leaf_recs.iter().map(|(_, l, _)| l.clone()).collect();
    let (lo, lt, ld) = match least_index(&lowers) {
        Some(i) => (lowers[i].clone(), leaf_recs[i].0, leaf_recs[i].2.clone()),
        None => return Err("no leaf was accepted".to_string()),
    };
    let gr = match greatest {
        Some(g) => g,
        None => return Err("no leaf was accepted".to_string()),
    };
    let _ = writeln!(
        out,
        "ratio {} {} ranks >= {} scaled radii {} {} cells {} depth {} least lower {} greatest upper {}",
        pr.cl,
        pr.ch,
        pr.kfl,
        pr.tlo,
        pr.thi,
        total,
        maxdepth,
        lo_str(&lo, 12),
        up_str(&gr, 12)
    );
    let _ = writeln!(out, "--- details (not part of the summary line) ---");
    let _ = writeln!(out, "least lower, 30 digits rounded down: {}", lo_str(&lo, 30));
    let _ = writeln!(out, "cells evaluated {}  leaves {}  refused and split {}", evaluated, total, evaluated - total);
    let _ = writeln!(out, "leaves by depth: {:?}", depth_hist);
    let _ = writeln!(out, "refusals by cause (all were split):");
    for (k, v) in &refusals {
        let _ = writeln!(out, "  {:>6}  {}", v, k);
    }
    let _ = writeln!(out, "gates, extreme value over the accepted leaves, next to the threshold:");
    for (k, (name, _, thr)) in GATES.iter().enumerate() {
        let v = gate_ext[k].as_ref().map(|x| x.to_decimal_string(12)).unwrap_or_default();
        let _ = writeln!(out, "  {:<38} {}   threshold {}", name, v, thr);
    }
    let _ = writeln!(out, "leaf of least lower bound: {} at depth {}", lt.show(), lt.depth);
    let _ = writeln!(out, "  {}", ld);
    let _ = writeln!(out, "seconds {:.1}", secs);
    let _ = &cx;
    Ok(Closed { leaves: total, depth: maxdepth, least: lo, seconds: secs, report, kfl: pr.kfl, floor: opt.floor })
}

/// One cell, printed in full (for the worked cells of J.20).
pub fn run_cell(kfl: i64, t: Task, prec: u32) {
    let cx = Ctx::new(prec);
    let ci = cell_in(&cx, kfl, &t);
    println!(
        "cell {} with k_fl {} at {} bits; diagnostic ball emulation {}",
        t.show(),
        kfl,
        prec,
        if std::env::var_os("CONTOUR_EMULATE_BALL").is_some() { "ON" } else { "off" }
    );
    match cert(&cx, &ci) {
        Ok(o) => {
            let acc = accepts(&o, &cx.zero);
            println!("  {}", detail(&o, &ci));
            println!("  accepted: {}", acc);
            for (k, (name, _, thr)) in GATES.iter().enumerate() {
                println!("  gate {:<38} {}   {}", name, gate_strings(&o)[k], thr);
            }
        }
        Err(r) => {
            println!("  N in [{}, {}]", s(&ci.nlo), s(&ci.nhi));
            println!("  refused: {}: {}", r.kind, r.detail);
        }
    }
}
