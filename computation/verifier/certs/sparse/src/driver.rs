//! Runs the certificate: the two meshes on worker threads (one ratio slab per
//! work item), the cover check of each slab inside the worker right after its
//! mesh, then in this thread the tiling of the ratio slabs, the gates, the
//! transcript and the RESULT line.
//!
//! No hangs: a worker that panics is caught (catch_unwind) and reported, and
//! the run refuses; the main thread waits on a channel with a deadline, so a
//! time limit is honoured whatever the workers do. Work items are handed out
//! in a fixed order and the results are merged in that order, so the
//! transcript does not depend on the number of threads.
//!
//! MPFR numbers (`ivl::Interval`) are not sent between threads: a worker
//! returns plain data (integers, and exact decimal strings of cell ends), and
//! the main thread rebuilds the few intervals it prints from those exact
//! decimals, re-evaluating the cell formula (the same operations give the
//! same enclosure).

use crate::closing::{self, Verified};
use crate::cover;
use crate::exact::{point_to_dec, Dec};
use crate::gates;
use crate::large;
use crate::num::{first_end, last_end, show, show_ball};
use crate::slabs::{self, hundredths, Slab};
use crate::small;
use crate::spec;
use ivl::Interval;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{mpsc, Arc};
use std::time::{Duration, Instant};

/// Exit status of a run that is not certified (a cell, a gate or the cover
/// check failed).
pub const EXIT_REFUSED: i32 = 2;
/// Exit status of a run that was aborted (time limit, worker panic, internal error).
pub const EXIT_ABORTED: i32 = 3;
/// Exit status for bad arguments.
pub const EXIT_USAGE: i32 = 64;

/// Default thread count (the run is deterministic for any count).
pub const DEFAULT_THREADS: usize = 6;
/// Default time limit in seconds for one certificate.
pub const DEFAULT_TIME_LIMIT_S: f64 = 3600.0;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Part {
    All,
    Small,
    Large,
    Gates,
}

impl Part {
    pub fn name(self) -> &'static str {
        match self {
            Part::All => "all",
            Part::Small => "small",
            Part::Large => "large",
            Part::Gates => "gates",
        }
    }
}

#[derive(Clone, Debug)]
pub struct Config {
    pub prec: u32,
    pub min_width: String,
    pub part: Part,
    pub slab_from: usize,
    pub slab_to: Option<usize>,
    pub threads: usize,
    pub time_limit_s: f64,
    /// Test hook: the worker that takes this work item panics. Used only by
    /// the tests of the no-hang behaviour; it can only make the run refuse.
    pub test_panic_item: Option<usize>,
}

impl Config {
    pub fn full(prec: u32) -> Config {
        Config {
            prec,
            min_width: "1e-6".to_string(),
            part: Part::All,
            slab_from: 0,
            slab_to: None,
            threads: DEFAULT_THREADS,
            time_limit_s: DEFAULT_TIME_LIMIT_S,
            test_panic_item: None,
        }
    }
}

pub enum Outcome {
    /// Every cell, gate and cover check passed on the whole domain. The last
    /// line is the RESULT line.
    Closed { lines: Vec<String> },
    /// A partial run (--part or --slabs) passed; no RESULT line.
    Partial { lines: Vec<String> },
    /// Not certified or aborted. `detail` goes to stderr; `reason` into the RESULT line.
    Refused { detail: String, reason: String, code: i32 },
}

fn refused(detail: String, reason: &str, code: i32) -> Outcome {
    Outcome::Refused { detail, reason: reason.to_string(), code }
}

/// The location of a slab's largest leaf, in exact form.
#[derive(Clone, Debug)]
struct WorstLoc {
    k_lo: u128,
    k_hi: u128,
    i: i64,
    wl: String,
    wh: String,
    depth: u32,
}

#[derive(Clone, Debug)]
struct SmallSum {
    n0: u64,
    n1: u64,
    rank_slabs: u64,
    leaves: u64,
    bisections: u64,
    max_depth: u32,
    max_k_hi: u128,
    stop: Option<u128>,
    worst: Option<WorstLoc>,
    cover: cover::SmallCover,
}

#[derive(Clone, Debug)]
struct LargeSum {
    n0: u64,
    n1: u64,
    start_cells: u64,
    leaves: u64,
    bisections: u64,
    max_depth: u32,
    wtop_may_be_8: bool,
    worst: Option<WorstLoc>,
    cover: cover::LargeCover,
}

enum ItemOut {
    Small(SmallSum),
    Large(LargeSum),
}

enum Msg {
    Done(usize, Result<ItemOut, String>, f64),
    Panicked(usize, String),
}

#[derive(Clone, Copy, Debug)]
enum Item {
    Small(usize),
    Large(usize),
}

fn exact_str(x: &Interval) -> Result<String, String> {
    point_to_dec(x).map(|d| d.to_plain()).ok_or_else(|| "a cell end has no exact decimal value".to_string())
}

fn process_item(item: Item, slab: &Slab, prec: u32, min_width: &str) -> Result<ItemOut, String> {
    let mw = Interval::from_decimal(min_width, prec).map_err(|e| format!("bad --min-width: {}", e))?;
    match item {
        Item::Small(_) => {
            let rec = small::run_slab(slab, prec, &mw)?;
            let (cov, cov_max) = cover::check_small_slab_with_max(&rec, prec).map_err(|e| format!("REFUSED cover check: {}", e))?;
            let mut best: Option<(Interval, WorstLoc)> = None;
            let (mut leaves, mut max_depth, mut max_k_hi) = (0u64, 0u32, 0u128);
            for r in &rec.ranks {
                max_k_hi = max_k_hi.max(r.k_hi);
                for lf in &r.leaves {
                    leaves += 1;
                    max_depth = max_depth.max(lf.depth);
                    let vh = lf.value.upper();
                    let replace = match &best {
                        None => true,
                        Some((b, _)) => vh.gt(b),
                    };
                    if replace {
                        let loc = WorstLoc { k_lo: r.k_lo, k_hi: r.k_hi, i: 0, wl: exact_str(&lf.wl)?, wh: exact_str(&lf.wh)?, depth: lf.depth };
                        best = Some((vh, loc));
                    }
                }
            }
            // the worst leaf reported is the largest one the cover check verified
            if !best.as_ref().map(|(b, _)| closing::same(b, &cov_max.upper())).unwrap_or(false) {
                return Err("REFUSED cover check: the largest leaf found is not the largest verified leaf".into());
            }
            Ok(ItemOut::Small(SmallSum {
                n0: slab.n0,
                n1: slab.n1,
                rank_slabs: rec.ranks.len() as u64,
                leaves,
                bisections: rec.bisections,
                max_depth,
                max_k_hi,
                stop: rec.stop,
                worst: best.map(|(_, l)| l),
                cover: cov,
            }))
        }
        Item::Large(_) => {
            let rec = large::run_slab(slab, prec, &mw)?;
            let (cov, cov_max) = cover::check_large_slab_with_max(&rec, prec).map_err(|e| format!("REFUSED cover check: {}", e))?;
            let mut best: Option<(Interval, WorstLoc)> = None;
            let (mut leaves, mut max_depth) = (0u64, 0u32);
            for oc in &rec.cells {
                for lf in &oc.leaves {
                    leaves += 1;
                    max_depth = max_depth.max(lf.depth);
                    let vh = lf.value.upper();
                    let replace = match &best {
                        None => true,
                        Some((b, _)) => vh.gt(b),
                    };
                    if replace {
                        let loc = WorstLoc { k_lo: 0, k_hi: 0, i: oc.i, wl: exact_str(&lf.wl)?, wh: exact_str(&lf.wh)?, depth: lf.depth };
                        best = Some((vh, loc));
                    }
                }
            }
            if !best.as_ref().map(|(b, _)| closing::same(b, &cov_max.upper())).unwrap_or(false) {
                return Err("REFUSED cover check: the largest leaf found is not the largest verified leaf".into());
            }
            Ok(ItemOut::Large(LargeSum {
                n0: slab.n0,
                n1: slab.n1,
                start_cells: rec.cells.len() as u64,
                leaves,
                bisections: rec.bisections,
                max_depth,
                wtop_may_be_8: rec.wtop_may_be_8,
                worst: best.map(|(_, l)| l),
                cover: cov,
            }))
        }
    }
}

fn panic_text(p: &(dyn std::any::Any + Send)) -> String {
    if let Some(s) = p.downcast_ref::<&str>() {
        s.to_string()
    } else if let Some(s) = p.downcast_ref::<String>() {
        s.clone()
    } else {
        "a panic with no message".to_string()
    }
}

/// Runs the work items on `threads` workers. Returns the results in item
/// order, or a refusal.
fn run_pool(items: &[Item], slabs: &[Slab], cfg: &Config, deadline: Instant) -> Result<Vec<(ItemOut, f64)>, Outcome> {
    let n = items.len();
    let mut results: Vec<Option<(ItemOut, f64)>> = (0..n).map(|_| None).collect();
    if n == 0 {
        return Ok(Vec::new());
    }
    let next = Arc::new(AtomicUsize::new(0));
    let stop = Arc::new(AtomicBool::new(false));
    let items_a: Arc<Vec<Item>> = Arc::new(items.to_vec());
    let slabs_a: Arc<Vec<Slab>> = Arc::new(slabs.to_vec());
    let (tx, rx) = mpsc::channel::<Msg>();
    let threads = cfg.threads.max(1).min(n);
    for _ in 0..threads {
        let (next, stop, items_a, slabs_a, tx) = (next.clone(), stop.clone(), items_a.clone(), slabs_a.clone(), tx.clone());
        let (prec, mw, hook) = (cfg.prec, cfg.min_width.clone(), cfg.test_panic_item);
        std::thread::spawn(move || loop {
            if stop.load(Ordering::SeqCst) {
                break;
            }
            let idx = next.fetch_add(1, Ordering::SeqCst);
            if idx >= items_a.len() {
                break;
            }
            let item = items_a[idx];
            let si = match item {
                Item::Small(s) | Item::Large(s) => s,
            };
            let t = Instant::now();
            let r = catch_unwind(AssertUnwindSafe(|| {
                if hook == Some(idx) {
                    panic!("test hook: panic injected in work item {}", idx);
                }
                process_item(item, &slabs_a[si], prec, &mw)
            }));
            match r {
                Ok(res) => {
                    if tx.send(Msg::Done(idx, res, t.elapsed().as_secs_f64())).is_err() {
                        break;
                    }
                }
                Err(payload) => {
                    let _ = tx.send(Msg::Panicked(idx, panic_text(payload.as_ref())));
                    break;
                }
            }
        });
    }
    drop(tx);
    let mut first_refusal: Option<(usize, String)> = None;
    let mut received = 0usize;
    loop {
        let now = Instant::now();
        if now >= deadline {
            stop.store(true, Ordering::SeqCst);
            return Err(refused(
                format!("REFUSED: the time limit of {} s was reached with {} of {} work items done", cfg.time_limit_s, received, n),
                &format!("time limit of {} s exceeded", cfg.time_limit_s),
                EXIT_ABORTED,
            ));
        }
        match rx.recv_timeout(deadline - now) {
            Ok(Msg::Done(idx, Ok(out), secs)) => {
                results[idx] = Some((out, secs));
                received += 1;
            }
            Ok(Msg::Done(idx, Err(m), _)) => {
                received += 1;
                stop.store(true, Ordering::SeqCst);
                if first_refusal.as_ref().map(|(j, _)| idx < *j).unwrap_or(true) {
                    first_refusal = Some((idx, m));
                }
            }
            Ok(Msg::Panicked(idx, m)) => {
                stop.store(true, Ordering::SeqCst);
                return Err(refused(
                    format!("REFUSED: a worker thread panicked on work item {} ({:?}): {}", idx, items[idx], m),
                    &format!("a worker thread panicked on work item {}", idx),
                    EXIT_ABORTED,
                ));
            }
            Err(mpsc::RecvTimeoutError::Timeout) => continue,
            Err(mpsc::RecvTimeoutError::Disconnected) => break,
        }
    }
    if let Some((idx, m)) = first_refusal {
        let reason = if m.contains("cover check") {
            format!("the cover check failed in work item {}", idx)
        } else {
            format!("a cell was not certified in work item {}", idx)
        };
        return Err(refused(m, &reason, EXIT_REFUSED));
    }
    if received < n || results.iter().any(|r| r.is_none()) {
        return Err(refused(
            format!("REFUSED: the worker threads ended with {} of {} work items done", received, n),
            "worker threads ended before every work item was done",
            EXIT_ABORTED,
        ));
    }
    Ok(results.into_iter().map(|r| r.expect("checked")).collect())
}

fn rebuild_point(s: &str, prec: u32) -> Result<Interval, String> {
    let x = Interval::from_decimal(s, prec).map_err(|e| format!("internal: {}", e))?;
    if !x.is_point() {
        return Err("internal: a cell end does not read back as an exact point".to_string());
    }
    Ok(x)
}

/// Runs the certificate sparse-5 (or a part of it).
pub fn run_certificate(cfg: &Config) -> Outcome {
    let t0 = Instant::now();
    let deadline = t0 + Duration::from_secs_f64(cfg.time_limit_s.max(0.0));
    let p = cfg.prec;
    // the refusal width is read again in each worker (an Interval is not sent
    // between threads); here it is only validated
    if let Err(e) = Interval::from_decimal(&cfg.min_width, p) {
        return refused(format!("bad --min-width: {}", e), "bad --min-width", EXIT_USAGE);
    }
    let all_slabs = slabs::ratio_slabs();
    let to = cfg.slab_to.unwrap_or(all_slabs.len()).min(all_slabs.len());
    let from = cfg.slab_from.min(to);
    let chosen: Vec<Slab> = all_slabs[from..to].to_vec();
    let full_run = cfg.part == Part::All && from == 0 && to == all_slabs.len();
    let do_small = cfg.part == Part::All || cfg.part == Part::Small;
    let do_large = cfg.part == Part::All || cfg.part == Part::Large;
    let do_gates = cfg.part == Part::All || cfg.part == Part::Gates;

    let mut out: Vec<String> = Vec::new();
    out.push("sparse-5 (blind re-implementation from the reading copy, Part F: F.12, F.16, F.22; Rust on ivl/MPFR, outward rounding)".into());
    out.push(format!(
        "precision: {} bits (author: 96-bit Arb balls); refusal width of a w-cell: {} (copy: 1e-6); threads: {}",
        p, cfg.min_width, cfg.threads
    ));
    out.push(format!(
        "ratio slabs: {} in all (copy: 363); first [{},{}], last [{},{}] (copy: last [983053.03,10^6]); this run: slabs {}..{}",
        all_slabs.len(),
        hundredths(all_slabs[0].n0),
        hundredths(all_slabs[0].n1),
        hundredths(all_slabs[all_slabs.len() - 1].n0),
        hundredths(all_slabs[all_slabs.len() - 1].n1),
        from,
        to
    ));

    // ---------------- the meshes, on worker threads ----------------
    let mut items: Vec<Item> = Vec::new();
    if do_small {
        items.extend(chosen.iter().map(|s| Item::Small(s.index)));
    }
    if do_large {
        items.extend(chosen.iter().map(|s| Item::Large(s.index)));
    }
    let results = match run_pool(&items, &all_slabs, cfg, deadline) {
        Ok(r) => r,
        Err(o) => return o,
    };
    let mut smalls: Vec<(SmallSum, f64)> = Vec::new();
    let mut larges: Vec<(LargeSum, f64)> = Vec::new();
    for (o, secs) in results {
        match o {
            ItemOut::Small(s) => smalls.push((s, secs)),
            ItemOut::Large(l) => larges.push((l, secs)),
        }
    }
    let (tiling_lo, tiling_hi) = if full_run {
        (spec::C_LO_HUNDREDTHS, spec::C_HI_HUNDREDTHS)
    } else if chosen.is_empty() {
        (0, 0)
    } else {
        (chosen[0].n0, chosen[chosen.len() - 1].n1)
    };

    // ---------------- small sections (F.12) ----------------
    let mut small_leaves = 0u64;
    let mut small_depth = 0u32;
    let mut small_worst: Option<Interval> = None;
    let mut cover_lines: Vec<String> = Vec::new();
    let mut tiling_len: Option<Dec> = None;
    if do_small {
        let (mut rank_slabs, mut bisections, mut max_k_hi, mut secs) = (0u64, 0u64, 0u128, 0f64);
        let mut stops: Vec<String> = Vec::new();
        let mut worst: Option<(Interval, String)> = None;
        let (mut cov_ranks, mut cov_leaves, mut cov_stopped) = (0u64, 0u64, 0u64);
        for (s, t) in &smalls {
            rank_slabs += s.rank_slabs;
            small_leaves += s.leaves;
            bisections += s.bisections;
            small_depth = small_depth.max(s.max_depth);
            max_k_hi = max_k_hi.max(s.max_k_hi);
            secs += t;
            cov_ranks += s.cover.rank_slabs;
            cov_leaves += s.cover.leaves;
            cov_stopped += s.cover.stopped as u64;
            if let Some(k) = s.stop {
                let idx = all_slabs.iter().position(|x| x.n0 == s.n0).unwrap_or(usize::MAX);
                stops.push(format!("slab {} [{},{}] at k_lo={}", idx, hundredths(s.n0), hundredths(s.n1), k));
            }
            if let Some(w) = &s.worst {
                let (wl, wh) = match (rebuild_point(&w.wl, p), rebuild_point(&w.wh, p)) {
                    (Ok(a), Ok(b)) => (a, b),
                    (Err(e), _) | (_, Err(e)) => return refused(e, "internal error", EXIT_ABORTED),
                };
                let v = small::delta_cell(s.n0, s.n1, w.k_lo, w.k_hi, &wl, &wh, p);
                if cover::upper_text(&v) != s.cover.max_upper {
                    return refused("REFUSED closing check: a re-evaluated worst small leaf differs from the verified one".into(), "closing check: worst leaf differs", EXIT_REFUSED);
                }
                let replace = match &worst {
                    None => true,
                    Some((b, _)) => v.upper().gt(&b.upper()),
                };
                if replace {
                    let loc = format!(
                        "c in [{},{}], k in [{},{}], w in [{},{}], depth {}",
                        hundredths(s.n0),
                        hundredths(s.n1),
                        w.k_lo,
                        w.k_hi,
                        first_end(&show(&wl, 12)),
                        last_end(&show(&wh, 12)),
                        w.depth
                    );
                    worst = Some((v, loc));
                }
            }
        }
        let tl = cover::check_ratio_tiling(&smalls.iter().map(|(s, _)| (s.n0, s.n1)).collect::<Vec<_>>(), tiling_lo, tiling_hi);
        match tl {
            Ok(len) => tiling_len = Some(len),
            Err(e) => return refused(format!("REFUSED cover check (small sections): {}", e), "the cover check of the ratio slabs failed (small sections)", EXIT_REFUSED),
        }
        if cov_leaves != small_leaves || cov_ranks != rank_slabs {
            return refused("REFUSED cover check: the counts of the cover check differ from the mesh's".into(), "the cover check counts differ from the mesh counts", EXIT_REFUSED);
        }
        out.push(format!(
            "small sections (F.12): delta_cell < .45 certified on every cell; rank slabs {} (copy: 98437), leaves {} (copy: 98464), bisections {} (copy: 27), max depth {}, largest k_hi {}; {:.1} s of thread time",
            rank_slabs, small_leaves, bisections, small_depth, max_k_hi, secs
        ));
        out.push(format!(
            "  rank-loop stops (k_lo c0 > .001 e^c1 certified): {} (copy: 332615 in [22,22.66], 648178 in [22.66,23.34], 1263118 in [23.34,24.05])",
            if stops.is_empty() { "none".to_string() } else { stops.join("; ") }
        ));
        if let Some((v, loc)) = &worst {
            let margin = &Interval::from_ratio(45, 100, p) - v;
            out.push(format!("  largest delta_cell over the leaves: {} at {}", show(v, 16), loc));
            out.push(format!("  least margin .45 - delta_cell: {}", show(&margin, 16)));
            small_worst = Some(v.clone());
        }
        cover_lines.push(format!(
            "  small sections: in each of the {} ratio slabs the tested rank slabs start at k = 65, have disjoint interiors and lengths summing exactly to k_end - 65, \
with k_end >= 100 c1^3 ({} slabs) or k_end a stop rank at which k_end c0 > .001 e^c1 is certified again here ({} slabs); \
in each of the {} rank slabs the accepted w-cells have disjoint interiors and lengths summing exactly to their top, \
which is >= the upper end of the enclosure of min(w_max(c1,k_lo),8); {} w-cells, each with its enclosure of delta_cell below the statement's .45: OK",
            smalls.len(),
            smalls.len() as u64 - cov_stopped,
            cov_stopped,
            cov_ranks,
            cov_leaves
        ));
    }

    // ---------------- large sections (F.16) ----------------
    let mut large_leaves = 0u64;
    let mut large_depth = 0u32;
    let mut large_worst: Option<Interval> = None;
    if do_large {
        let (mut start_cells, mut bisections, mut secs) = (0u64, 0u64, 0f64);
        let mut first8: Option<String> = None;
        let mut worst: Option<(Interval, String)> = None;
        let (mut cov_cells, mut cov_leaves) = (0u64, 0u64);
        for (l, t) in &larges {
            start_cells += l.start_cells;
            large_leaves += l.leaves;
            bisections += l.bisections;
            large_depth = large_depth.max(l.max_depth);
            secs += t;
            cov_cells += l.cover.omega_cells;
            cov_leaves += l.cover.leaves;
            if first8.is_none() && l.wtop_may_be_8 {
                let idx = all_slabs.iter().position(|x| x.n0 == l.n0).unwrap_or(usize::MAX);
                first8 = Some(format!("slab {} [{},{}]", idx, hundredths(l.n0), hundredths(l.n1)));
            }
            if let Some(w) = &l.worst {
                let (wl, wh) = match (rebuild_point(&w.wl, p), rebuild_point(&w.wh, p)) {
                    (Ok(a), Ok(b)) => (a, b),
                    (Err(e), _) | (_, Err(e)) => return refused(e, "internal error", EXIT_ABORTED),
                };
                let (v, _) = large::base_cell(l.n0, l.n1, w.i, &wl, &wh, p);
                if cover::upper_text(&v) != l.cover.max_upper {
                    return refused("REFUSED closing check: a re-evaluated worst large leaf differs from the verified one".into(), "closing check: worst leaf differs", EXIT_REFUSED);
                }
                let replace = match &worst {
                    None => true,
                    Some((b, _)) => v.upper().gt(&b.upper()),
                };
                if replace {
                    let loc = format!(
                        "c in [{},{}], omega in [{}/128,{}/128], w in [{},{}], depth {}",
                        hundredths(l.n0),
                        hundredths(l.n1),
                        w.i,
                        w.i + 1,
                        first_end(&show(&wl, 12)),
                        last_end(&show(&wh, 12)),
                        w.depth
                    );
                    worst = Some((v, loc));
                }
            }
        }
        let tl = cover::check_ratio_tiling(&larges.iter().map(|(l, _)| (l.n0, l.n1)).collect::<Vec<_>>(), tiling_lo, tiling_hi);
        match tl {
            Ok(len) => tiling_len = Some(len),
            Err(e) => return refused(format!("REFUSED cover check (large sections): {}", e), "the cover check of the ratio slabs failed (large sections)", EXIT_REFUSED),
        }
        if cov_leaves != large_leaves || cov_cells != start_cells {
            return refused("REFUSED cover check: the counts of the cover check differ from the mesh's".into(), "the cover check counts differ from the mesh counts", EXIT_REFUSED);
        }
        out.push(format!(
            "large sections (F.16): base_cell < 1/4 certified on every cell; starting cells {} (copy: 43560), leaves {} (copy: 58520), bisections {} (copy: 14960), max depth {}; {:.1} s of thread time",
            start_cells, large_leaves, bisections, large_depth, secs
        ));
        if let Some(f) = &first8 {
            out.push(format!("  first slab where w_top may equal 8 (w_max(c1,65) not certified < 8): {} (copy: from c0 = 15680.53)", f));
        }
        if let Some((v, loc)) = &worst {
            let margin = &Interval::from_ratio(1, 4, p) - v;
            out.push(format!("  largest base_cell over the leaves: {} at {}", show(v, 16), loc));
            out.push(format!("  least margin 1/4 - base_cell: {}", show(&margin, 16)));
            large_worst = Some(v.clone());
        }
        cover_lines.push(format!(
            "  large sections: in each of the {} ratio slabs the omega-cells have disjoint interiors and lengths summing exactly to 15/16, covering [1/16, 1]; \
in each of the {} omega-cells the accepted w-cells have disjoint interiors and lengths summing exactly to their top, \
which is >= the upper end of the enclosure of min(w_max(c1,65),8); {} w-cells, each with its enclosure of base_cell below the statement's 1/4: OK",
            larges.len(),
            cov_cells,
            cov_leaves
        ));
    }
    if do_small || do_large {
        let len = tiling_len.as_ref().map(|d| d.to_plain()).unwrap_or_else(|| "0".into());
        out.push("cover check (exact rational arithmetic, done in this run before the closing line):".into());
        out.push(format!(
            "  ratio slabs: {} closed slabs inside [{}, {}], with disjoint interiors and lengths summing exactly to {}: OK",
            if do_small { smalls.len() } else { larges.len() },
            Dec::from_scaled(tiling_lo as u128, 2).to_plain(),
            Dec::from_scaled(tiling_hi as u128, 2).to_plain(),
            len
        ));
        out.extend(cover_lines);
    }

    // ---------------- gates (F.22) ----------------
    let mut budget: Option<Interval> = None;
    let mut gate_margins: Vec<Interval> = Vec::new();
    let mut gate_lines: Vec<String> = Vec::new();
    let mut gate_names: Vec<String> = Vec::new();
    let mut identity_ok = false;
    if do_gates {
        let r = gates::run(p);
        // the gates are the stated ones (lines, floors, budget formula and bound)
        if let Err(e) = closing::check_gate_constants(&r, p) {
            return refused(format!("REFUSED closing check (gates): {}", e), &format!("closing check of the gates failed: {}", e), EXIT_REFUSED);
        }
        out.push("gates (F.22), each certified with a definite comparison:".into());
        out.push(format!("  B_ang(12.01) = {}   (copy: .0492075371)", show(&r.b12, 22)));
        out.push(format!("  B_ang(21)    = {}   (copy: .1805031227)", show(&r.b21, 22)));
        for g in &r.gates {
            if !g.ok {
                return refused(
                    format!(
                        "REFUSED gate line {} '{}': {} = {} {} {} = {} not certified",
                        g.line,
                        g.label,
                        g.statement,
                        show(&g.value, 25),
                        g.relation,
                        g.threshold_text,
                        show(&g.threshold, 25)
                    ),
                    &format!("gate line {} ({}) not certified", g.line, g.label),
                    EXIT_REFUSED,
                );
            }
            out.push(format!(
                "  [line {}] {}: {} = {}  {}  {} = {} ; margin {}  OK",
                g.line,
                g.label,
                g.statement,
                show(&g.value, 20),
                g.relation,
                g.threshold_text,
                show(&g.threshold, 20),
                show(&g.margin(), 8)
            ));
            gate_margins.push(g.margin());
            gate_names.push(format!("gate line {} ({} {} {})", g.line, g.statement, g.relation, g.threshold_text));
            gate_lines.push(g.line.to_string());
        }
        identity_ok = r.identity_ok;
        if !r.identity_ok {
            return refused(format!("REFUSED gate line 57 'geometric tail identity': {}", r.identity_text), "gate line 57 (geometric tail identity) not certified", EXIT_REFUSED);
        }
        // the budget against the statement's bound, read from spec.rs
        let bb = spec::BUDGET_BOUND.iv(p);
        if !r.budget.lt(&bb) {
            return refused("REFUSED: the budget is not below the statement's .775658".into(), "the budget is not below .775658", EXIT_REFUSED);
        }
        out.push(format!("  [line 57] geometric tail identity (exact rationals): {}  OK", r.identity_text));
        out.push(format!("  large  = {}", show(&r.large, 30)));
        out.push(format!("  budget = {}", show(&r.budget, 30)));
        let ball_digits = 30usize.max((p as usize * 30103).div_ceil(100_000) + 3);
        out.push(format!(
            "  budget as a ball (exact midpoint of the two ends; the ball contains the interval): {}   (copy: [0.775657402342214897780253921 +/- 3.13e-28])",
            show_ball(&r.budget, ball_digits)
        ));
        budget = Some(r.budget);
    }

    if Instant::now() >= deadline {
        return refused(
            format!("REFUSED: the time limit of {} s was reached", cfg.time_limit_s),
            &format!("time limit of {} s exceeded", cfg.time_limit_s),
            EXIT_ABORTED,
        );
    }
    let secs = t0.elapsed().as_secs_f64();
    if !full_run {
        out.push(format!(
            "PARTIAL RUN (part {}, slabs {}..{}): every cell and gate of this part was certified and the cover of the slabs run was checked; no summary line and no RESULT line are printed for a partial run; seconds {:.1}",
            cfg.part.name(),
            from,
            to,
            secs
        ));
        return Outcome::Partial { lines: out };
    }
    let b = match budget {
        Some(b) => b,
        None => return refused("REFUSED closing check: the gates did not run".into(), "closing check: the gates did not run", EXIT_REFUSED),
    };
    out.push(format!("high sections leaves {} {} budget {}", small_leaves, large_leaves, show(&b, 30)));
    out.push(format!("CERTIFIED: all three checks of sparse-5 closed; seconds {:.1}", secs));

    // ---------------- closing: nothing below accepts a cell ----------------
    // what the cover check verified, slab by slab, in run order
    let verified = Verified {
        small: smalls.iter().map(|(s, _)| s.cover.clone()).collect(),
        large: larges.iter().map(|(l, _)| l.cover.clone()).collect(),
        gate_lines,
        identity_ok,
    };
    // what ran is the whole of what the domain says
    if let Err(e) = closing::check_complete(&verified) {
        return refused(format!("REFUSED closing check: {}", e), &format!("closing check: {}", e), EXIT_REFUSED);
    }
    // the constants inside the meshes' formulas are the stated ones
    if let Err(e) = closing::check_mesh_constants(p) {
        return refused(format!("REFUSED closing check (mesh constants): {}", e), &format!("closing check: {}", e), EXIT_REFUSED);
    }
    // the worst leaves used for the margins (each re-evaluated above and tied
    // to the largest leaf the cover check verified in its slab)
    let (sw, lw) = match (&small_worst, &large_worst) {
        (Some(a), Some(b)) => (a, b),
        _ => return refused("REFUSED closing check: a mesh has no largest leaf".into(), "closing check: a mesh has no largest leaf", EXIT_REFUSED),
    };
    // least: one function, over the two mesh margins and the nineteen gate margins
    let mut margins: Vec<Interval> = vec![&spec::SMALL_BOUND.iv(p) - sw, &spec::LARGE_BOUND.iv(p) - lw];
    let mut names: Vec<String> = vec![
        format!("small sections, {} - largest delta_cell", spec::SMALL_BOUND.text()),
        format!("large sections, {} - largest base_cell", spec::LARGE_BOUND.text()),
    ];
    margins.extend(gate_margins);
    names.extend(gate_names);
    let (least_at, least) = match closing::least_margin(&margins) {
        Ok(v) => v,
        Err(e) => return refused(format!("REFUSED: {}", e), "least margin not certified", EXIT_REFUSED),
    };
    out.push(format!(
        "least margin (smallest lower end of the {} margins: the two meshes and the {} gates): {} from {}",
        margins.len(),
        spec::GATE_LINES.len(),
        closing::least_text(&least),
        names.get(least_at).map(|s| s.as_str()).unwrap_or("?")
    ));
    out.push(closing::result_line(&verified, &least, p));
    Outcome::Closed { lines: out }
}

/// The RESULT line of a refusal.
pub fn refused_line(reason: &str) -> String {
    let clean: String = reason.chars().map(|c| if c == '"' || c == '\n' { '\'' } else { c }).collect();
    format!("RESULT unit={} certificate={} status=REFUSED reason=\"{}\"", spec::UNIT, spec::CERTIFICATE, clean)
}
