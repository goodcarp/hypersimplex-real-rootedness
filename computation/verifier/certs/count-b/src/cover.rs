//! A bisection-cover driver on std::thread (at most the requested number of
//! threads, the calling thread included). The decision on each cell is
//! deterministic, so the set of accepted cells, their number, the greatest
//! depth and the least margin do not depend on the order in which threads
//! take cells. The accepted cells are returned (sorted), so that the caller
//! can check the cover in exact rational arithmetic (`tiling.rs`).
//!
//! A cell is ACCEPTED (its inequality certified on the whole cell), SPLIT
//! (its children replace it; together they are the whole cell), or FATAL
//! (the program stops: a cell that is neither accepted nor splittable within
//! the text's limits). The run is closed only when the work stack is empty
//! and nothing was fatal.
//!
//! Three things end a run as FATAL, never as a hang or a silent pass:
//!  * a panic inside the evaluation of a cell, in any worker thread (it is
//!    caught with `catch_unwind`, recorded, and every worker stops);
//!  * the time limit (`limits.rs`), checked before every cell;
//!  * an accepted cell whose certified margin is not a positive decimal.
//!    The driver re-reads the margin that the evaluator returned, as an
//!    exact decimal, and requires it to be > 0. This is a second, separate
//!    statement of the acceptance rule.

use ivl::Interval;
use std::fmt::Debug;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Mutex, MutexGuard};
use std::thread;
use std::time::{Duration, Instant};

pub enum Verdict<C> {
    /// Certified. `margin` is a decimal LOWER bound of the cell's margin
    /// (threshold minus the certified bound), printed rounded down.
    /// `enclosure` is the certified quantity as printed for the cell dump.
    Accept { margin: String, enclosure: String },
    Split(Vec<C>),
    Fatal(String),
}

/// One accepted cell.
#[derive(Clone)]
pub struct Leaf<C> {
    pub cell: C,
    pub depth: u32,
    pub margin: String,
    pub enclosure: String,
}

/// The result of a closed run.
pub struct CoverOut<C> {
    /// Every accepted cell, sorted by its printed form.
    pub leaves: Vec<Leaf<C>>,
    /// Every cell evaluated.
    pub nodes: u64,
    pub max_depth: u32,
    /// The least margin lower bound over the accepted cells, and its cell
    /// ("-" if there is no accepted cell).
    pub least_margin: String,
    pub least_cell: String,
}

struct Local<C> {
    nodes: u64,
    leaves: Vec<Leaf<C>>,
}

/// A mutex lock that survives poisoning (a panic is already recorded as
/// fatal; the data under these locks stay consistent).
fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(|e| e.into_inner())
}

/// True iff decimal a < decimal b, compared at 512 bits on the decimal
/// values (both are printed lower bounds).
pub fn dec_less(a: &str, b: &str) -> bool {
    match (Interval::from_decimal(a, 512), Interval::from_decimal(b, 512)) {
        (Ok(x), Ok(y)) => x.lower().lt(&y.lower()),
        _ => false,
    }
}

/// True iff the decimal `m` is certainly > 0. "UNDEFINED" or anything that
/// is not a decimal gives false.
pub fn margin_positive(m: &str) -> bool {
    match Interval::from_decimal(m, 128) {
        Ok(x) => x.gt(&Interval::zero(128)),
        Err(_) => false,
    }
}

/// The text of a caught panic.
pub fn panic_text(p: &(dyn std::any::Any + Send)) -> String {
    if let Some(s) = p.downcast_ref::<&str>() {
        (*s).to_string()
    } else if let Some(s) = p.downcast_ref::<String>() {
        s.clone()
    } else {
        "a panic without a message".to_string()
    }
}

/// The cover with the process-wide time limit of `limits.rs`.
pub fn run<C, F>(starts: Vec<C>, threads: usize, f: F) -> Result<CoverOut<C>, String>
where
    C: Send + Clone + Debug,
    F: Fn(&C, u32) -> Verdict<C> + Sync,
{
    run_until(starts, threads, crate::limits::deadline(), f)
}

/// The cover with an explicit deadline (None: no limit).
pub fn run_until<C, F>(starts: Vec<C>, threads: usize, deadline: Option<Instant>, f: F) -> Result<CoverOut<C>, String>
where
    C: Send + Clone + Debug,
    F: Fn(&C, u32) -> Verdict<C> + Sync,
{
    let stack: Mutex<Vec<(C, u32)>> = Mutex::new(starts.into_iter().map(|c| (c, 0u32)).collect());
    let in_flight = AtomicUsize::new(0);
    let stop = AtomicBool::new(false);
    let fatal: Mutex<Option<String>> = Mutex::new(None);
    let locals: Mutex<Vec<Local<C>>> = Mutex::new(Vec::new());
    let threads = threads.max(1);

    let set_fatal = |msg: String| {
        let mut fa = lock(&fatal);
        if fa.is_none() {
            *fa = Some(msg);
        }
        stop.store(true, Ordering::SeqCst);
    };

    // The calling thread is one of the `threads` workers: threads - 1 are
    // spawned, so no more than `threads` threads ever run.
    let work = || {
        let mut loc = Local { nodes: 0, leaves: Vec::new() };
        loop {
            if stop.load(Ordering::SeqCst) {
                break;
            }
            if let Some(d) = deadline {
                if Instant::now() > d {
                    set_fatal(crate::limits::expired_message());
                    break;
                }
            }
            let item = {
                let mut st = lock(&stack);
                let it = st.pop();
                if it.is_some() {
                    in_flight.fetch_add(1, Ordering::SeqCst);
                }
                it
            };
            match item {
                Some((cell, depth)) => {
                    loc.nodes += 1;
                    let res = catch_unwind(AssertUnwindSafe(|| f(&cell, depth)));
                    match res {
                        Ok(Verdict::Accept { margin, enclosure }) => {
                            if margin_positive(&margin) {
                                loc.leaves.push(Leaf { cell, depth, margin, enclosure });
                            } else {
                                set_fatal(format!(
                                    "an accepted cell has a margin that is not certainly positive ({}) (depth {}, cell {:?})",
                                    margin, depth, cell
                                ));
                            }
                        }
                        Ok(Verdict::Split(children)) => {
                            let mut st = lock(&stack);
                            for ch in children {
                                st.push((ch, depth + 1));
                            }
                        }
                        Ok(Verdict::Fatal(msg)) => {
                            set_fatal(format!("{} (depth {}, cell {:?})", msg, depth, cell));
                        }
                        Err(p) => {
                            set_fatal(format!(
                                "a panic in a worker thread: {} (depth {}, cell {:?})",
                                panic_text(&*p),
                                depth,
                                cell
                            ));
                        }
                    }
                    in_flight.fetch_sub(1, Ordering::SeqCst);
                }
                None => {
                    if in_flight.load(Ordering::SeqCst) == 0 && lock(&stack).is_empty() {
                        break;
                    }
                    thread::sleep(Duration::from_micros(200));
                }
            }
        }
        lock(&locals).push(loc);
    };
    thread::scope(|s| {
        let w = &work;
        for _ in 1..threads {
            s.spawn(move || w());
        }
        w();
    });

    if let Some(msg) = fatal.into_inner().unwrap_or_else(|e| e.into_inner()) {
        return Err(msg);
    }
    if !stack.into_inner().unwrap_or_else(|e| e.into_inner()).is_empty() {
        return Err("cover stopped with cells left".into());
    }
    if in_flight.load(Ordering::SeqCst) != 0 {
        return Err("cover stopped with a cell in progress".into());
    }
    let mut nodes = 0;
    let mut leaves: Vec<(String, Leaf<C>)> = Vec::new();
    for l in locals.into_inner().unwrap_or_else(|e| e.into_inner()) {
        nodes += l.nodes;
        for leaf in l.leaves {
            leaves.push((format!("{:?}", leaf.cell), leaf));
        }
    }
    leaves.sort_by(|a, b| a.0.cmp(&b.0));
    let mut max_depth = 0;
    for (_, leaf) in &leaves {
        max_depth = max_depth.max(leaf.depth);
    }
    let least = crate::gates::least_of(leaves.iter().map(|(key, leaf)| (leaf.margin.as_str(), key.as_str())));
    let (least_margin, least_cell) = least.unwrap_or_else(|| ("-".into(), "-".into()));
    Ok(CoverOut { leaves: leaves.into_iter().map(|(_, l)| l).collect(), nodes, max_depth, least_margin, least_cell })
}
