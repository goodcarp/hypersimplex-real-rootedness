//! A parallel bisection driver (std::thread only). A cover is a set of start
//! cells; a worker takes a cell, evaluates it, and either ACCEPTS it (a
//! certified leaf), SPLITS it into children (pushed back on the shared stack),
//! or REFUSES (a hard failure that stops the whole cover). The set of leaves
//! does not depend on the number of threads or on the order: each cell's fate
//! depends only on the cell. A cover is CLOSED only when the stack is empty,
//! no cell is in flight and nothing refused; only then is a result returned.
//!
//! The driver keeps the exact cell it handed to the worker for every accepted
//! leaf (`CoverResult::cells`), so that the caller can check in exact
//! rational arithmetic that the accepted cells tile the domain (`tiling.rs`).
//!
//! Failure handling (no hangs): a panic inside the evaluation of a cell is
//! caught and turned into a refusal of the whole cover (the in-flight count
//! is decremented as for any finished cell, so the other workers stop); a
//! deadline, when given, is checked before every cell is taken and while
//! waiting, and refuses the cover once it has passed.
//!
//! `Interval` is not `Send` (it owns MPFR memory), so the workers report a
//! leaf's margin as printed lower ends (rounded down, see `num::Margin`).

use crate::num::{Margin, Num};
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::{Condvar, Mutex, MutexGuard, PoisonError};
use std::time::{Duration, Instant};

#[derive(Debug, Clone)]
pub struct Refusal {
    pub cell: String,
    pub quantity: String,
    pub detail: String,
}

impl std::fmt::Display for Refusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "REFUSED: cell {} ; quantity {} ; {}", self.cell, self.quantity, self.detail)
    }
}

pub fn refuse(cell: impl Into<String>, quantity: impl Into<String>, detail: impl Into<String>) -> Refusal {
    Refusal { cell: cell.into(), quantity: quantity.into(), detail: detail.into() }
}

/// The message of a caught panic (its payload only; never a source location,
/// so no path of the build machine reaches a transcript).
pub fn panic_message(p: &(dyn std::any::Any + Send)) -> String {
    if let Some(s) = p.downcast_ref::<&str>() {
        (*s).to_string()
    } else if let Some(s) = p.downcast_ref::<String>() {
        s.clone()
    } else {
        "a panic without a message".to_string()
    }
}

/// A cell that can describe itself in a refusal, and say its depth.
pub trait CellDesc {
    fn desc(&self) -> String;
    fn depth(&self) -> u32;
}

pub struct Leaf {
    pub margin: Margin,   // certified lower end of the margin, rounded down
    pub value_s: String,  // the accepted enclosure, outward
    pub depth: u32,
    pub desc: String,
}

pub enum Step<J> {
    Accept(Leaf),
    Split(Vec<J>),
}

pub struct CoverResult<J> {
    pub leaves: u64,
    pub nodes: u64,
    pub max_depth: u32,
    pub depth_hist: Vec<u64>,
    pub least: Option<Leaf>,
    /// every accepted cell, exactly as it was handed to the worker
    pub cells: Vec<J>,
    /// the certified margin of each accepted cell, in the order of `cells`
    /// (pushed in the same locked block)
    pub margins: Vec<Margin>,
}

struct State<J> {
    stack: Vec<J>,
    in_flight: usize,
    failed: Option<Refusal>,
    res: CoverResult<J>,
}

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(PoisonError::into_inner)
}

/// true iff `a` should replace `b` as the least leaf: smaller margin, ties
/// broken by the cell description (so the printed least leaf does not depend
/// on the thread schedule).
fn better(a: &Leaf, b: &Leaf) -> bool {
    crate::num::precedes(&a.margin, &a.desc, &b.margin, &b.desc)
}

pub fn run_cover<J, F>(start: Vec<J>, threads: usize, prec: u32, deadline: Option<Instant>, f: F) -> Result<CoverResult<J>, Refusal>
where
    J: Send + Clone + CellDesc,
    F: Fn(&mut Num, J) -> Result<Step<J>, Refusal> + Sync,
{
    let st = Mutex::new(State {
        stack: start,
        in_flight: 0,
        failed: None,
        res: CoverResult { leaves: 0, nodes: 0, max_depth: 0, depth_hist: Vec::new(), least: None, cells: Vec::new(), margins: Vec::new() },
    });
    let cv = Condvar::new();
    let threads = threads.clamp(1, 6);
    std::thread::scope(|s| {
        for _ in 0..threads {
            s.spawn(|| {
                let mut num = Num::new(prec);
                loop {
                    let job = {
                        let mut g = lock(&st);
                        loop {
                            if g.failed.is_some() {
                                break None;
                            }
                            if let Some(d) = deadline {
                                if Instant::now() >= d {
                                    g.failed = Some(refuse("(cover)", "time limit", "the time limit was reached before the cover closed"));
                                    break None;
                                }
                            }
                            if let Some(j) = g.stack.pop() {
                                g.in_flight += 1;
                                break Some(j);
                            }
                            if g.in_flight == 0 {
                                break None;
                            }
                            g = cv.wait_timeout(g, Duration::from_millis(500)).unwrap_or_else(PoisonError::into_inner).0;
                        }
                    };
                    let job = match job {
                        Some(j) => j,
                        None => {
                            cv.notify_all();
                            return;
                        }
                    };
                    let cell = job.clone();
                    let out = match catch_unwind(AssertUnwindSafe(|| f(&mut num, job))) {
                        Ok(r) => r,
                        Err(p) => {
                            // the per-thread caches may be inconsistent after a
                            // panic; this worker stops after reporting it
                            num = Num::new(prec);
                            Err(refuse(cell.desc(), "evaluation of the cell", format!("a worker thread panicked: {}", panic_message(p.as_ref()))))
                        }
                    };
                    // One source for a leaf's record and for the box that was
                    // evaluated: the leaf must describe exactly the cell that
                    // was handed to the worker, at its depth. A leaf that does
                    // not is a refusal (it is never recorded).
                    let out = match out {
                        Ok(Step::Accept(leaf)) if leaf.desc != cell.desc() || leaf.depth != cell.depth() => Err(refuse(
                            cell.desc(),
                            "driver bookkeeping",
                            format!("the accepted leaf describes {} at depth {}, not the evaluated cell", leaf.desc, leaf.depth),
                        )),
                        o => o,
                    };
                    let mut g = lock(&st);
                    g.in_flight -= 1;
                    g.res.nodes += 1;
                    match out {
                        Ok(Step::Accept(leaf)) => {
                            g.res.leaves += 1;
                            let d = leaf.depth as usize;
                            if g.res.depth_hist.len() <= d {
                                g.res.depth_hist.resize(d + 1, 0);
                            }
                            g.res.depth_hist[d] += 1;
                            if leaf.depth > g.res.max_depth {
                                g.res.max_depth = leaf.depth;
                            }
                            let replace = match &g.res.least {
                                None => true,
                                Some(l) => better(&leaf, l),
                            };
                            g.res.margins.push(leaf.margin.clone());
                            if replace {
                                g.res.least = Some(leaf);
                            }
                            g.res.cells.push(cell);
                        }
                        Ok(Step::Split(children)) => {
                            g.stack.extend(children);
                        }
                        Err(r) => {
                            if g.failed.is_none() {
                                g.failed = Some(r);
                            }
                        }
                    }
                    drop(g);
                    cv.notify_all();
                }
            });
        }
    });
    let g = st.into_inner().unwrap_or_else(PoisonError::into_inner);
    if let Some(r) = g.failed {
        return Err(r);
    }
    if !(g.stack.is_empty() && g.in_flight == 0) {
        return Err(refuse("(cover)", "driver bookkeeping", "the workers stopped with cells left or in flight"));
    }
    Ok(g.res)
}
