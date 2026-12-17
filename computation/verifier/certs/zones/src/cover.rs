//! The cover of one signed domain (G.19, second MACHINE paragraph):
//!   for i = 8 c_lo .. 8 c_hi - 1: c0 = i/8, c1 = (i+1)/8;
//!   k = 129; while k < k_max: k_next = min(k_max, floor((108 k + 99)/100));
//!     for each orientation (forward then reversed, or reversed only):
//!       bisect w-hat in [0,1]: a slab whose bound is certainly positive is a
//!       leaf; a refused slab is split in two halves, unless its width is
//!       already 2^-depth_limit, in which case the run stops with an error;
//!     k = k_next.
//! The c-cells are distributed over at most 6 worker threads. Intervals never
//! cross a thread boundary (the layer's numbers are not Send): each worker
//! returns plain counts, directed-rounded decimal strings, and the list of
//! its accepted leaves as exact integers. The main thread then checks the
//! cover in exact rational arithmetic (`check.rs`) before any closing line.
//!
//! A worker that panics is caught (`catch_unwind`); its c-cell is reported
//! as an error, the other workers stop at their next slab, and the run
//! refuses. A time limit is checked before every slab by the workers and
//! enforced by the main thread, which stops waiting at the limit (plus a
//! grace of 10 s) even if a worker never returns.

use crate::check::{Domain, QBox, Q};
use crate::num::*;
use crate::prove::{prove, LeafGates, Slab, StopGates, Verdict};
use std::collections::BTreeMap;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering as AO};
use std::sync::mpsc;
use std::sync::Arc;
use std::time::{Duration, Instant};

#[derive(Clone, Copy, Debug)]
pub struct Spec {
    pub clo: i64,
    pub chi: i64,
    pub kmax: i64,
    pub rev_only: bool,
}

/// How a run is carried out (none of this changes what is certified).
#[derive(Clone, Debug)]
pub struct RunCfg {
    /// Refusal at w-hat width 2^-depth_limit (the copy's limit is 8).
    pub depth_limit: u32,
    /// Worker threads, 1 to 6.
    pub threads: usize,
    /// Stop with an error once this instant has passed.
    pub deadline: Option<Instant>,
    /// Test hook: the worker that takes this c-cell index (counted from 0 in
    /// the list of cells run) panics.
    pub panic_cell: Option<i64>,
}

/// One extreme, already printed with directed rounding.
#[derive(Clone, Debug)]
pub struct Ext {
    pub val: String,   // the endpoint that matters (upper for max, lower for min)
    pub ball: String,  // the whole interval
    pub place: String, // where
}

/// One accepted leaf, as exact integers: c in [i/8,(i+1)/8], k in [k0,k1],
/// w-hat in [j/2^d,(j+1)/2^d], and its certified lower endpoint (rounded
/// down, 30 digits in `lo`, 22 digits in `lo22`). Built by `leaf_rec` from
/// the very Slab that `prove` accepted, so the record is the record of what
/// was proved.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct LeafRec {
    pub rev: bool,
    pub i: i64,
    pub k0: i64,
    pub k1: i64,
    pub j: i64,
    pub d: u32,
    pub lo: String,
    pub lo22: String,
}

/// The record of an accepted slab, read off the Slab itself. Refuses a slab
/// that is not of the form of the cover (c in an eighth, w-hat a dyadic
/// interval [j/2^d, (j+1)/2^d]).
pub fn leaf_rec(s: &Slab, margin: &Iv) -> Result<LeafRec, String> {
    let (i, den8) = s.c0;
    if den8 != 8 || s.c1 != (i + 1, 8) {
        return Err(format!("an accepted slab is not an eighth of c: {:?}", s));
    }
    let (j, den) = s.wl;
    if den <= 0 || (den & (den - 1)) != 0 || s.wh != (j + 1, den) || j < 0 || j + 1 > den {
        return Err(format!("an accepted slab is not a dyadic w-hat interval: {:?}", s));
    }
    let d = den.trailing_zeros();
    Ok(LeafRec { rev: s.rev, i, k0: s.k0, k1: s.k1, j, d, lo: lo_sci(margin, 30), lo22: lo_sci(margin, 22) })
}

#[derive(Default, Debug)]
pub struct CellOut {
    pub leaves: u64,
    pub calls: u64,
    pub slabs: u64,        // rank slabs of this c-cell
    pub slab_orients: u64, // (rank slab, orientation) pairs
    pub refusals: BTreeMap<String, u64>,
    pub max_depth: u32,
    pub depth_hist: BTreeMap<u32, u64>,
    pub min_margin: Option<Ext>,
    pub maxes: BTreeMap<&'static str, Ext>, // gate maxima (upper endpoints)
    pub mins: BTreeMap<&'static str, Ext>,  // gate minima (lower endpoints)
    pub islack: Option<i64>,
    pub max_ord_cut: i64,
    pub list: Vec<LeafRec>,
    pub error: Option<String>,
}

fn put_max(m: &mut BTreeMap<&'static str, Ext>, k: &'static str, x: &Iv, place: &str) {
    let v = hi_sci(x, 20);
    let better = match m.get(k) {
        None => true,
        Some(e) => cmp_dec(&v, &e.val) == std::cmp::Ordering::Greater,
    };
    if better {
        m.insert(k, Ext { val: v, ball: iv_str(x, 20), place: place.to_string() });
    }
}

fn put_min(m: &mut BTreeMap<&'static str, Ext>, k: &'static str, x: &Iv, place: &str) {
    let v = lo_sci(x, 20);
    let better = match m.get(k) {
        None => true,
        Some(e) => cmp_dec(&v, &e.val) == std::cmp::Ordering::Less,
    };
    if better {
        m.insert(k, Ext { val: v, ball: iv_str(x, 20), place: place.to_string() });
    }
}

fn reason_key(why: &str) -> String {
    // the reason up to the first ':' or " at " (drop the numbers) for counting
    let mut end = why.len();
    for pat in [":", " at "] {
        if let Some(p) = why.find(pat) {
            end = end.min(p);
        }
    }
    why[..end].to_string()
}

/// The rank slabs of G.19: [k, k_next] from 129 with
/// k_next = min(k_max, floor((108 k + 99)/100)), until k_next = k_max.
pub fn rank_slabs(kmax: i64) -> Vec<(i64, i64)> {
    let mut v = vec![];
    let mut k = 129i64;
    while k < kmax {
        let kn = kmax.min((108 * k + 99) / 100);
        v.push((k, kn));
        k = kn;
    }
    v
}

/// The domain of a signed certificate in the coordinates (c, k, w-hat), for
/// the c-cells i_lo .. i_hi - 1 (all of them for a whole run).
pub fn signed_domain(spec: &Spec, i_lo: i64, i_hi: i64) -> Domain {
    Domain {
        lo: [Q::new(i_lo as i128, 8), Q::int(129), Q::int(0)],
        hi: [Q::new(i_hi as i128, 8), Q::int(spec.kmax as i128), Q::int(1)],
        orients: if spec.rev_only { vec![1] } else { vec![0, 1] },
    }
}

/// The accepted leaves as exact boxes (orientation 1 = reversed).
pub fn leaf_boxes(list: &[LeafRec]) -> Vec<QBox> {
    list.iter()
        .map(|l| {
            let den = 1i128 << l.d;
            QBox {
                orient: if l.rev { 1 } else { 0 },
                lo: [Q::new(l.i as i128, 8), Q::int(l.k0 as i128), Q::new(l.j as i128, den)],
                hi: [Q::new(l.i as i128 + 1, 8), Q::int(l.k1 as i128), Q::new(l.j as i128 + 1, den)],
            }
        })
        .collect()
}

/// Sort the leaf list and return its two digests (FNV-1a 64): of the boxes
/// alone, and of the boxes with their lower endpoints.
pub fn leaf_digests(list: &mut [LeafRec]) -> (u64, u64, String) {
    list.sort();
    let shape: String = list.iter().map(|l| format!("{} {} {} {} {} {}\n", l.rev as u8, l.i, l.k0, l.k1, l.j, l.d)).collect();
    let values: String = list
        .iter()
        .map(|l| format!("{} {} {} {} {} {} {}\n", l.rev as u8, l.i, l.k0, l.k1, l.j, l.d, l.lo))
        .collect();
    (fnv1a64(shape.as_bytes()), fnv1a64(values.as_bytes()), values)
}

/// What happened to one w-hat slab of a group. An accepted slab is reported
/// with the Slab that was passed to `prove`.
pub enum Event<'a> {
    Leaf { slab: &'a Slab, margin: &'a Iv, gates: &'a LeafGates },
    Refused { j: i64, d: u32, why: &'a str },
}

/// The closed bisection of w-hat in [0,1] for one (c-cell, rank slab,
/// orientation) group: every accepted slab and every refusal is reported to
/// `on`, in the order met. Returns Err when the run must stop (a stopping
/// guard, a refusal at the depth limit, the time limit, or `stop` set).
#[allow(clippy::too_many_arguments)]
pub fn bisect_group(
    i: i64,
    k0: i64,
    k1: i64,
    rev: bool,
    cx: Ctx,
    depth_limit: u32,
    sg: &mut StopGates,
    deadline: Option<Instant>,
    stop: Option<&AtomicBool>,
    on: &mut dyn FnMut(Event),
) -> Result<(), String> {
    let c0 = (i, 8);
    let c1 = (i + 1, 8);
    // w-hat interval [j/2^d, (j+1)/2^d]
    let mut stack: Vec<(i64, u32)> = vec![(0, 0)];
    while let Some((j, d)) = stack.pop() {
        if let Some(st) = stop {
            if st.load(AO::Relaxed) {
                return Err("stopped because another worker stopped".into());
            }
        }
        if let Some(dl) = deadline {
            if Instant::now() >= dl {
                return Err("time limit reached".into());
            }
        }
        let den = 1i64 << d;
        let slab = Slab { c0, c1, k0, k1, wl: (j, den), wh: (j + 1, den), rev };
        let place = || {
            format!(
                "{} c in [{}/8,{}/8] k in [{},{}] w-hat in [{}/{},{}/{}]",
                if rev { "reversed" } else { "forward" },
                i,
                i + 1,
                k0,
                k1,
                j,
                den,
                j + 1,
                den
            )
        };
        match prove(&slab, cx, sg, None) {
            Err(e) => return Err(format!("STOP at {}: {}", place(), e)),
            Ok(Verdict::Accept(m, g)) => {
                on(Event::Leaf { slab: &slab, margin: &m, gates: &g });
            }
            Ok(Verdict::Refuse(why)) => {
                on(Event::Refused { j, d, why: &why });
                if d >= depth_limit {
                    return Err(format!(
                        "REFUSED at the depth limit (w-hat width 1/{}): {}: {}",
                        den,
                        place(),
                        why
                    ));
                }
                // lower half first, so the upper half is popped next
                stack.push((2 * j, d + 1));
                stack.push((2 * j + 1, d + 1));
            }
        }
    }
    Ok(())
}

/// Run one c-cell (index i: c in [i/8, (i+1)/8]).
pub fn run_cell(spec: &Spec, i: i64, cx: Ctx, cfg: &RunCfg, stop: &AtomicBool) -> CellOut {
    let mut out = CellOut::default();
    let mut sg = StopGates::default();
    let orients: &[bool] = if spec.rev_only { &[true] } else { &[false, true] };
    for (k, kn) in rank_slabs(spec.kmax) {
        out.slabs += 1;
        for &rev in orients {
            out.slab_orients += 1;
            let mut bad: Option<String> = None;
            let mut on = |ev: Event| match ev {
                Event::Leaf { slab, margin: m, gates: g } => {
                    out.calls += 1;
                    // the record is read off the slab that was proved (one source)
                    let rec = match leaf_rec(slab, m) {
                        Ok(r) => r,
                        Err(e) => {
                            bad.get_or_insert(e);
                            return;
                        }
                    };
                    let (j, d) = (rec.j, rec.d);
                    let den = 1i64 << d;
                    let place = format!(
                        "{} c in [{}/8,{}/8] k in [{},{}] w-hat in [{}/{},{}/{}]",
                        if rec.rev { "reversed" } else { "forward" },
                        rec.i,
                        rec.i + 1,
                        rec.k0,
                        rec.k1,
                        j,
                        den,
                        j + 1,
                        den
                    );
                    out.leaves += 1;
                    let v = rec.lo22.clone();
                    out.list.push(rec);
                    out.max_depth = out.max_depth.max(d);
                    *out.depth_hist.entry(d).or_insert(0) += 1;
                    let better = match &out.min_margin {
                        None => true,
                        Some(e) => cmp_dec(&v, &e.val) == std::cmp::Ordering::Less,
                    };
                    if better {
                        out.min_margin = Some(Ext { val: v, ball: iv_str(m, 22), place: place.clone() });
                    }
                    put_max(&mut out.maxes, "P_s", &g.ps, &place);
                    put_max(&mut out.maxes, "2L/(ord_cut+2)", &g.q2, &place);
                    put_max(&mut out.maxes, "concavity", &g.conc, &place);
                    put_max(&mut out.maxes, "E_run", &g.erun, &place);
                    put_max(&mut out.maxes, "E_diff", &g.ediff, &place);
                    put_max(&mut out.maxes, "L_act", &g.lact, &place);
                    put_max(&mut out.maxes, "s_step", &g.sstep, &place);
                    put_max(&mut out.maxes, "A_ang", &g.aang, &place);
                    put_max(&mut out.maxes, "outer_s", &g.outer, &place);
                    put_max(&mut out.maxes, "high", &g.high, &place);
                    out.max_ord_cut = out.max_ord_cut.max(g.ord_cut);
                }
                Event::Refused { why, .. } => {
                    out.calls += 1;
                    *out.refusals.entry(reason_key(why)).or_insert(0) += 1;
                }
            };
            let r = bisect_group(i, k, kn, rev, cx, cfg.depth_limit, &mut sg, cfg.deadline, Some(stop), &mut on);
            if let Some(e) = bad {
                out.error = Some(e);
                return out;
            }
            if let Err(e) = r {
                out.error = Some(e);
                return out;
            }
        }
    }
    // the stopping-guard extremes over every call of this cell
    let pl = format!("c in [{}/8,{}/8]", i, i + 1);
    if let Some(x) = &sg.xs {
        put_max(&mut out.maxes, "X_s", x, &pl);
    }
    if let Some(x) = &sg.rem_conc {
        put_max(&mut out.maxes, "kappa^2/36 (concavity)", x, &pl);
    }
    if let Some(x) = &sg.rem_norm {
        put_max(&mut out.maxes, "kappa^2/36 (norm2)", x, &pl);
    }
    if let Some(x) = &sg.ombar {
        put_max(&mut out.maxes, "omega-bar", x, &pl);
    }
    if let Some(x) = &sg.kout {
        put_min(&mut out.mins, "kappa_out", x, &pl);
    }
    out.islack = sg.islack;
    out.max_ord_cut = out.max_ord_cut.max(0);
    out
}

pub struct CoverOut {
    /// The c-cells that returned, in the order of `cells`.
    pub cells: Vec<CellOut>,
    /// Set when the main thread stopped waiting (time limit plus grace).
    pub timed_out: bool,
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

/// Grace the main thread allows after the time limit before it gives up on
/// workers that have not returned.
pub const GRACE: Duration = Duration::from_secs(10);

/// Run the cells `cells` (indices into 8 c_lo .. 8 c_hi - 1) on
/// `cfg.threads` workers.
pub fn run(spec: &Spec, cx: Ctx, cfg: &RunCfg, cells: &[i64]) -> CoverOut {
    let n = cells.len();
    let cells_a: Arc<Vec<i64>> = Arc::new(cells.to_vec());
    let next = Arc::new(AtomicUsize::new(0));
    let stop = Arc::new(AtomicBool::new(false));
    let (tx, rx) = mpsc::channel::<(usize, CellOut)>();
    let nthreads = cfg.threads.clamp(1, 6);
    for _ in 0..nthreads {
        let cells_w = Arc::clone(&cells_a);
        let next_w = Arc::clone(&next);
        let stop_w = Arc::clone(&stop);
        let tx_w = tx.clone();
        let spec_w = *spec;
        let cfg_w = cfg.clone();
        std::thread::spawn(move || loop {
            let idx = next_w.fetch_add(1, AO::SeqCst);
            if idx >= cells_w.len() || stop_w.load(AO::SeqCst) {
                break;
            }
            let i = cells_w[idx];
            let r = catch_unwind(AssertUnwindSafe(|| {
                if cfg_w.panic_cell == Some(idx as i64) {
                    panic!("test hook: deliberate panic in the worker of c-cell index {}", idx);
                }
                run_cell(&spec_w, i, cx, &cfg_w, &stop_w)
            }));
            let out = match r {
                Ok(o) => o,
                Err(p) => CellOut {
                    error: Some(format!("a worker panicked in c-cell [{}/8,{}/8]: {}", i, i + 1, panic_text(&*p))),
                    ..CellOut::default()
                },
            };
            if out.error.is_some() {
                stop_w.store(true, AO::SeqCst);
            }
            if tx_w.send((idx, out)).is_err() {
                break;
            }
        });
    }
    drop(tx);
    let mut got: Vec<(usize, CellOut)> = Vec::with_capacity(n);
    let mut timed_out = false;
    while got.len() < n {
        let r = match cfg.deadline {
            Some(dl) => {
                let limit = dl + GRACE;
                let now = Instant::now();
                if now >= limit {
                    Err(mpsc::RecvTimeoutError::Timeout)
                } else {
                    rx.recv_timeout(limit - now)
                }
            }
            None => rx.recv().map_err(|_| mpsc::RecvTimeoutError::Disconnected),
        };
        match r {
            Ok(x) => got.push(x),
            Err(mpsc::RecvTimeoutError::Timeout) => {
                stop.store(true, AO::SeqCst);
                timed_out = true;
                break;
            }
            Err(mpsc::RecvTimeoutError::Disconnected) => break,
        }
    }
    got.sort_by_key(|(i, _)| *i);
    CoverOut { cells: got.into_iter().map(|(_, c)| c).collect(), timed_out }
}
