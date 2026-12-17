//! THE CLOSING CHECKS, run after every part of a certificate and before its
//! CERTIFIED line and its CLOSED RESULT line. Each one can only refuse; none
//! changes an evaluation, a comparison used in accepting a cell, a threshold
//! or a subdivision.
//!
//!  * The statement (`spec.rs`) is consistent with itself: the variance and
//!    gradient covers and the budget floor run over the row's whole band,
//!    and the secant start cells put every c of the band in a cell with its
//!    own m = ceil(c) (E.13, "What is covered").
//!  * Every part of the certificate ran, exactly once, in the stated order
//!    (both halves of every cover), and every cover's least cell margin was
//!    recorded among the margins that the RESULT line's least is taken from.
//!  * Every accepted cell's recorded enclosure, as the cover returned it and
//!    as the cell dump prints it, satisfies the STATED inequality (the floor
//!    v_*, the epsilon of D.11, the secant gate SEC_GATE of `spec.rs`), read
//!    back as a decimal at 512 bits and compared with the layer's certain
//!    comparison. The acceptance itself happened in the evaluator; this is a
//!    second statement of it against the statement's constant.
//!  * The exponent floor of k0 that the secant evaluation uses equals the
//!    stated K0_FLOOR (a probe on every start cell at the least j_act, where
//!    the floor is the larger of the two).
//!
//! `exit_code` is the exit status of a run of several certificates.

use crate::cover::Leaf;
use crate::gates::Gates;
use crate::q::Q;
use crate::secant::{self, SCell};
use crate::spec::{self, RowCert, SecSpec};
use ivl::Interval;

/// The status of one certificate run.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Status {
    Closed,
    Refused,
}

/// The exit status of a run of certificates: 0 only if at least one
/// certificate ran and every one of them closed, 2 otherwise.
pub fn exit_code(statuses: &[Status]) -> i32 {
    if !statuses.is_empty() && statuses.iter().all(|s| *s == Status::Closed) {
        0
    } else {
        2
    }
}

const RP: u32 = 512;

/// "[lo,hi]" as printed by `Interval::to_decimal_string` (lo rounded down,
/// hi rounded up), read back outward.
pub fn read_enclosure(s: &str) -> Result<Interval, String> {
    let t = s
        .strip_prefix('[')
        .and_then(|t| t.strip_suffix(']'))
        .ok_or_else(|| format!("the recorded enclosure {:?} is not of the form [lo,hi]", s))?;
    let (lo, hi) = t.split_once(',').ok_or_else(|| format!("the recorded enclosure {:?} has no comma", s))?;
    Interval::from_decimal_bounds(lo, hi, RP).map_err(|e| format!("the recorded enclosure {:?} is not readable: {}", s, e.0))
}

/// E.3: every recorded lower bound of Var/V (a decimal rounded down) is
/// certainly > v_*.
pub fn recheck_variance<C: std::fmt::Debug>(leaves: &[Leaf<C>], vstar: Q) -> Result<usize, String> {
    let vs = vstar.iv(RP);
    for l in leaves {
        let v = Interval::from_decimal(&l.enclosure, RP).map_err(|e| format!("the recorded bound {:?} of the cell {:?} is not readable: {}", l.enclosure, l.cell, e.0))?;
        if !v.gt(&vs) {
            return Err(format!("the recorded bound {} of the accepted cell {:?} is not certainly > {}", l.enclosure, l.cell, vstar));
        }
    }
    Ok(leaves.len())
}

/// D.11: every recorded enclosure of Delta lies certainly inside (-eps, eps).
pub fn recheck_gradient<C: std::fmt::Debug>(leaves: &[Leaf<C>], eps: Q) -> Result<usize, String> {
    let e = eps.iv(RP);
    let ne = -&e;
    for l in leaves {
        let d = read_enclosure(&l.enclosure)?;
        if !(d.lt(&e) && d.gt(&ne)) {
            return Err(format!("the recorded Delta {} of the accepted cell {:?} is not certainly inside (-{}, {})", l.enclosure, l.cell, eps, eps));
        }
    }
    Ok(leaves.len())
}

/// E.13: every recorded enclosure of (E.12.2) is certainly < SEC_GATE.
pub fn recheck_secant<C: std::fmt::Debug>(leaves: &[Leaf<C>]) -> Result<usize, String> {
    let g = spec::SEC_GATE.iv(RP);
    for l in leaves {
        let v = read_enclosure(&l.enclosure)?;
        if !v.lt(&g) {
            return Err(format!("the recorded value {} of the accepted slab {:?} is not certainly < {}", l.enclosure, l.cell, spec::SEC_GATE));
        }
    }
    Ok(leaves.len())
}

/// The statement of a row certificate is consistent with its band.
pub fn check_row_statement(r: &RowCert) -> Result<String, String> {
    let (lo, hi) = (r.c_lo, r.c_hi);
    if !(lo < hi) {
        return Err(format!("the band [{}, {}] is empty", lo, hi));
    }
    if (r.var.c0, r.var.c1) != (lo, hi) {
        return Err(format!("E.3 runs on [{}, {}], not on the band [{}, {}]", r.var.c0, r.var.c1, lo, hi));
    }
    if (r.grad.c0, r.grad.c1) != (lo, hi) {
        return Err(format!("D.11 runs on [{}, {}], not on the band [{}, {}]", r.grad.c0, r.grad.c1, lo, hi));
    }
    if r.budget.c0 != lo {
        return Err(format!("the budget floor c0 = {} is not the band's lower end {}", r.budget.c0, lo));
    }
    if r.budget.lambda0 != r.sec.lambda0 || r.budget.pstar != r.sec.pstar || r.fourier.pstar != r.sec.pstar {
        return Err("the threshold lambda0 or the prefactor p_* differs between the parts of the row".into());
    }
    check_secant_cells(&r.sec, lo, hi)?;
    Ok(format!("E.3, D.11 on the band [{}, {}]; the budget floor c0 = {}; the secant cells put every c of the band in a cell with m = ceil(c)", lo, hi, r.budget.c0))
}

/// ceil of an exact rational.
fn ceil(q: Q) -> i128 {
    let f = q.n.div_euclid(q.d);
    if f * q.d == q.n {
        f
    } else {
        f + 1
    }
}

/// Every c of [lo, hi] lies in a start cell [a, b] (or {a}) whose m is
/// ceil(c), and every start cell lies in the band with m - 1 <= a <= b <= m.
pub fn check_secant_cells(sec: &SecSpec, lo: Q, hi: Q) -> Result<(), String> {
    if sec.cells.is_empty() {
        return Err("no secant start cell".into());
    }
    for (a, b, m) in &sec.cells {
        let mq = Q::new(*m as i128, 1);
        if !(lo <= *a && *a <= *b && *b <= hi) {
            return Err(format!("the secant cell [{}, {}] is not inside the band [{}, {}]", a, b, lo, hi));
        }
        if !(mq.sub(Q::int(1)) <= *a && *b <= mq) {
            return Err(format!("the secant cell [{}, {}] does not lie in [m - 1, m] for m = {}", a, b, m));
        }
        if a == b && ceil(*a) != *m as i128 {
            return Err(format!("the secant singleton {{{}}} has m = {}, not ceil = {}", a, m, ceil(*a)));
        }
    }
    // For each m, the points of the band with ceil(c) = m form
    // [max(m-1, lo), min(m, hi)] without its left end when that end is m - 1.
    // They must be covered by the cells with this m.
    for m in ceil(lo)..=ceil(hi) {
        let mq = Q::new(m, 1);
        let left = mq.sub(Q::int(1)).max(lo);
        let right = if mq < hi { mq } else { hi };
        let left_open = left == mq.sub(Q::int(1));
        if right < left || (left_open && right == left) {
            continue;
        }
        let mine: Vec<(Q, Q)> = sec.cells.iter().filter(|(_, _, mm)| *mm as i128 == m).map(|(a, b, _)| (*a, *b)).collect();
        if left == right {
            if !mine.iter().any(|(a, b)| *a <= left && left <= *b) {
                return Err(format!("c = {} lies in no secant cell with m = {}", left, m));
            }
            continue;
        }
        let mut iv: Vec<(Q, Q)> = mine.iter().filter(|(a, b)| a < b).cloned().collect();
        iv.sort();
        let mut reach = left;
        let mut started = false;
        for (a, b) in iv {
            if a > reach {
                break;
            }
            started = true;
            if b > reach {
                reach = b;
            }
        }
        if !started || reach < right {
            return Err(format!("the secant cells with m = {} do not cover ({}, {}] of the band", m, left, right));
        }
    }
    Ok(())
}

/// The parts that ran are exactly the stated parts, each once, in order.
pub fn check_parts(expected: &[String], ran: &[String]) -> Result<(), String> {
    if expected != ran {
        return Err(format!("the parts that ran ({}) are not the parts of the statement ({})", ran.join(", "), expected.join(", ")));
    }
    Ok(())
}

/// Every cover's least cell margin is recorded, once, among the margins of
/// the RESULT line's least.
pub fn check_cover_records(covers: &[String], g: &Gates) -> Result<(), String> {
    for c in covers {
        let n = g.records.iter().filter(|(name, _)| name == c).count();
        if n != 1 {
            return Err(format!("the cover {} has {} records among the margins of the least, not 1", c, n));
        }
    }
    Ok(())
}

/// The exponent floor of k0 in the secant evaluation equals K0_FLOOR: on
/// every start cell at j_act = J_ACT.0, both orientations, the evaluation's
/// k0 must equal max(K0_FLOOR, lambda0 u_min (1 + u_min/c_max)) with u_min
/// as the evaluation recorded it. Ok: in how many probes the floor binds.
pub fn probe_k0(sec: &SecSpec, prec: u32) -> Result<(usize, usize), String> {
    let row = secant::Row { lambda0: sec.lambda0, pstar: sec.pstar };
    let mut n = 0;
    let mut binds = 0;
    for (root, (a, b, m)) in sec.cells.iter().enumerate() {
        for rev in spec::HALVES {
            let s = SCell { cl: *a, ch: *b, m: *m, j: spec::J_ACT.0, root };
            let p = secant::parts(&s, rev, &row, prec)?;
            let f = sec.lambda0.mul(p.umin).mul(Q::int(1).add(p.umin.div(s.ch)));
            let want = Q::int(spec::K0_FLOOR).max(f);
            if p.k0q != want {
                return Err(format!("the secant evaluation's k0 on {:?} is {}, not max({}, {}) = {}", s, p.k0q, spec::K0_FLOOR, f, want));
            }
            n += 1;
            if want == Q::int(spec::K0_FLOOR) {
                binds += 1;
            }
        }
    }
    if binds == 0 {
        return Err("the k0 probe never meets the floor K0_FLOOR, so it does not test it".into());
    }
    Ok((n, binds))
}
