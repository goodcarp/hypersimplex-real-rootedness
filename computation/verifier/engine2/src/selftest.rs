//! `engine2 selftest`: built-in checks; exit 0 only if all pass.

use crate::eval::{
    self, big_d, eval_node, eval_node_opts, eval_pair, eval_pair_with, log_t, node_logs, principal_pair, reference_direct, sec_vals, Bound,
    Opts, SkipEvent, SkipKind, TailBranch, Tables,
};
use crate::exact;
use crate::fastcheck;
use crate::output;
use ivl::Interval;

struct Report {
    passed: u32,
    failed: u32,
}

impl Report {
    fn check(&mut self, ok: bool, what: &str) {
        if ok {
            self.passed += 1;
        } else {
            self.failed += 1;
            println!("  FAIL: {}", what);
        }
    }
}

/// Two enclosures of one real number must meet.
fn overlap(a: &Interval, b: &Interval) -> bool {
    a.is_finite() && b.is_finite() && !a.lt(b) && !a.gt(b)
}

fn short(x: &Interval) -> String {
    x.to_decimal_string(12)
}

pub fn run() -> bool {
    let mut r = Report { passed: 0, failed: 0 };
    let t0 = std::time::Instant::now();

    // 1. The principal pair, evaluated numerically by the generic pair
    //    formula, encloses (-1)^j ref_j: its contribution to m_j encloses 1.
    println!("[1] principal roots enclose (-1)^j ref_j");
    let mut count = 0;
    for &(k, n, prec) in &[(2u32, 5u32, 128u32), (3, 9, 128), (5, 11, 128), (7, 30, 128), (12, 50, 128), (40, 200, 128), (64, 130, 256), (100, 2100, 128), (3, 190, 512)] {
        let mut t = Tables::new(k, n, prec);
        let d = big_d(k, n);
        let step = ((d - 1) / 40).max(1);
        let mut j = 1;
        while j < d {
            let (contrib, raw) = principal_pair(&mut t, j);
            let one = Interval::one(prec);
            r.check(contrib.encloses(&one), &format!("({},{}) j={} principal contribution {} does not contain 1", k, n, j, short(&contrib)));
            let reference = reference_direct(&t, j);
            let signed = if j % 2 == 1 { reference.neg() } else { reference };
            r.check(overlap(&raw, &signed), &format!("({},{}) j={} principal pair {} misses (-1)^j ref_j {}", k, n, j, short(&raw), short(&signed)));
            count += 1;
            j += step;
        }
    }
    println!("    {} nodes", count);

    // 2. (k, n) = (2, 4) is refused, at every precision from 128 to 4096 bits.
    println!("[2] (2,4) is refused at every precision");
    let mut p = eval::START_PREC;
    while p <= eval::MAX_PREC_BITS {
        let mut t = Tables::new(2, 4, p);
        let ev = eval_node(&mut t, 1, true);
        let zero = Interval::zero(p);
        r.check(!ev.m.gt(&zero), &format!("(2,4) node 1 at {} bits: lower bound positive: {}", p, short(&ev.m)));
        r.check(ev.m.encloses(&zero), &format!("(2,4) node 1 at {} bits: enclosure {} does not contain the exact value 0", p, short(&ev.m)));
        p *= 2;
    }
    let res = eval_pair(2, 4, true, |_| {});
    r.check(!res.certified && res.max_prec == eval::MAX_PREC_BITS, "(2,4) certified, or not tried up to 4096 bits");
    println!("    refused; max precision tried {}", res.max_prec);

    // 3. With and without skipping: enclosures overlap at every node.
    println!("[3] skipping and no skipping give overlapping enclosures");
    let mut nodes = 0;
    for &(k, n) in &[(3u32, 9u32), (5, 11), (7, 30), (10, 60), (20, 100), (40, 90), (64, 140), (30, 600)] {
        let d = big_d(k, n);
        let mut t = Tables::new(k, n, 128);
        let (mut ts, mut tn, mut sk) = (0u64, 0u64, 0u64);
        for j in 1..d {
            let a = eval_node(&mut t, j, true);
            let b = eval_node(&mut t, j, false);
            ts += a.terms;
            tn += b.terms;
            sk += a.skips;
            r.check(overlap(&a.m, &b.m), &format!("({},{}) j={}: skip {} vs no skip {}", k, n, j, short(&a.m), short(&b.m)));
            r.check(b.skips == 0, "no-skip mode skipped");
            nodes += 1;
        }
        println!("    ({},{}): roots evaluated {} with skipping ({} skips), {} without", k, n, ts, sk, tn);
    }
    println!("    {} nodes", nodes);

    // 4. Direct evaluation from the exact h*-polynomial (no root sum):
    //    m_j = (-1)^j H(-x_j) / (1 + x_j)^n / ref_j, x_j = r_j^k, at 256 bits,
    //    must meet the engine's enclosure at every node.
    println!("[4] direct evaluation from exact h* meets the root-sum enclosure");
    let mut nodes = 0;
    for &(k, n) in &[(2u32, 4u32), (2, 5), (2, 7), (3, 6), (3, 7), (3, 9), (4, 9), (4, 14), (5, 11), (5, 13), (6, 13)] {
        let h = match exact::hstar(k, n) {
            Some(h) => h,
            None => {
                r.check(false, &format!("h* of ({},{}) left i128", k, n));
                continue;
            }
        };
        let d = big_d(k, n);
        r.check(h.len() as u32 == d + 1, &format!("({},{}): deg h* = {} but D = {}", k, n, h.len() as i64 - 1, d));
        r.check(h.iter().all(|&c| c >= 0) && h[0] == 1, &format!("({},{}): h* not nonnegative with h_0 = 1: {:?}", k, n, h));
        let hp = 256;
        let tt = Tables::new(k, n, hp);
        let mut t = Tables::new(k, n, 128);
        for j in 1..d {
            let nl = node_logs(&tt, j);
            let x = (&nl.log_r * &Interval::from_i64(i64::from(k), hp)).exp();
            let mut s = Interval::zero(hp);
            for (deg, &c) in h.iter().enumerate() {
                let term = &Interval::from_decimal(&c.to_string(), hp).unwrap() * &x.powi(deg as i64);
                s = if deg % 2 == 0 { &s + &term } else { &s - &term };
            }
            let s = &s / &(&Interval::one(hp) + &x).powi(i64::from(n));
            let m_direct = &s / &reference_direct(&tt, j);
            let m_direct = if j % 2 == 1 { m_direct.neg() } else { m_direct };
            let ev = eval_node(&mut t, j, true);
            r.check(overlap(&ev.m, &m_direct), &format!("({},{}) j={}: root sum {} vs direct {}", k, n, j, short(&ev.m), short(&m_direct)));
            if (k, n) != (2, 4) {
                r.check(m_direct.gt(&Interval::zero(hp)), &format!("({},{}) j={}: direct m_j not positive {}", k, n, j, short(&m_direct)));
            }
            nodes += 1;
        }
    }
    println!("    {} nodes", nodes);

    // 5. The skip bound against the evaluated tail: in a section, after the
    //    pairs h < h0, the sum R of the remaining roots must satisfy
    //    |R| <= (l - 2 h0) T(theta_h0). R is evaluated root by root; the check
    //    fails if R's enclosure lies entirely above the bound.
    println!("[5] the skip bound dominates the evaluated tail of a section");
    let mut checks = 0;
    for &(k, n, j) in &[(5u32, 11u32, 3u32), (12, 50, 7), (12, 50, 30), (40, 90, 20), (40, 90, 45), (64, 140, 1), (64, 140, 70), (30, 600, 300)] {
        let mut t = Tables::new(k, n, 128);
        let nl = node_logs(&t, j);
        for q in 0..k {
            let sv = sec_vals(&t, q, &nl);
            let l = k - q;
            let groups = (l + 1) / 2;
            // values of every group, with its sign (-1)^(q+j) or (-1)^j
            let mut vals = Vec::new();
            let mut bounds = Vec::new();
            for h in 0..groups {
                let a = t_angle(&mut t, q, h);
                let (u, lt) = log_t(&t, &sv, &a);
                let rem = l - 2 * h;
                bounds.push((&lt + &t.log_count[rem as usize]).exp());
                let v = if a.real {
                    let v = lt.exp();
                    if j % 2 == 1 { v.neg() } else { v }
                } else {
                    let v = eval::pair_value(&t, &sv, &a, &u, &lt);
                    if (q + j) % 2 == 1 { v.neg() } else { v }
                };
                vals.push(v);
            }
            for h0 in 0..groups {
                let mut tail = Interval::zero(128);
                for v in &vals[h0 as usize..] {
                    tail = &tail + v;
                }
                let b = &bounds[h0 as usize];
                r.check(!tail.abs().gt(b), &format!("({},{}) j={} q={} h0={}: tail {} above bound {}", k, n, j, q, h0, short(&tail), short(b)));
                checks += 1;
            }
        }
    }
    println!("    {} (section, h0) checks", checks);

    // 6. Small pairs are certified, and the margins agree with the direct
    //    evaluation's order of magnitude (sanity of the whole path).
    println!("[6] small pairs are certified");
    for &(k, n) in &[(2u32, 5u32), (3, 9), (4, 14), (5, 11), (6, 13), (7, 30), (12, 25)] {
        let res = eval_pair(k, n, true, |_| {});
        r.check(res.certified, &format!("({},{}) not certified", k, n));
        let lo = res.margin_lo.as_ref().map(short).unwrap_or_else(|| "-inf".into());
        println!("    ({},{}): certified={} margin_lo={} at j={} prec={} terms={}", k, n, res.certified, lo, res.margin_at_j, res.max_prec, res.terms);
    }

    // 7. The one-sided skip decisions against fully evaluated sums. At every
    //    section q >= 1 of the nodes below: the one-sided upper bound of
    //    log T(theta_0) must not lie below the interval enclosure; when the
    //    one-sided rule skips the section, the evaluated sum of all its roots
    //    must not exceed tau in absolute value; when the tail rule (one-sided
    //    or interval form) fires, the evaluated sum of all roots of the
    //    sections q..k-1 must not exceed tau. The counts show the rules fired.
    println!("[7] one-sided section bound and tail rule against evaluated sums");
    let (mut fired_sec, mut fired_tail, mut fired_tail_iv, mut cmp_bounds) = (0, 0, 0, 0);
    for &(k, n, step) in &[(12u32, 50u32, 3u32), (20, 300, 23), (30, 600, 41), (40, 90, 7), (64, 140, 11), (10, 600, 37), (24, 1500, 97), (50, 400, 31)] {
        let d = big_d(k, n);
        let mut t = Tables::new(k, n, 128);
        let mut j = 1;
        while j < d {
            let nl = node_logs(&t, j);
            // signed sums of every section (principal pair excluded), then suffix sums
            let mut sec_sum = Vec::new();
            for q in 0..k {
                sec_sum.push(section_sum(&mut t, q, j, &nl));
            }
            let mut suffix = vec![Interval::zero(128); k as usize + 1];
            for q in (0..k as usize).rev() {
                suffix[q] = &suffix[q + 1] + &sec_sum[q];
            }
            let nf = crate::fastcheck::node_fast(&t, &nl);
            for q in 1..k {
                let a0 = t_angle(&mut t, q, 0);
                let sv = sec_vals(&t, q, &nl);
                let (_, lt) = log_t(&t, &sv, &a0);
                // the interval form of the tail rule
                if eval::tail_below_tau(&t, q, &nl, &sv, &a0, &lt).is_some() {
                    fired_tail_iv += 1;
                    r.check(!suffix[q as usize].abs().gt(&t.tau), &format!("({},{}) j={} q={}: interval tail rule fired but the tail is {}", k, n, j, q, short(&suffix[q as usize])));
                }
                let Some(nf) = &nf else { continue };
                let Some(sf) = crate::fastcheck::first_root(&t, q, nf, &a0) else { continue };
                cmp_bounds += 1;
                let lt_lo = lt.endpoints().unwrap().0;
                r.check(!crate::fastcheck::below(&sf.lt_hi, lt_lo), &format!("({},{}) j={} q={}: one-sided bound below the enclosure {}", k, n, j, q, short(&lt)));
                if crate::fastcheck::section_below_tau(&t, q, &sf) {
                    fired_sec += 1;
                    r.check(!sec_sum[q as usize].abs().gt(&t.tau), &format!("({},{}) j={} q={}: section skipped but its sum is {}", k, n, j, q, short(&sec_sum[q as usize])));
                    if crate::fastcheck::tail_below_tau(&t, q, nf, &sf, &a0).is_some() {
                        fired_tail += 1;
                        r.check(!suffix[q as usize].abs().gt(&t.tau), &format!("({},{}) j={} q={}: tail rule fired but the tail is {}", k, n, j, q, short(&suffix[q as usize])));
                    }
                }
            }
            j += step;
        }
    }
    println!("    {} one-sided bounds compared; section rule fired {} times, tail rule {} times (interval form {})", cmp_bounds, fired_sec, fired_tail, fired_tail_iv);
    r.check(fired_sec > 100 && fired_tail > 20 && fired_tail_iv > 20, "the rules under test hardly fired");

    check_skip_events(&mut r);
    check_node_coverage(&mut r);
    check_directed_rounding(&mut r);
    check_undefined_node(&mut r);

    println!("selftest: {} checks passed, {} failed, {:.1} s", r.passed, r.failed, t0.elapsed().as_secs_f64());
    r.failed == 0
}

// ---------------------------------------------------------------------------
// 8. Every skip decision, recomputed independently.
// ---------------------------------------------------------------------------

/// Precision of the independent recomputation.
const IP: u32 = 256;

/// Independent magnitudes of one pair, for check 8. Shares no code with
/// eval.rs or fastcheck.rs, only ivl: x_j as an integer power of r_j (with
/// ivl's interval sin), rho as a real power of x_j, |1 - v|^2 as
/// 1 - 2 rho cos(theta) + rho^2 with ivl's interval cos, C(n,q) from
/// factorials, ref_j as an integer power.
struct Indep {
    k: u32,
    n: u32,
    log_c: Vec<Interval>,
    cos_th: Vec<Vec<Interval>>,
    sin_pil: Vec<Interval>,
    cos_pil: Vec<Interval>,
    pi: Interval,
}

struct IndepNode {
    log_x: Interval,
    log_ref: Interval,
    x_lt1: bool,
    x_gt1: bool,
    rho: Vec<Interval>,
    /// log T(theta_h) of section q, h = 0..=(l-1)/2
    log_t: Vec<Vec<Interval>>,
}

fn int(v: i64) -> Interval {
    Interval::from_i64(v, IP)
}

impl Indep {
    fn new(k: u32, n: u32) -> Indep {
        let pi = Interval::pi(IP);
        let fac_n = Interval::factorial(u64::from(n), IP);
        let mut log_c = Vec::new();
        let mut cos_th = Vec::new();
        let mut sin_pil = Vec::new();
        let mut cos_pil = Vec::new();
        for q in 0..k {
            let l = k - q;
            let c = &fac_n / &(&Interval::factorial(u64::from(q), IP) * &Interval::factorial(u64::from(n - q), IP));
            log_c.push(c.log());
            let mut row = Vec::new();
            for h in 0..=((l - 1) / 2) {
                row.push((&pi * &Interval::from_ratio(i64::from(2 * h + 1), i64::from(l), IP)).cos());
            }
            cos_th.push(row);
            let a = &pi / &int(i64::from(l));
            sin_pil.push(a.sin());
            cos_pil.push(a.cos());
        }
        Indep { k, n, log_c, cos_th, sin_pil, cos_pil, pi }
    }

    fn node(&self, j: u32) -> IndepNode {
        let (k, n) = (self.k, self.n);
        let one = int(1);
        let a = &self.pi * &Interval::from_ratio(i64::from(j), i64::from(n), IP);
        let b = &self.pi / &int(i64::from(k));
        let ab = &a + &b;
        let sab = ab.sin();
        let r = &a.sin() / &sab;
        let x = r.powi(i64::from(k));
        let log_x = x.log();
        let log_ref = (&Interval::from_ratio(2, i64::from(k), IP) * &(&sab / &b.sin()).powi(i64::from(n))).log();
        let n_half = Interval::from_ratio(i64::from(n), 2, IP);
        let mut rho_v = Vec::new();
        let mut log_t = Vec::new();
        for q in 0..k {
            let l = k - q;
            let rho = x.powr(&Interval::from_ratio(1, i64::from(l), IP));
            let lr = rho.log();
            let base = &(&(&self.log_c[q as usize] - &int(i64::from(l)).log()) + &(&int(i64::from(q)) * &lr)) - &log_ref;
            let mut row = Vec::new();
            for c in &self.cos_th[q as usize] {
                let mod2 = &(&one - &(&(&rho + &rho) * c)) + &rho.sqr();
                row.push(&base - &(&n_half * &mod2.log()));
            }
            log_t.push(row);
            rho_v.push(rho);
        }
        IndepNode { x_lt1: x.lt(&one), x_gt1: x.gt(&one), log_x, log_ref, rho: rho_v, log_t }
    }

    /// psi(q') of SOUNDNESS.md section 4 (Rule B).
    fn psi(&self, nd: &IndepNode, q: u32, x_lt1: bool) -> Interval {
        let l = i64::from(self.k - q);
        if x_lt1 {
            &self.log_c[q as usize] + &(&Interval::from_ratio(i64::from(q), l, IP) * &nd.log_x)
        } else {
            &self.log_c[q as usize] - &(&Interval::from_ratio(i64::from(self.n - q), l, IP) * &nd.log_x)
        }
    }
}

/// Sum of the moduli of the roots h0..=l-1-h0 of section q (each conjugate
/// pair counts twice, the real root once).
fn moduli(nd: &IndepNode, k: u32, q: u32, h0: u32) -> Interval {
    let l = k - q;
    let mut s = int(0);
    for h in h0..=((l - 1) / 2) {
        let v = nd.log_t[q as usize][h as usize].exp();
        s = if 2 * h + 1 == l { &s + &v } else { &(&s + &v) + &v };
    }
    s
}

#[derive(Default)]
struct EventCounts {
    section_fast: u32,
    stop_h0: u32,
    stop_mid: u32,
    tail_fast_c: u32,
    tail_fast_cp: u32,
    tail_iv_c: u32,
    tail_iv_cp: u32,
    nodes: u32,
}

/// The recorded bound must be a valid bound of the independently computed
/// quantity `truth`: an interval must meet it; a one-sided upper bound must
/// not lie below it.
fn bound_consistent(b: &Bound, truth: &Interval) -> bool {
    match b {
        Bound::Iv(b) => overlap(b, truth),
        Bound::Up(u) => match truth.endpoints() {
            Some((lo, _)) => !fastcheck::below(u, lo),
            None => false,
        },
    }
}

/// The recorded bound is proved below log tau (the comparison the program made).
fn bound_below_log_tau(t: &Tables, b: &Bound) -> bool {
    match b {
        Bound::Iv(b) => b.lt(&t.log_tau),
        Bound::Up(u) => fastcheck::below_log_tau(t, u),
    }
}

#[allow(clippy::too_many_arguments)]
fn check_node_events(r: &mut Report, ind: &Indep, nd: &IndepNode, t: &Tables, j: u32, events: &[SkipEvent], skips: u64, c: &mut EventCounts) {
    let (k, n) = (ind.k, ind.n);
    let tag = |q: u32, h0: u32| format!("({},{}) j={} q={} h0={}", k, n, j, q, h0);
    // tau as the radius adds it, as an exact point at IP bits, and its log
    let tau = &t.tau + &int(0);
    let log_tau = tau.log();
    let mut rule_a = 0u64;
    let mut sections_seen = std::collections::HashSet::new();
    for (i, ev) in events.iter().enumerate() {
        let (q, h0) = (ev.q, ev.h0);
        let l = k - q;
        match ev.kind {
            SkipKind::SectionFast | SkipKind::StopInterval => {
                rule_a += 1;
                r.check(sections_seen.insert(q), &format!("{}: two Rule A skips in one section", tag(q, h0)));
                r.check(2 * h0 < l, &format!("{}: h0 outside the section", tag(q, h0)));
                if q == 0 {
                    r.check(h0 >= 1, &format!("{}: the principal pair was skipped", tag(q, h0)));
                }
                if ev.kind == SkipKind::SectionFast {
                    r.check(q >= 1 && h0 == 0, &format!("{}: one-sided section rule outside q >= 1, h0 = 0", tag(q, h0)));
                    c.section_fast += 1;
                } else if h0 == 0 {
                    c.stop_h0 += 1;
                } else {
                    c.stop_mid += 1;
                }
                // the roots not evaluated: indices h0..=l-1-h0
                let left = (0..l).filter(|&h| h >= h0 && h + h0 < l).count() as u32;
                r.check(ev.count == left, &format!("{}: bound uses {} roots, {} are left", tag(q, h0), ev.count, left));
                let truth = &int(i64::from(left)).log() + &nd.log_t[q as usize][h0 as usize];
                r.check(bound_consistent(&ev.log_bound, &truth), &format!("{}: the bound compared with log tau is not a bound of log((l-2h0) T): {}", tag(q, h0), short(&truth)));
                r.check(bound_below_log_tau(t, &ev.log_bound), &format!("{}: recorded bound not below log tau", tag(q, h0)));
                r.check(truth.lt(&log_tau), &format!("{}: (l-2h0) T(theta_h0) = exp({}) is not below tau", tag(q, h0), short(&truth)));
                let m = moduli(nd, k, q, h0);
                r.check(!m.gt(&tau), &format!("{}: the skipped roots total {} > tau", tag(q, h0), short(&m)));
            }
            SkipKind::Tail { fast, branch } => {
                match (fast, branch) {
                    (true, TailBranch::C) => c.tail_fast_c += 1,
                    (true, TailBranch::CPrime) => c.tail_fast_cp += 1,
                    (false, TailBranch::C) => c.tail_iv_c += 1,
                    (false, TailBranch::CPrime) => c.tail_iv_cp += 1,
                }
                let prev_ok = i > 0 && {
                    let p = &events[i - 1];
                    p.q == q && p.h0 == 0 && p.kind == if fast { SkipKind::SectionFast } else { SkipKind::StopInterval }
                };
                r.check(prev_ok, &format!("{}: tail rule without a Rule A skip of the whole section", tag(q, h0)));
                r.check(i + 1 == events.len(), &format!("{}: decisions after the tail rule", tag(q, h0)));
                r.check(q >= 1 && q + 2 <= k && ev.count == k - q, &format!("{}: tail rule outside 1 <= q <= k-2", tag(q, h0)));
                let side_ok = if ev.x_lt1 { nd.x_lt1 } else { nd.x_gt1 };
                r.check(side_ok, &format!("{}: tail rule used x {} 1, not proved independently", tag(q, h0), if ev.x_lt1 { "<" } else { ">" }));
                let (q64, l64, k64, n64) = (i64::from(q), i64::from(l), i64::from(k), i64::from(n));
                let log_ratio = Interval::from_ratio(n64 - q64, q64 + 1, IP).log();
                let delta = if ev.x_lt1 {
                    &log_ratio + &(&nd.log_x * &Interval::from_ratio(k64, l64 * (l64 - 1), IP))
                } else {
                    &log_ratio - &(&nd.log_x * &Interval::from_ratio(n64 - k64, l64 * (l64 - 1), IP))
                };
                r.check(delta.lt(&int(0)), &format!("{}: delta = {} is not proved negative", tag(q, h0), short(&delta)));
                match &ev.delta {
                    Some(d) => {
                        let below0 = match d {
                            Bound::Iv(d) => d.lt(&int(0)),
                            Bound::Up(u) => fastcheck::below(u, int(0).endpoints().unwrap().0),
                        };
                        r.check(bound_consistent(d, &delta) && below0, &format!("{}: the program's delta is not a bound of delta {}", tag(q, h0), short(&delta)));
                    }
                    None => r.check(false, &format!("{}: tail rule without delta", tag(q, h0))),
                }
                let psi_q = ind.psi(nd, q, ev.x_lt1);
                for qq in q + 1..k {
                    let p2 = ind.psi(nd, qq, ev.x_lt1);
                    r.check(!p2.gt(&psi_q), &format!("{}: psi({}) = {} > psi(q) = {}", tag(q, h0), qq, short(&p2), short(&psi_q)));
                }
                let truth = match branch {
                    TailBranch::C => {
                        let cond = if ev.x_lt1 { nd.rho[q as usize].lt(&ind.cos_pil[q as usize]) } else { (&nd.rho[q as usize] * &ind.cos_pil[q as usize]).gt(&int(1)) };
                        r.check(cond, &format!("{}: condition (c) of Theorem B not proved independently", tag(q, h0)));
                        &int((k64 - q64) * l64).log() + &nd.log_t[q as usize][0]
                    }
                    TailBranch::CPrime => {
                        &(&(&int(k64 - q64).log() + &psi_q) - &(&int(n64) * &ind.sin_pil[q as usize].log())) - &nd.log_ref
                    }
                };
                r.check(bound_consistent(&ev.log_bound, &truth), &format!("{}: the tail bound compared with log tau is not a bound of log U = {}", tag(q, h0), short(&truth)));
                r.check(bound_below_log_tau(t, &ev.log_bound), &format!("{}: recorded tail bound not below log tau", tag(q, h0)));
                r.check(truth.lt(&log_tau), &format!("{}: U = exp({}) is not below tau", tag(q, h0), short(&truth)));
                let mut total = int(0);
                for qq in q..k {
                    total = &total + &moduli(nd, k, qq, 0);
                }
                r.check(!total.gt(&tau), &format!("{}: the roots of the sections q..k-1 total {} > tau", tag(q, h0), short(&total)));
            }
        }
    }
    r.check(rule_a == skips, &format!("({},{}) j={}: {} skips counted in the radius, {} Rule A decisions", k, n, j, skips, rule_a));
}

fn check_skip_events(r: &mut Report) {
    println!("[8] every skip decision against an independent recomputation (256 bits)");
    let mut c = EventCounts::default();
    let t_start = std::time::Instant::now();
    let pairs: &[(u32, u32, u32)] = &[
        (12, 50, 3),
        (20, 300, 23),
        (30, 600, 41),
        (40, 90, 7),
        (64, 140, 11),
        (10, 600, 37),
        (24, 1500, 97),
        (50, 400, 31),
        (100, 214, 13),
        (128, 300, 23),
        (90, 2000, 151),
    ];
    for &(k, n, step) in pairs {
        let d = big_d(k, n);
        let mut t = Tables::new(k, n, eval::START_PREC);
        // tau: the exact power of two of SOUNDNESS.md section 3, and log tau
        let e = i64::from(eval::START_PREC - eval::TAU_SLACK_BITS + (32 - (k - 1).leading_zeros()) + 2);
        let tau_def = Interval::from_i64(2, IP).powi(-e);
        r.check(t.tau.encloses(&tau_def) && tau_def.encloses(&t.tau), &format!("({},{}): tau is not 2^-{}", k, n, e));
        r.check(overlap(&t.log_tau, &tau_def.log()), &format!("({},{}): log tau does not meet log(2^-{})", k, n, e));
        let ind = Indep::new(k, n);
        let mut j = 1;
        while j < d {
            let nd = ind.node(j);
            let mut enclosures = Vec::new();
            for opts in [Opts::PRODUCTION, Opts { skip: true, tail_rule: true, fast: false }] {
                let mut events = Vec::new();
                let (ev, _) = eval_node_opts(&mut t, j, opts, Some(&mut events));
                check_node_events(r, &ind, &nd, &t, j, &events, ev.skips, &mut c);
                enclosures.push(ev.m);
                c.nodes += 1;
            }
            r.check(overlap(&enclosures[0], &enclosures[1]), &format!("({},{}) j={}: one-sided and interval skip decisions give disjoint enclosures", k, n, j));
            j += step;
        }
    }
    println!(
        "    {} node evaluations; Rule A: one-sided {}, interval at h0 = 0 {}, interval at h0 > 0 {}; tail rule: one-sided (c) {} (c') {}, interval (c) {} (c') {}; {:.1} s",
        c.nodes,
        c.section_fast,
        c.stop_h0,
        c.stop_mid,
        c.tail_fast_c,
        c.tail_fast_cp,
        c.tail_iv_c,
        c.tail_iv_cp,
        t_start.elapsed().as_secs_f64()
    );
    // The check must not become empty: every kind of decision must occur.
    r.check(
        c.section_fast >= 500 && c.stop_h0 >= 500 && c.stop_mid >= 50 && c.tail_fast_c + c.tail_fast_cp >= 50 && c.tail_iv_c + c.tail_iv_cp >= 50 && c.tail_fast_c.min(c.tail_iv_c) >= 1 && c.tail_fast_cp.min(c.tail_iv_cp) >= 1,
        "check 8: some kind of skip decision hardly occurred",
    );
}

// ---------------------------------------------------------------------------
// 9. eval_pair visits every node 1..D-1 once, in order.
// ---------------------------------------------------------------------------

fn check_node_coverage(r: &mut Report) {
    println!("[9] every node j = 1..D-1 is evaluated exactly once");
    let mut total = 0;
    for &(k, n) in &[(2u32, 5u32), (2, 80), (3, 9), (4, 61), (5, 11), (7, 30), (12, 25), (20, 41), (33, 67)] {
        // D = n - ceil(n/k) = floor(n (k-1) / k), computed the second way here
        let d = (n * (k - 1)) / k;
        let mut seen = Vec::new();
        let res = eval_pair(k, n, true, |node| seen.push(node.j));
        r.check(res.d == d, &format!("({},{}): D = {}, expected {}", k, n, res.d, d));
        let want: Vec<u32> = (1..d).collect();
        r.check(seen == want, &format!("({},{}): nodes visited {:?}, expected 1..{}", k, n, seen, d - 1));
        r.check(res.margin_at_j >= 1 && res.margin_at_j < d, &format!("({},{}): margin_at_j = {}", k, n, res.margin_at_j));
        total += seen.len();
    }
    println!("    {} nodes", total);
}

// ---------------------------------------------------------------------------
// 10. Directed rounding of the interval operations the program uses.
// ---------------------------------------------------------------------------

/// At precision p and 4p, on the same p-bit point(s), the p-bit result must
/// contain the 4p-bit result. A lower end rounded up (or an upper end rounded
/// down) breaks this whenever the result is not exactly representable.
fn check_directed_rounding(r: &mut Report) {
    println!("[10] directed rounding of the interval operations (p-bit result contains the 4p-bit one)");
    let xs = ["1e-30", "0.1", "0.7", "1", "2.5", "3", "10", "123.456", "1e5", "1e300"];
    let mut checks = 0;
    for p in [128u32, 256, 1024] {
        let q = 4 * p;
        let mut pts = Vec::new();
        for s in xs {
            for neg in [false, true] {
                let iv = Interval::from_decimal(s, p).unwrap().lower();
                pts.push(if neg { iv.neg() } else { iv });
            }
        }
        let lift = |x: &Interval| x + &Interval::zero(q);
        let mut test = |r: &mut Report, name: &str, a: Interval, b: Interval| {
            r.check(b.is_finite() && a.encloses(&b), &format!("{} at {} bits: {} does not contain the {}-bit {}", name, p, short(&a), q, short(&b)));
            checks += 1;
        };
        for x in &pts {
            let xq = lift(x);
            let big = Interval::from_i64(100_001, p);
            let moderate = x.lt(&big) && x.gt(&big.neg()); // |x| <= 1e5: exp stays in range
            test(r, "atan", x.atan(), xq.atan());
            test(r, "sin", x.sin(), xq.sin());
            test(r, "cos", x.cos(), xq.cos());
            test(r, "sqr", x.sqr(), xq.sqr());
            test(r, "neg", x.neg(), xq.neg());
            if moderate {
                test(r, "exp", x.exp(), xq.exp());
            }
            if x.gt(&Interval::zero(p)) {
                test(r, "log", x.log(), xq.log());
            }
            for y in pts.iter().step_by(3) {
                let yq = lift(y);
                test(r, "add", x + y, &xq + &yq);
                test(r, "sub", x - y, &xq - &yq);
                test(r, "mul", x * y, &xq * &yq);
                test(r, "div", x / y, &xq / &yq);
            }
        }
        test(r, "pi", Interval::pi(p), Interval::pi(q));
        for (a, b) in [(1i64, 3i64), (2, 7), (-5, 11), (130, 6), (1, 1_000_003)] {
            test(r, "from_ratio", Interval::from_ratio(a, b, p), Interval::from_ratio(a, b, q));
        }
    }
    println!("    {} comparisons", checks);
}

// ---------------------------------------------------------------------------
// 11. An UNDEFINED node enclosure: the pair is refused, nothing panics.
// ---------------------------------------------------------------------------

fn check_undefined_node(r: &mut Report) {
    println!("[11] an UNDEFINED node enclosure gives a refused pair and a valid row");
    let res = eval_pair_with(
        3,
        9,
        |t, j| {
            let mut ev = eval_node(t, j, true);
            if j == 2 {
                ev.m = Interval::undefined(t.prec);
            }
            ev
        },
        |_| {},
    );
    r.check(!res.certified, "(3,9) with an UNDEFINED node: certified");
    r.check(res.margin_lo.is_none(), "(3,9) with an UNDEFINED node: margin_lo is a number");
    r.check(res.margin_at_j == 2, "(3,9) with an UNDEFINED node: margin_at_j is not that node");
    r.check(res.margin_hi.is_some(), "(3,9) with an UNDEFINED node: margin_hi lost");
    r.check(res.max_prec == eval::MAX_PREC_BITS, "(3,9) with an UNDEFINED node: not tried up to 4096 bits");
    let line = output::row(&res);
    r.check(line.starts_with("3,9,6,0,-inf,") && output::check_row(&line, None).is_ok(), &format!("row of an UNDEFINED node: {}", line));
    let res = eval_pair_with(3, 9, |t, j| {
        let mut ev = eval_node(t, j, true);
        ev.m = Interval::undefined(t.prec);
        ev
    }, |_| {});
    let line = output::row(&res);
    r.check(!res.certified && line.contains(",0,-inf,inf,") && output::check_row(&line, None).is_ok(), &format!("row with every node UNDEFINED: {}", line));
    println!("    {}", line);
}

/// The signed sum of all roots of section q at node j (for q = 0 without the
/// principal pair), every root evaluated.
fn section_sum(t: &mut Tables, q: u32, j: u32, nl: &eval::NodeLogs) -> Interval {
    let sv = sec_vals(t, q, nl);
    let l = t.k - q;
    let mut s = Interval::zero(t.prec);
    let h_start = if q == 0 { 1 } else { 0 };
    for h in h_start..(l + 1) / 2 {
        let a = t_angle(t, q, h);
        let (u, lt) = log_t(t, &sv, &a);
        let v = if a.real {
            let v = lt.exp();
            if j % 2 == 1 { v.neg() } else { v }
        } else {
            let v = eval::pair_value(t, &sv, &a, &u, &lt);
            if (q + j) % 2 == 1 { v.neg() } else { v }
        };
        s = &s + &v;
    }
    s
}

/// A copy of the angle data (the selftest needs it next to other borrows).
fn t_angle(t: &mut Tables, q: u32, h: u32) -> eval::Angle {
    let a = t.angle_ref(q, h);
    eval::Angle { c: a.c.clone(), sin_t: a.sin_t.clone(), phase0: a.phase0.clone(), real: a.real, tail: a.tail.clone() }
}
