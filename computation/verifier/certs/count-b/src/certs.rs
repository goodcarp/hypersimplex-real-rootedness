//! The four certificates: each runner prints its transcript on stdout and
//! returns a summary for the RESULT line, or Err with the reason of the
//! refusal. A line reporting a check is printed only after that check
//! passed. Each cover is followed by its cover check (`tiling.rs`), printed
//! and required before the certificate's closing line. Before the
//! closing line the closing checks of `closing.rs` run: the statement, every
//! part exactly once, every cover in the least, every accepted cell's
//! recorded enclosure against the stated threshold, the k0 probe.

use crate::budget;
use crate::closing;
use crate::cover::{CoverOut, Leaf};
use crate::fns::ivs;
use crate::fourier;
use crate::gates::{Gates, DIG};
use crate::gradient::{self, GCell};
use crate::limits;
use crate::q::Q;
use crate::secant::{self, SCell};
use crate::spec::{self, BudgetSpec, Control, GradSpec, RowCert, SecSpec, VarSpec};
use crate::tiling::{check_boxes, check_slabs, Box2};
use crate::variance::{self, VCell};
use ivl::Interval;
use std::fmt::Write as _;
use std::time::Instant;

pub struct Opts {
    pub prec: u32,
    pub threads: usize,
    /// a folder for the accepted cells (`<certificate>.cells`), or None
    pub dump: Option<std::path::PathBuf>,
}

pub struct Summary {
    pub cells: u64,
    pub depth: u32,
    pub least: String,
    pub domain: String,
}

/// What the parts of one certificate add up to. `cells` and `depth` are
/// taken from the accepted cells that the cover check verified.
struct Acc {
    cells: u64,
    depth: u32,
    dump: String,
    /// the parts that ran, in order (names of `spec::row_parts`)
    parts: Vec<String>,
    /// accepted cells whose recorded enclosure was re-checked
    rechecked: usize,
}

fn secs(t: Instant) -> String {
    format!("{:.2}s", t.elapsed().as_secs_f64())
}

fn header(cmd: &str, cert: &str, what: &str, o: &Opts) {
    println!("count-b {} (re-establishes {}: {})", cmd, cert, what);
    println!(
        "  program count-b {}, layer ivl (MPFR {}), working precision {} bits, threads {}",
        env!("CARGO_PKG_VERSION"),
        ivl::mpfr_version(),
        o.prec,
        o.threads
    );
}

fn fourier_section(row: &fourier::Row, o: &Opts, g: &mut Gates) -> Result<Interval, String> {
    let t = Instant::now();
    let res = fourier::evaluate(row, o.prec)?;
    println!(
        "[E.6] Fourier mean mass, {}: v_* = {}, n_fl = {}, z_fl = {}, s_max = {}, {} right-endpoint rectangles of width 1/100",
        row.name,
        row.vstar,
        row.n_fl,
        row.z_fl,
        Q::r(row.smax_h, 100),
        res.rectangles
    );
    println!("  (sk/sqrt n)_upper = {}", ivs(&res.sk_up, DIG));
    g.exact_lt("max s^2/(2 n_fl) < 1", res.max_s2_over_2n, Q::int(1))?;
    println!("  max s^2/(2 n_fl) = {} < 1 (exact)", res.max_s2_over_2n);
    let m = g.lt_iv_quiet("ph(s_max) < pi/2", &res.ph_max, &res.half_pi)?;
    println!("  ph(s_max) = {}  < pi/2 = {}   margin >= {}", ivs(&res.ph_max, DIG), ivs(&res.half_pi, 20), m);
    println!("  rect/pi = {}", ivs(&res.rect_over_pi, DIG));
    println!("  tail/pi = {}", ivs(&res.tail_over_pi, DIG));
    println!("  far term = {}", ivs(&res.far, DIG));
    g.gt_quiet("z_fl (n_fl - 1) d_* - n_fl > 0", &res.decrease_test, Q::int(0))?;
    println!("  z_fl (n_fl - 1) d_* - n_fl = {}  > 0", ivs(&res.decrease_test, 20));
    g.gt("low", &res.low, row.floor)?;
    g.lt("prefactor 0.425/(low sqrt v_*)", &res.prefactor, row.pstar)?;
    println!("  precision {} bits, {}", o.prec, secs(t));
    Ok(res.low)
}

fn budget_section(b: &BudgetSpec, o: &Opts, g: &mut Gates) -> Result<(), String> {
    let t = Instant::now();
    let r = budget::row_budget(b.c0, b.lambda0, b.eps, b.pstar, b.gate, o.prec)?;
    println!(
        "[E.10/E.11] row budget {}: corner u = 8, c0 = {}, lambda0 = {}, eps_row = {}, k = 65, sharp trig, p_* = {}",
        b.label, b.c0, b.lambda0, b.eps, b.pstar
    );
    println!("  trig = {}", ivs(&r.trig, DIG));
    g.gt_quiet("U_c > 0", &r.u_c, Q::int(0))?;
    println!("  U_c = {}  > 0", ivs(&r.u_c, DIG));
    g.gt_quiet("V_c > 0", &r.v_c, Q::int(0))?;
    println!("  V_c = {}  > 0", ivs(&r.v_c, DIG));
    g.lt("sine argument pi(1/(c0 lambda0) + 1/65)", &r.sine_arg, Q::int(1))?;
    g.lt("r_+", &r.r_plus, Q::int(1))?;
    g.lt("r_-", &r.r_minus, Q::int(1))?;
    g.gt("test 7 V_c - 1/(2 lambda0)", &r.test1, Q::int(0))?;
    g.gt("test lambda0 V_c - 1/8 - 1/(8 + c0)", &r.test2, Q::int(0))?;
    println!("  upper odd r_+/(1 - r_+^2) = {}", ivs(&r.upper_odd, 20));
    println!("  lower odd bracket = {}", ivs(&r.lower_odd, 20));
    println!("  zero term = {}", ivs(&r.zero, 20));
    g.lt("budget (E.11.1)", &r.total, b.gate)?;
    println!("  precision {} bits, {}", o.prec, secs(t));
    Ok(())
}

fn print_cover<C>(label: &str, st: &CoverOut<C>, t: Instant) {
    println!(
        "  {}: accepted cells {}, cells visited {}, greatest depth {}, least margin >= {}  at {}  ({})",
        label,
        st.leaves.len(),
        st.nodes,
        st.max_depth,
        st.least_margin,
        st.least_cell,
        secs(t)
    );
}

fn orient(rev: bool) -> &'static str {
    if rev {
        "reversed"
    } else {
        "forward "
    }
}

/// Book a cover whose cover check passed: its cells and greatest depth
/// from the verified list, its least cell margin (from the same list) into
/// the margins of the least, its name into the parts that ran.
fn add_cover<C>(acc: &mut Acc, g: &mut Gates, name: &str, leaves: &[Leaf<C>]) -> Result<(), String> {
    let least = crate::gates::least_of(leaves.iter().map(|l| (l.margin.as_str(), name))).ok_or_else(|| format!("{}: no accepted cell", name))?;
    g.cover(name, &least.0)?;
    acc.cells += leaves.len() as u64;
    for l in leaves {
        acc.depth = acc.depth.max(l.depth);
    }
    acc.parts.push(name.to_string());
    Ok(())
}

fn variance_section(v: &VarSpec, o: &Opts, g: &mut Gates, acc: &mut Acc) -> Result<(), String> {
    println!(
        "[E.3] variance floor Var/V > {} on c in [{}, {}] x iota in [0, {}], one start rectangle per orientation; split c if (c1-c0)/{} > i1-i0, else iota (iota width limit {})",
        v.vstar, v.c0, v.c1, spec::var_iota_max(), v.ratio, v.limit
    );
    let dom = Box2 { c0: v.c0, c1: v.c1, i0: Q::int(0), i1: spec::var_iota_max() };
    for rev in spec::HALVES {
        limits::check()?;
        let t = Instant::now();
        let st: CoverOut<VCell> = variance::cover(v.c0, v.c1, v.vstar, v.ratio, v.limit, rev, o.prec, o.threads)?;
        print_cover(orient(rev), &st, t);
        let boxes: Vec<Box2> = st.leaves.iter().map(|l| Box2 { c0: l.cell.0.c0, c1: l.cell.0.c1, i0: l.cell.0.i0, i1: l.cell.0.i1 }).collect();
        let rep = check_boxes(&boxes, &dom).map_err(|e| format!("cover check of E.3 {}: {}", orient(rev).trim(), e))?;
        println!("  cover check (exact rationals), {}: {}", orient(rev), rep);
        acc.rechecked += closing::recheck_variance(&st.leaves, v.vstar).map_err(|e| format!("closing check of E.3 {}: {}", spec::half_name(rev), e))?;
        add_cover(acc, g, &format!("E.3 {}", spec::half_name(rev)), &st.leaves)?;
        for l in &st.leaves {
            let r = l.cell.0;
            let _ = writeln!(acc.dump, "V|{}|{}|{}|{}|{}|{}", r.c0, r.c1, r.i0, r.i1, rev, l.enclosure);
        }
    }
    Ok(())
}

fn gradient_section(gs: &GradSpec, o: &Opts, g: &mut Gates, acc: &mut Acc) -> Result<(), String> {
    println!(
        "[D.11] gradient |Delta| < {} on c in [{}, {}] x iota in [0, {}], one start rectangle per orientation; split c if (c1-c0)/3 > 7 (i1-i0), else iota (iota width limit 1/65536)",
        gs.eps, gs.c0, gs.c1, spec::grad_iota_max()
    );
    let dom = Box2 { c0: gs.c0, c1: gs.c1, i0: Q::int(0), i1: spec::grad_iota_max() };
    for rev in spec::HALVES {
        limits::check()?;
        let t = Instant::now();
        let st: CoverOut<GCell> = gradient::cover(gs.c0, gs.c1, gs.eps, rev, o.prec, o.threads)?;
        print_cover(orient(rev), &st, t);
        let boxes: Vec<Box2> = st.leaves.iter().map(|l| Box2 { c0: l.cell.0.c0, c1: l.cell.0.c1, i0: l.cell.0.i0, i1: l.cell.0.i1 }).collect();
        let rep = check_boxes(&boxes, &dom).map_err(|e| format!("cover check of D.11 {}: {}", orient(rev).trim(), e))?;
        println!("  cover check (exact rationals), {}: {}", orient(rev), rep);
        acc.rechecked += closing::recheck_gradient(&st.leaves, gs.eps).map_err(|e| format!("closing check of D.11 {}: {}", spec::half_name(rev), e))?;
        add_cover(acc, g, &format!("D.11 {}", spec::half_name(rev)), &st.leaves)?;
        for l in &st.leaves {
            let r = l.cell.0;
            let _ = writeln!(acc.dump, "G|{}|{}|{}|{}|{}|{}", r.c0, r.c1, r.i0, r.i1, rev, l.enclosure);
        }
    }
    Ok(())
}

/// The cover check of the secant covers of one orientation: one cover per
/// (start cell of the statement, j_act in the statement's range J_ACT),
/// each closed.
pub fn check_secant_leaves(sec: &SecSpec, leaves: &[(SCell, String)]) -> Result<String, String> {
    let mut parts = Vec::new();
    let mut total = 0usize;
    for (root, (a, b, m)) in sec.cells.iter().enumerate() {
        let mut nslabs = 0usize;
        for j in spec::J_ACT.0..=spec::J_ACT.1 {
            let mine: Vec<(Q, Q)> = leaves.iter().filter(|(s, _)| s.root == root && s.j == j).map(|(s, _)| (s.cl, s.ch)).collect();
            for (s, _) in leaves.iter().filter(|(s, _)| s.root == root && s.j == j) {
                if s.m != *m {
                    return Err(format!("a slab of the cell [{}, {}] has m = {}, not {}", a, b, s.m, m));
                }
            }
            check_slabs(&mine, (*a, *b)).map_err(|e| format!("cell [{}, {}] m = {}, j_act = {}: {}", a, b, m, j, e))?;
            nslabs += mine.len();
        }
        total += nslabs;
        if a == b {
            parts.push(format!("{{{}}} accepted as itself for each j_act", a));
        } else {
            parts.push(format!("[{}, {}]: {} slabs, for each j_act inside the cell, pairwise interior-disjoint, lengths sum to {}", a, b, nslabs, b.sub(*a)));
        }
    }
    // The groups (start cell, j_act) are disjoint, so total counts each
    // slab of the statement once; any other slab is outside the statement.
    if total != leaves.len() {
        return Err(format!("{} accepted slabs belong to no start cell and j_act of the statement", leaves.len() - total));
    }
    let nj = (spec::J_ACT.1 - spec::J_ACT.0 + 1) as usize;
    Ok(format!("{} covers (start cell, j_act = {}..{}), each closed: {}", sec.cells.len() * nj, spec::J_ACT.0, spec::J_ACT.1, parts.join("; ")))
}

fn secant_section(sec: &SecSpec, o: &Opts, g: &mut Gates, acc: &mut Acc) -> Result<(), String> {
    let desc: Vec<String> = sec
        .cells
        .iter()
        .map(|(a, b, m)| if a == b { format!("{{{}}} m={}", a, m) } else { format!("[{}, {}] m={}", a, b, m) })
        .collect();
    println!(
        "[E.13] secants (E.12.2) < {}, {}: lambda0 = {}, p_* = {}, j_act = {}..{}, cells {}; halve c (slab width limit 2^-16); entropy bisection {} steps",
        spec::SEC_GATE,
        sec.label,
        sec.lambda0,
        sec.pstar,
        spec::J_ACT.0,
        spec::J_ACT.1,
        desc.join(", "),
        secant::ENTROPY_STEPS
    );
    for rev in spec::HALVES {
        limits::check()?;
        let t = Instant::now();
        let mut start = Vec::new();
        for (root, (a, b, m)) in sec.cells.iter().enumerate() {
            for j in spec::J_ACT.0..=spec::J_ACT.1 {
                start.push(SCell { cl: *a, ch: *b, m: *m, j, root });
            }
        }
        let row = secant::Row { lambda0: sec.lambda0, pstar: sec.pstar };
        let st: CoverOut<SCell> = secant::cover(start, rev, row, o.prec, o.threads)?;
        print_cover(orient(rev), &st, t);
        let leaves: Vec<(SCell, String)> = st.leaves.iter().map(|l| (l.cell, l.enclosure.clone())).collect();
        let rep = check_secant_leaves(sec, &leaves).map_err(|e| format!("cover check of E.13 {}: {}", orient(rev).trim(), e))?;
        println!("  cover check (exact rationals), {}: {}", orient(rev), rep);
        acc.rechecked += closing::recheck_secant(&st.leaves).map_err(|e| format!("closing check of E.13 {}: {}", spec::half_name(rev), e))?;
        add_cover(acc, g, &format!("E.13 {}", spec::half_name(rev)), &st.leaves)?;
        for (s, e) in &leaves {
            let _ = writeln!(acc.dump, "S|{}|{}|{}|{}|{}|{}", s.cl, s.ch, s.m, s.j, rev, e);
        }
    }
    Ok(())
}

fn control_section(c: &Control, o: &Opts) -> Result<(), String> {
    match c {
        Control::BudgetAtThree => {
            // fivecount6.py line 56 (Part Z, C10): the
            // budget of the row [4, 5.5] recomputed at lambda0 = 3 in place
            // of 5 must exceed 1. The gate 1000 only lets the function
            // return its value.
            let r = budget::row_budget(Q::int(4), Q::int(3), Q::dec("0.165"), Q::dec("1.57"), Q::int(1000), o.prec)?;
            if !r.total.gt(&Interval::one(o.prec)) {
                return Err(format!("control: large(4, 3, .165) > 1 not certified: {}", r.total.to_decimal_string(20)));
            }
            println!(
                "[control] budget (E.11.1) at lambda0 = 3 in place of 5 (fivecount6.py line 56): large(4, 3, 33/200) = {} > 1: curvature three fails the large-index budget (negative control, nothing rests on it)",
                ivs(&r.total, 20)
            );
        }
        Control::VarianceAtThree => {
            // variance6.py line 87 (E.7): the program's own
            // E.3 lower bound at the point c = 3, iota = 1, forward, must be
            // certainly below 2/3.
            let two3 = Q::r(2, 3).iv(o.prec);
            let v = match variance::control_c3_v1(o.prec) {
                Some(v) => v,
                None => return Err("control: E.3 gives no lower bound at c = 3, v = 1 (the lower bracket stayed at 0)".into()),
            };
            if !v.lt(&two3) {
                return Err(format!("control: the E.3 lower bound at c = 3, v = 1 is not certainly < 2/3: {}", v.to_decimal_string(20)));
            }
            println!(
                "[control] E.3 lower bound at the point c = 3, iota = 1 (v = 1), forward = {} < 2/3 (variance6.py line 87; the true ratio there is Var/V = {} exactly): the floor 2/3 is not certified at c = 3 (negative control, nothing rests on it)",
                ivs(&v, 20),
                variance::exact_ratio_c3_v1()
            );
        }
    }
    Ok(())
}

fn write_dump(o: &Opts, name: &str, text: &str) -> Result<(), String> {
    if let Some(dir) = &o.dump {
        std::fs::create_dir_all(dir).map_err(|e| format!("cannot create the dump folder: {}", e))?;
        let p = dir.join(format!("{}.cells", name));
        std::fs::write(&p, text).map_err(|e| format!("cannot write the cell dump: {}", e))?;
    }
    Ok(())
}

fn header_words(name: &str) -> &'static str {
    match name {
        "count-five-5" => "row 4 <= c <= 5.5",
        "count-extension-5" => "row 5.5 <= c <= 6",
        "count-four-5" => "row 6 <= c <= 9",
        _ => "c >= 22, k >= 129",
    }
}

/// One of the three row certificates.
pub fn run_row(r: &RowCert, o: &Opts) -> Result<Summary, String> {
    let t = Instant::now();
    let mut g = Gates::new(o.prec);
    let mut acc = Acc { cells: 0, depth: 0, dump: String::new(), parts: Vec::new(), rechecked: 0 };
    limits::check()?;
    header(r.cmd, r.transcript, header_words(r.name), o);
    fourier_section(&r.fourier, o, &mut g)?;
    acc.parts.push("E.6".into());
    limits::check()?;
    budget_section(&r.budget, o, &mut g)?;
    acc.parts.push("E.10/E.11".into());
    variance_section(&r.var, o, &mut g, &mut acc)?;
    gradient_section(&r.grad, o, &mut g, &mut acc)?;
    secant_section(&r.sec, o, &mut g, &mut acc)?;
    if let Some(c) = &r.control {
        control_section(c, o)?;
        acc.parts.push("control".into());
    }
    limits::check()?;
    // the closing checks (closing.rs)
    let stmt = closing::check_row_statement(r).map_err(|e| format!("closing check of the statement: {}", e))?;
    closing::check_parts(&spec::row_parts(r), &acc.parts).map_err(|e| format!("closing check: {}", e))?;
    closing::check_cover_records(&spec::row_covers(), &g).map_err(|e| format!("closing check: {}", e))?;
    let (np, nb) = closing::probe_k0(&r.sec, o.prec).map_err(|e| format!("closing check of k0: {}", e))?;
    let (lm, ln) = g.least().ok_or("closing check: no margin recorded")?;
    println!(
        "[closing] {}; parts run, each once: {}; every cover's least recorded; {} accepted cells' recorded enclosures re-checked against the stated thresholds; k0 floor {} confirmed on {} probes ({} at the floor); least margin {} ({}), of {} recorded margins",
        stmt,
        acc.parts.join(", "),
        acc.rechecked,
        spec::K0_FLOOR,
        np,
        nb,
        lm,
        ln,
        g.records.len()
    );
    write_dump(o, r.name, &acc.dump)?;
    println!(
        "CERTIFIED {} (row [{}, {}]): every check above passed; total {}",
        r.name,
        r.c_lo,
        r.c_hi,
        secs(t)
    );
    Ok(Summary { cells: acc.cells, depth: acc.depth, least: g.least_margin(), domain: spec::row_domain(r) })
}

/// The certificate c >= 22, k >= 129.
pub fn run_infinite(o: &Opts) -> Result<Summary, String> {
    let s = spec::infinite();
    let t = Instant::now();
    let mut g = Gates::new(o.prec);
    let mut parts: Vec<String> = Vec::new();
    limits::check()?;
    header("infinite", "count-infinite-5.txt", header_words(s.name), o);
    fourier_section(&s.fourier, o, &mut g)?;
    parts.push("E.6".into());
    limits::check()?;
    let t2 = Instant::now();
    let e = budget::eleven_at(s.lambda, s.c, s.k, s.eps, s.trig_gate, s.total_gate, o.prec)?;
    println!(
        "[E.15] threshold-eleven budget, active indices 1 to 7: corner lambda = {}, c = {}, k = {}, eps = {}, gamma = {}",
        s.lambda, s.c, s.k, s.eps, e.gamma
    );
    g.lt("trig 5/(2 lambda)(2/(c lambda) + 1/k)", &e.trig, s.trig_gate)?;
    g.lt("sine argument pi(1/(c lambda) + 1/k)", &e.sine_arg, Q::int(1))?;
    g.exact_lt("lambda < k/(8(1 + 8/c))", s.lambda, e.lam_floor)?;
    g.exact_lt("k/(8(1 + 8/c)) < lambda + 1", e.lam_floor, s.lambda.add(Q::int(1)))?;
    println!("  k/(8(1 + 8/c)) = {} in ({}, {}) (exact)", e.lam_floor, s.lambda, s.lambda.add(Q::int(1)));
    g.gt("decrease test gamma (2/3 24/25)^2 - eps", &e.decrease, Q::int(0))?;
    println!("  upper gap candidates 11[gamma 8/9 30/31 - eps] = {}", ivs(&e.gap_up_a, DIG));
    println!("                       k/(2(1+2/c))[gamma 1/2 23/24 - eps] = {}", ivs(&e.gap_up_b, DIG));
    g.gt("upper gap (the minimum)", &e.gap_up, Q::int(0))?;
    g.gt("lower gap 11(gamma - eps)", &e.gap_lo, Q::int(0))?;
    g.lt("r_+", &e.r_plus, Q::int(1))?;
    g.lt("r_-", &e.r_minus, Q::int(1))?;
    println!("  odd sum 7[...] = {}", ivs(&e.odd, DIG));
    g.exact_lt("90 + 90^2/(11 c) < k", e.upsilon_test, s.k)?;
    println!("  90 + 90^2/(11 c) = {} < {} (exact)", e.upsilon_test, s.k);
    g.gt("rate test (gamma - eps)/2 - 2/90", &e.rate_test, Q::int(0))?;
    println!("  zero term 5 k/sqrt(11) exp(-(gamma - eps) 45) = {}", ivs(&e.zero, DIG));
    g.lt("total", &e.total, s.total_gate)?;
    println!("  precision {} bits, {}", o.prec, secs(t2));
    parts.push("E.15".into());
    // the one corner evaluated: the RESULT line's cells counts it (no cover)
    let corners = [(s.lambda, s.c, s.k)];
    limits::check()?;
    closing::check_parts(&spec::infinite_parts(), &parts).map_err(|e| format!("closing check: {}", e))?;
    let (lm, ln) = g.least().ok_or("closing check: no margin recorded")?;
    println!(
        "[closing] parts run, each once: {}; {} corner evaluated (no cover); least margin {} ({}), of {} recorded margins",
        parts.join(", "),
        corners.len(),
        lm,
        ln,
        g.records.len()
    );
    println!("CERTIFIED {} (c >= {}, k >= {}): every check above passed; total {}", s.name, s.c, s.k, secs(t));
    Ok(Summary { cells: corners.len() as u64, depth: 0, least: g.least_margin(), domain: spec::infinite_domain(&s) })
}

/// Run the named certificate.
pub fn run(name: &str, o: &Opts) -> Result<Summary, String> {
    match name {
        "count-five-5" => run_row(&spec::five(), o),
        "count-four-5" => run_row(&spec::four(), o),
        "count-extension-5" => run_row(&spec::extension(), o),
        "count-infinite-5" => run_infinite(o),
        _ => Err(format!("unknown certificate {}", name)),
    }
}

/// Make a reason fit inside the RESULT line's double quotes, on one line.
pub fn plain_reason(s: &str) -> String {
    s.replace('"', "'").replace(['\n', '\r'], " ")
}

/// The RESULT line of a closed certificate.
pub fn result_closed(name: &str, s: &Summary, prec: u32) -> String {
    format!(
        "RESULT unit=count-b certificate={} status=CLOSED cells={} depth={} least={} prec={} domain=\"{}\"",
        name,
        s.cells,
        s.depth,
        s.least,
        prec,
        plain_reason(&s.domain)
    )
}

/// The RESULT line of a refused certificate.
pub fn result_refused(name: &str, reason: &str) -> String {
    format!("RESULT unit=count-b certificate={} status=REFUSED reason=\"{}\"", name, plain_reason(reason))
}
