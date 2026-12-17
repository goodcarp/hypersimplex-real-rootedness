//! The statements of the four certificates, as the reading copy states them
//! (Part E: E.3, E.6, E.10, E.11, E.13, E.15; Part D: D.11). Every band,
//! floor, threshold, range, half and corner is an exact rational here, stated
//! once. The runners (`certs.rs`) take their constants from this table, the
//! cover check takes its domains from it, the closing checks
//! (`closing.rs`) compare what was run with it, and the RESULT line's domain
//! is written from it. `tests/spec.rs` compares the domain words with the
//! copy's statements written out independently in
//! `tests/data/expected_domains.txt`, and `tests/constants.rs` pins every
//! constant below against the copy and the Lean owner.
//!
//! Three constants of the text live inside formulas and are NOT read from
//! here by the arithmetic: the start iota bounds of the covers
//! (`variance.rs`, `gradient.rs`), the exponent floor 65 of k0 and the gate
//! 99/100 (`secant.rs`), and the corner u = 8, k = 65 of the row budget
//! (`budget.rs`). For the first three the closing checks compare what the
//! covers recorded with the constants here (the cover check's domain, the
//! re-check of every accepted slab's enclosure against SEC_GATE, a probe of
//! k0); the budget corner is written into the formula of (E.11.1) and is
//! guarded by `tests/evaluators.rs` (`budget.txt`, computed independently).

use crate::fourier::{self, SkUpper};
use crate::q::Q;

pub struct BudgetSpec {
    pub label: &'static str,
    pub c0: Q,
    pub lambda0: Q,
    pub eps: Q,
    pub pstar: Q,
    pub gate: Q,
}

pub struct VarSpec {
    pub c0: Q,
    pub c1: Q,
    pub vstar: Q,
    /// c is halved when (c1 - c0)/ratio > i1 - i0
    pub ratio: i64,
    /// the iota width limit (a hard failure)
    pub limit: Q,
}

/// iota ranges over [0, VAR_IOTA_MAX] in E.3 (every real v >= 1 and v = infinity).
pub const VAR_IOTA_MAX: (i64, i64) = (1, 1);
/// iota ranges over [0, GRAD_IOTA_MAX] in D.11 (every real v >= 7 and v = infinity).
pub const GRAD_IOTA_MAX: (i64, i64) = (1, 7);

/// Both orientations (forward = false, reversed = true): every cover of a
/// row certificate is run once for each.
pub const HALVES: [bool; 2] = [false, true];

/// E.13: the active indices of the secant covers, j_act = J_ACT.0 ..= J_ACT.1.
pub const J_ACT: (i64, i64) = (3, 7);
/// E.13: the secant gate, (E.12.2) < SEC_GATE on every accepted slab.
pub const SEC_GATE: Q = Q { n: 99, d: 100 };
/// E.13: the exponent floor of k0 = max(K0_FLOOR, lambda0 u_min (1 + u_min/c_max)).
pub const K0_FLOOR: i64 = 65;
/// E.10/E.11: the corner of the row budget, u = BUDGET_U, k = BUDGET_K
/// (written into the formula of `budget.rs`; text only here).
pub const BUDGET_U: i64 = 8;
pub const BUDGET_K: i64 = 65;
/// E.15: the active indices of the threshold-eleven budget (text only: the
/// formula of `budget.rs` sums them).
pub const INF_J_ACT: (i64, i64) = (1, 7);

pub fn var_iota_max() -> Q {
    Q::r(VAR_IOTA_MAX.0, VAR_IOTA_MAX.1)
}

pub fn grad_iota_max() -> Q {
    Q::r(GRAD_IOTA_MAX.0, GRAD_IOTA_MAX.1)
}

/// The words of one orientation, as the transcripts and the part names use them.
pub fn half_name(rev: bool) -> &'static str {
    if rev {
        "reversed"
    } else {
        "forward"
    }
}

pub struct GradSpec {
    pub c0: Q,
    pub c1: Q,
    pub eps: Q,
}

pub struct SecSpec {
    pub label: &'static str,
    /// start cells (c_min, c_max, m); c_min = c_max is a singleton
    pub cells: Vec<(Q, Q, i64)>,
    pub lambda0: Q,
    pub pstar: Q,
}

/// A negative control of the author's program (not a certificate).
pub enum Control {
    /// fivecount6.py line 56: the row budget at lambda0 = 3 must exceed 1.
    BudgetAtThree,
    /// variance6.py line 87: the E.3 lower bound at c = 3, v = 1, forward,
    /// must be certainly below 2/3.
    VarianceAtThree,
}

pub struct RowCert {
    pub name: &'static str,
    pub cmd: &'static str,
    pub transcript: &'static str,
    pub row_words: &'static str,
    pub c_lo: Q,
    pub c_hi: Q,
    pub fourier: fourier::Row,
    pub budget: BudgetSpec,
    pub var: VarSpec,
    pub grad: GradSpec,
    pub sec: SecSpec,
    pub control: Option<Control>,
}

pub fn five() -> RowCert {
    RowCert {
        name: "count-five-5",
        cmd: "five",
        transcript: "count-five-5.txt",
        row_words: "row two",
        c_lo: Q::int(4),
        c_hi: Q::r(11, 2),
        fourier: fourier::Row {
            name: "row [4, 11/2]",
            vstar: Q::dec("0.54"),
            n_fl: 260,
            z_fl: Q::int(65).mul(Q::dec("0.54")),
            smax_h: 260,
            floor: Q::dec("0.37"),
            pstar: Q::dec("1.57"),
            sk: SkUpper::Beta(Q::r(2, 11)),
        },
        budget: BudgetSpec {
            label: "large(4, 5, .165)",
            c0: Q::int(4),
            lambda0: Q::int(5),
            eps: Q::dec("0.165"),
            pstar: Q::dec("1.57"),
            gate: Q::dec("0.852"),
        },
        var: VarSpec { c0: Q::int(4), c1: Q::r(11, 2), vstar: Q::dec("0.54"), ratio: 2, limit: Q::r(1, 8192) },
        grad: GradSpec { c0: Q::int(4), c1: Q::r(11, 2), eps: Q::dec("0.165") },
        sec: SecSpec {
            label: "row two",
            cells: vec![(Q::int(4), Q::int(4), 4), (Q::int(4), Q::int(5), 5), (Q::int(5), Q::r(11, 2), 6)],
            lambda0: Q::int(5),
            pstar: Q::dec("1.57"),
        },
        control: Some(Control::BudgetAtThree),
    }
}

pub fn extension() -> RowCert {
    RowCert {
        name: "count-extension-5",
        cmd: "extension",
        transcript: "count-extension-5.txt",
        row_words: "row three",
        c_lo: Q::r(11, 2),
        c_hi: Q::int(6),
        fourier: fourier::Row {
            name: "row [11/2, 6]",
            vstar: Q::r(2, 3),
            n_fl: 357,
            z_fl: Q::r(130, 3),
            smax_h: 300,
            floor: Q::dec("0.387"),
            pstar: Q::dec("1.4"),
            sk: SkUpper::Beta(Q::r(1, 9)),
        },
        budget: BudgetSpec {
            label: "larger(5.5, .115)",
            c0: Q::r(11, 2),
            lambda0: Q::int(4),
            eps: Q::dec("0.115"),
            pstar: Q::dec("1.4"),
            gate: Q::dec("0.866"),
        },
        var: VarSpec { c0: Q::r(11, 2), c1: Q::int(6), vstar: Q::r(2, 3), ratio: 3, limit: Q::r(1, 65536) },
        grad: GradSpec { c0: Q::r(11, 2), c1: Q::int(6), eps: Q::dec("0.115") },
        sec: SecSpec { label: "row three", cells: vec![(Q::r(11, 2), Q::int(6), 6)], lambda0: Q::int(4), pstar: Q::dec("1.4") },
        control: None,
    }
}

pub fn four() -> RowCert {
    RowCert {
        name: "count-four-5",
        cmd: "four",
        transcript: "count-four-5.txt",
        row_words: "row four",
        c_lo: Q::int(6),
        c_hi: Q::int(9),
        fourier: fourier::Row {
            name: "row [6, 9]",
            vstar: Q::r(2, 3),
            n_fl: 390,
            z_fl: Q::r(130, 3),
            smax_h: 300,
            floor: Q::dec("0.388"),
            pstar: Q::dec("1.4"),
            sk: SkUpper::Beta(Q::r(1, 9)),
        },
        budget: BudgetSpec {
            label: "larger(6, .095)",
            c0: Q::int(6),
            lambda0: Q::int(4),
            eps: Q::dec("0.095"),
            pstar: Q::dec("1.4"),
            gate: Q::dec("0.778"),
        },
        var: VarSpec { c0: Q::int(6), c1: Q::int(9), vstar: Q::r(2, 3), ratio: 3, limit: Q::r(1, 65536) },
        grad: GradSpec { c0: Q::int(6), c1: Q::int(9), eps: Q::dec("0.095") },
        sec: SecSpec {
            label: "row four",
            cells: vec![(Q::int(6), Q::int(6), 6), (Q::int(6), Q::int(7), 7), (Q::int(7), Q::int(8), 8), (Q::int(8), Q::int(9), 9)],
            lambda0: Q::int(4),
            pstar: Q::dec("1.4"),
        },
        control: Some(Control::VarianceAtThree),
    }
}

/// The certificate c >= 22, k >= 129 (E.6 at n_fl = 2838 and E.15).
pub struct InfiniteCert {
    pub name: &'static str,
    pub fourier: fourier::Row,
    pub lambda: Q,
    pub c: Q,
    pub k: Q,
    pub eps: Q,
    pub trig_gate: Q,
    pub total_gate: Q,
}

pub fn infinite() -> InfiniteCert {
    InfiniteCert {
        name: "count-infinite-5",
        fourier: fourier::Row {
            name: "row c >= 22, k >= 129",
            vstar: Q::r(3, 4),
            n_fl: 2838,
            z_fl: Q::int(129).mul(Q::r(3, 4)),
            smax_h: 300,
            floor: Q::dec("0.39"),
            pstar: Q::dec("1.4"),
            sk: SkUpper::RowSix,
        },
        lambda: Q::int(11),
        c: Q::int(22),
        k: Q::int(129),
        eps: Q::r(105, 1000),
        trig_gate: Q::r(5, 1000),
        total_gate: Q::dec("0.921"),
    }
}

/// The parts of a row certificate, in the order it runs them: each must
/// run exactly once, and each cover must be recorded in the least, before
/// the certificate may close (`closing.rs`).
pub fn row_parts(r: &RowCert) -> Vec<String> {
    let mut v = vec!["E.6".to_string(), "E.10/E.11".to_string()];
    for kind in ["E.3", "D.11", "E.13"] {
        for rev in HALVES {
            v.push(format!("{} {}", kind, half_name(rev)));
        }
    }
    if r.control.is_some() {
        v.push("control".to_string());
    }
    v
}

/// The covers among the parts (each a name of `row_parts`).
pub fn row_covers() -> Vec<String> {
    let mut v = Vec::new();
    for kind in ["E.3", "D.11", "E.13"] {
        for rev in HALVES {
            v.push(format!("{} {}", kind, half_name(rev)));
        }
    }
    v
}

/// The parts of the certificate c >= 22, k >= 129.
pub fn infinite_parts() -> Vec<String> {
    vec!["E.6".to_string(), "E.15".to_string()]
}

/// The names of the four certificates, in the order `all` runs them.
pub const ORDER: [&str; 4] = ["count-five-5", "count-four-5", "count-extension-5", "count-infinite-5"];

fn sk_words(f: &fourier::Row) -> String {
    match &f.sk {
        SkUpper::Beta(b) => format!(
            "(sk/sqrt n)_upper = sqrt(9 + 1/(b(1 + b)))/(v_* sqrt(n_fl)) with b = {}",
            b
        ),
        SkUpper::RowSix => "(sk/sqrt n)_upper = sqrt((9/22 + 1)/129)/v_*".to_string(),
    }
}

fn fourier_words(f: &fourier::Row) -> String {
    format!(
        "E.6 Fourier mass at n_fl = {}, z_fl = {}, s_max = {}, v_* = {}, {}: s^2/(2 n_fl) < 1 and ph(s) < pi/2 at s = i/100 for i = 1..{}, z_fl (n_fl - 1) d_* > n_fl, low > {}, 0.425/(low sqrt v_*) < {}",
        f.n_fl,
        f.z_fl,
        Q::r(f.smax_h, 100),
        f.vstar,
        sk_words(f),
        f.smax_h,
        f.floor,
        f.pstar
    )
}

/// The statement of a row certificate in words, every number exact.
pub fn row_domain(r: &RowCert) -> String {
    let b = &r.budget;
    let cells: Vec<String> = r
        .sec
        .cells
        .iter()
        .map(|(a, bb, m)| if a == bb { format!("{{{}}} m = {}", a, m) } else { format!("[{}, {}] m = {}", a, bb, m) })
        .collect();
    let vi = var_iota_max();
    let gi = grad_iota_max();
    format!(
        "ratio band {} <= c <= {} ({}), both orientations; {}; E.10/E.11 budget at the corner u = {}, c0 = {}, lambda0 = {}, k = {}, eps_row = {}, sharp trig, p_* = {}: pi(1/(c0 lambda0) + 1/{}) < 1, U_c > 0, V_c > 0, r_+ < 1, r_- < 1, 7 V_c - 1/(2 lambda0) > 0, lambda0 V_c - 1/8 - 1/(8 + c0) > 0, budget < {} (the program evaluates this one corner; that it is the adverse corner of the row is the copy's argument, E.9 to E.11, which the program does not check); E.3 Var/V > {} on c in [{}, {}] x iota in [0, {}] (every real v >= {} and v = infinity); D.11 R(32) < 0 and |Delta| < {} on c in [{}, {}] x iota in [0, {}] (every real v >= {} and v = infinity); E.13 U_sec > 0, V_sec > 0, k0 Z_sec > 1, r_sec < 1 and (E.12.2) < {} for j_act = {}..{} at k = k0 = max({}, lambda0 u_min (1 + u_min/c_max)), lambda0 = {}, p_* = {}, on {} (the program evaluates at k = k0 only; every k >= k0 follows from the copy's monotonicity in k, E.13, which the program does not check)",
        r.c_lo,
        r.c_hi,
        r.row_words,
        fourier_words(&r.fourier),
        BUDGET_U,
        b.c0,
        b.lambda0,
        BUDGET_K,
        b.eps,
        b.pstar,
        BUDGET_K,
        b.gate,
        r.var.vstar,
        r.var.c0,
        r.var.c1,
        vi,
        Q::int(1).div(vi),
        r.grad.eps,
        r.grad.c0,
        r.grad.c1,
        gi,
        Q::int(1).div(gi),
        SEC_GATE,
        J_ACT.0,
        J_ACT.1,
        K0_FLOOR,
        r.sec.lambda0,
        r.sec.pstar,
        cells.join(", ")
    )
}

/// The statement of the certificate c >= 22, k >= 129 in words.
pub fn infinite_domain(s: &InfiniteCert) -> String {
    format!(
        "corner c >= {} and k >= {}, active indices j_act = {}..{} (the program evaluates only the corner c = {}, k = {}, lambda = {}; the region c >= {}, k >= {} rests on the copy's monotonicity, E.15 and C.1 row (d), which the program does not check); {} (this E.6 line also serves C.1 row (e), j_act >= 8, a use the program does not check); E.15 at the corner lambda = {}, c = {}, k = {}, eps = {}, gamma = (1 - 2/c)^2/2: trig = 5/(2 lambda)(2/(c lambda) + 1/k) < {}, pi(1/(c lambda) + 1/k) < 1, {} < k/(8(1 + 8/c)) < {}, gamma (2/3 24/25)^2 - eps > 0, upper gap > 0, lower gap > 0, r_+ < 1, r_- < 1, 90 + 90^2/(11 c) < {}, (gamma - eps)/2 - 2/90 > 0, total < {}",
        s.c,
        s.k,
        INF_J_ACT.0,
        INF_J_ACT.1,
        s.c,
        s.k,
        s.lambda,
        s.c,
        s.k,
        fourier_words(&s.fourier),
        s.lambda,
        s.c,
        s.k,
        s.eps,
        s.trig_gate,
        s.lambda,
        s.lambda.add(Q::int(1)),
        s.k,
        s.total_gate
    )
}

/// The domain words of the named certificate (None: unknown name).
pub fn domain_of(name: &str) -> Option<String> {
    match name {
        "count-five-5" => Some(row_domain(&five())),
        "count-four-5" => Some(row_domain(&four())),
        "count-extension-5" => Some(row_domain(&extension())),
        "count-infinite-5" => Some(infinite_domain(&infinite())),
        _ => None,
    }
}
