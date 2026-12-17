//! THE STATEMENT OF THE DOMAIN: every constant that the certificate's domain
//! names, stated once, here and nowhere else.
//!
//! Three things read this statement:
//! - the construction of the certificate's inputs (`slabs::Thresholds::of_copy`,
//!   `cert::Spec::of_copy`), which take their values from it;
//! - the exact cover check (`slabs::check_cover`) and the closing checks
//!   (`cert::close`), which compare what the run used and recorded with it;
//! - the RESULT line, whose domain text `domain_text()` formats every number
//!   from it.
//!
//! The formulas of slabs.rs, gates.rs and corner.rs keep their own literals
//! (the slab loop's 22*32 and 64*32-1, the gate thresholds, the corner's 22,
//! 65, 12, 73/20, 941/1000, ...). They are not rewritten. Instead, before a
//! CLOSED line, `cert::close` checks that the values the run recorded (the
//! slab range, the ends of the cover, the threshold of every check, the
//! corner's inputs, the gaps) are equal to the ones stated here.
//!
//! Sources of every number: the copy, Part C (C.10, C.15, C.17, C.18) and
//! Part D (D.3 to D.7, the table of MACHINE rows), and the Lean domain of the
//! owner count65 (Ownership.lean, `.count65`: 65 <= k, 22k <= n, 12 <= lambda).
//! tests/suite/domain.rs pins each value, written again from those sources.

use crate::cover::Q;

/// A rational p/q, q > 0.
pub type Ratio = (i64, i64);

/// The ratio interval of the slab certificate: c in [C_LO, C_HI].
pub const C_LO: i64 = 22;
pub const C_HI: i64 = 64;
/// Slabs [i/SLABS_PER_UNIT, (i+1)/SLABS_PER_UNIT].
pub const SLABS_PER_UNIT: i64 = 32;
/// The slab indices i = SLAB_FIRST, ..., SLAB_LAST (704, ..., 2047).
pub const SLAB_FIRST: i64 = C_LO * SLABS_PER_UNIT;
pub const SLAB_LAST: i64 = C_HI * SLABS_PER_UNIT - 1;
/// The number of slabs (1344).
pub const N_SLABS: i64 = (C_HI - C_LO) * SLABS_PER_UNIT;

/// One slab inequality as the statement gives it.
pub struct SlabIneq {
    /// the label of the check, "(S1)" .. "(S10)"
    pub label: &'static str,
    /// the quantity's name in the domain text ("" when the group names none)
    pub phrase: &'static str,
    /// "below", "above" or "<="
    pub word: &'static str,
    /// the threshold p/q (for (S10): subtracted from cbar/4, so 0 means cbar/4)
    pub value: Ratio,
    /// the threshold as the checks print it
    pub text: &'static str,
}

/// (S1)-(S10) of D.6 (C.17 MACHINE).
pub const SLAB_INEQS: [SlabIneq; 10] = [
    SlabIneq { label: "(S1)", phrase: "", word: "below", value: (1, 10), text: "1/10" },
    SlabIneq { label: "(S2)", phrase: "", word: "below", value: (1, 10), text: "1/10" },
    SlabIneq { label: "(S3)", phrase: "", word: "below", value: (1, 10), text: "1/10" },
    SlabIneq { label: "(S4)", phrase: "", word: "below", value: (1, 10), text: "1/10" },
    SlabIneq { label: "(S5)", phrase: "", word: "below", value: (1, 10), text: "1/10" },
    SlabIneq { label: "(S6)", phrase: "(c-1)/(c+1) ", word: "above", value: (3, 4), text: "3/4" },
    SlabIneq { label: "(S7)", phrase: "", word: "below", value: (1, 4), text: "1/4" },
    SlabIneq { label: "(S8)", phrase: "", word: "below", value: (1, 4), text: "1/4" },
    SlabIneq { label: "(S9)", phrase: "", word: "below", value: (1, 4), text: "1/4" },
    SlabIneq { label: "(S10)", phrase: "log(c-1) ", word: "<=", value: (0, 1), text: "cbar/4" },
];

/// The gates of the continuation (D.6 MACHINE): at the single point c = GATE_C,
/// with d = GATE_D.
pub const GATE_C: i64 = 64;
pub const GATE_D: Ratio = (968, 1000);
/// The number of gates, and every conjunct, in order.
pub const N_GATES: usize = 7;
pub const GATE_LABELS: [&str; 16] = [
    "gate 1a", "gate 1b", "gate 1c", "gate 2a", "gate 2b", "gate 3a", "gate 3b", "gate 4", "gate 5a", "gate 5b",
    "gate 6a", "gate 6b", "gate 6c", "gate 7a", "gate 7b", "gate 7c",
];

/// The threshold-12 corner (C.18, D.3-D.5): (lambda, c, k, u0).
pub const CORNER_LAMBDA: i64 = 12;
pub const CORNER_C: i64 = 22;
pub const CORNER_K: i64 = 65;
pub const CORNER_U0: Ratio = (89, 20);
pub const CORNER_EPS: Ratio = (21, 200);
/// trig < eps - TRIG_GAP (line 42).
pub const TRIG_GAP: Ratio = (1, 10);
/// The gaps: upper (up and small) above UPPER_GAP, lower above LOWER_GAP.
pub const UPPER_GAP: Ratio = (13, 5);
pub const LOWER_GAP: Ratio = (73, 20);
/// The budgets: tails below TAILS_BOUND, total = tails + zero below TOTAL_BOUND.
pub const TAILS_BOUND: Ratio = (941, 1000);
pub const TOTAL_BOUND: Ratio = (967, 1000);
/// C.15: the squared constants below 49 and 25.
pub const C15_SEVEN_SQ: i64 = 49;
pub const C15_FIVE_SQ: i64 = 25;
/// The negative control (D.4): the gap CONTROL_GAP, the bound CONTROL_BOUND.
pub const CONTROL_GAP: Ratio = (3, 2);
pub const CONTROL_BOUND: i64 = 1;
pub const CONTROL_LABEL: &str = "line 68";

/// The corner's checks in the order of the copy's lines, each with its
/// stated threshold and threshold text; None where the right side is a
/// quantity computed by the formula (line 42: eps - 1/10; line 61: the rate).
pub fn corner_checks() -> Vec<(&'static str, Option<Ratio>, String)> {
    let r = |v: Ratio| Some(v);
    vec![
        ("line 42", None, format!("eps - {} = {}", ratio_text(TRIG_GAP), ratio_text(trig_bound()))),
        ("line 43", r((CORNER_LAMBDA, 1)), format!("{}", CORNER_LAMBDA)),
        ("line 45", r((CORNER_LAMBDA, 1)), format!("{}", CORNER_LAMBDA)),
        ("line 46", r(CORNER_EPS), format!("eps = {}", ratio_text(CORNER_EPS))),
        ("line 52a", r(UPPER_GAP), ratio_text(UPPER_GAP)),
        ("line 52b", r(UPPER_GAP), ratio_text(UPPER_GAP)),
        ("line 52c", r(LOWER_GAP), ratio_text(LOWER_GAP)),
        ("line 53a", r((1, 1)), "1".to_string()),
        ("line 53b", r((1, 1)), "1".to_string()),
        ("line 55a", r((0, 1)), "0".to_string()),
        ("line 55b", r((1, 1)), "1".to_string()),
        ("line 55c", r((0, 1)), "0".to_string()),
        ("line 55d", r((1, 1)), "1".to_string()),
        ("line 57", r(TAILS_BOUND), ratio_text(TAILS_BOUND)),
        ("line 59", r((CORNER_K, 1)), format!("{}", CORNER_K)),
        ("line 61", None, "rate = (gamma-eps)/2".to_string()),
        ("line 63", r(TOTAL_BOUND), ratio_text(TOTAL_BOUND)),
        ("line 64", r((C15_SEVEN_SQ, 1)), format!("{}", C15_SEVEN_SQ)),
        ("line 65", r((C15_FIVE_SQ, 1)), format!("{}", C15_FIVE_SQ)),
    ]
}

/// eps - TRIG_GAP, exactly (1/200).
pub fn trig_bound() -> Ratio {
    let q = Q::new(CORNER_EPS.0 as i128, CORNER_EPS.1 as i128)
        .and_then(|e| e.sub(Q::new(TRIG_GAP.0 as i128, TRIG_GAP.1 as i128)?))
        .expect("small exact rationals");
    (q.num() as i64, q.den() as i64)
}

/// "p/q", or "p" when q = 1, in lowest terms.
pub fn ratio_text(r: Ratio) -> String {
    match Q::new(r.0 as i128, r.1 as i128) {
        Some(q) => format!("{}", q),
        None => format!("{}/{}", r.0, r.1),
    }
}

/// p/q as an exact rational.
pub fn ratio_q(r: Ratio) -> Option<Q> {
    Q::new(r.0 as i128, r.1 as i128)
}

/// p/q with q a power of ten, as a plain decimal ("0.941"); None otherwise.
fn decimal_text(r: Ratio) -> Option<String> {
    let (p, q) = r;
    if p < 0 || q <= 1 {
        return None;
    }
    let mut digits = 0usize;
    let mut t = q;
    while t % 10 == 0 {
        t /= 10;
        digits += 1;
    }
    if t != 1 {
        return None;
    }
    let s = format!("{:0>width$}", p, width = digits + 1);
    let (a, b) = s.split_at(s.len() - digits);
    Some(format!("{}.{}", a, b))
}

/// n with a comma between groups of three digits ("1,344").
fn grouped(n: i64) -> String {
    let s = n.abs().to_string();
    let mut out = String::new();
    for (k, ch) in s.chars().enumerate() {
        if k > 0 && (s.len() - k) % 3 == 0 {
            out.push(',');
        }
        out.push(ch);
    }
    if n < 0 {
        format!("-{}", out)
    } else {
        out
    }
}

fn number_word(n: usize) -> String {
    let words = ["zero", "one", "two", "three", "four", "five", "six", "seven", "eight", "nine", "ten"];
    words.get(n).map(|w| w.to_string()).unwrap_or_else(|| n.to_string())
}

/// The slab inequalities as one clause: consecutive inequalities with the
/// same phrase, word and threshold are named as a range "(S1)-(S5)".
fn slab_clause() -> String {
    let mut parts = Vec::new();
    let mut k = 0;
    while k < SLAB_INEQS.len() {
        let a = &SLAB_INEQS[k];
        let mut j = k;
        while j + 1 < SLAB_INEQS.len() {
            let b = &SLAB_INEQS[j + 1];
            if b.phrase == a.phrase && b.word == a.word && b.value == a.value && b.text == a.text {
                j += 1;
            } else {
                break;
            }
        }
        let labels = if j == k { a.label.to_string() } else { format!("{}-{}", a.label, SLAB_INEQS[j].label) };
        let thr = if a.label == "(S10)" {
            if a.value.0 == 0 {
                "(c-2)/4".to_string()
            } else {
                format!("(c-2)/4 - {}", ratio_text(a.value))
            }
        } else {
            ratio_text(a.value)
        };
        parts.push(format!("{} {}{} {}", labels, a.phrase, a.word, thr));
        k = j + 1;
    }
    parts.join(", ")
}

/// The name of the corner: "(12, 22, 65, 89/20)".
pub fn corner_tuple() -> String {
    format!("({}, {}, {}, {})", CORNER_LAMBDA, CORNER_C, CORNER_K, ratio_text(CORNER_U0))
}

/// The domain text of the RESULT line, every number formatted from the
/// statement above. Contains no double quote. Its last sentence names the
/// hand arguments of the copy, which this program does not check.
pub fn domain_text() -> String {
    let lk = CORNER_LAMBDA * CORNER_K; // 780
    let with_decimal = |r: Ratio| match decimal_text(r) {
        Some(d) => format!("{} = {}", ratio_text(r), d),
        None => ratio_text(r),
    };
    format!(
        "for every real c in [{lo}, {hi}], covered by the {n} closed slabs [i/{den}, (i+1)/{den}], i = {first}, ..., {last}: {slabs}; \
the {gates} gates ({conj} conjuncts) at the single point c = {gc} with d = {gd}; \
the threshold-12 constants at the corner (lambda, c, k, u0) = {corner} with eps = {eps} and gamma = (1/2)(1-2/{cc})^2: \
upper gaps up and small above {ug}, lower gap lo above {lg}, sine loss below {sine}, tails below {tails}, total = tails + zero below {total}, \
2*2pi e(1+1/{lk})/(3/4) below {c7} and 2pi e(1+1/{lk}) below {c5} (C.15); \
the negative control 7e^(-{cg})/(1-e^(-{cg})) above {cb}. \
Not checked by this program, hand arguments of the copy: the continuation from c = {gc} to every c > {gc} (D.6, D.7), \
and that this corner is the adverse one for every lambda >= {lam}, c >= {cc}, k >= {k} (C.18, D.3-D.5)",
        lo = C_LO,
        hi = C_HI,
        n = grouped(N_SLABS),
        den = SLABS_PER_UNIT,
        first = SLAB_FIRST,
        last = SLAB_LAST,
        slabs = slab_clause(),
        gates = number_word(N_GATES),
        conj = GATE_LABELS.len(),
        gc = GATE_C,
        gd = ratio_text_unreduced(GATE_D),
        corner = corner_tuple(),
        eps = ratio_text(CORNER_EPS),
        cc = CORNER_C,
        ug = ratio_text(UPPER_GAP),
        lg = ratio_text(LOWER_GAP),
        sine = ratio_text(trig_bound()),
        tails = with_decimal(TAILS_BOUND),
        total = with_decimal(TOTAL_BOUND),
        lk = lk,
        c7 = C15_SEVEN_SQ,
        c5 = C15_FIVE_SQ,
        cg = ratio_text(CONTROL_GAP),
        cb = CONTROL_BOUND,
        lam = CORNER_LAMBDA,
        k = CORNER_K,
    )
}

/// "p/q" as stated, not reduced (the copy writes d = 968/1000).
pub fn ratio_text_unreduced(r: Ratio) -> String {
    format!("{}/{}", r.0, r.1)
}
