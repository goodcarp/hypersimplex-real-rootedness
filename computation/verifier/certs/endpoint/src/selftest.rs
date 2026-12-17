//! The self-test: each case alters one field of the copy's specification and
//! runs the whole certificate path (`cert::certify_with`), or calls the exact
//! cover check or the comparison routine directly. Each case states what must
//! happen, including WHICH check must refuse; a refusal at another check is a
//! failure of the case.
//!
//!   0  the copy's certificate                 must be accepted
//!   1  upper gap 3/2 in place of 13/5          must be refused at line 57 or line 63
//!   2  (S8) loss3 < 4/25 in place of 1/4       must be refused at (S8), after the depth limit
//!   3  gates at c = 44 in place of 64          must be refused at gate 1b
//!   4  (S1) |err1| < 0.0645 in place of 1/10   must be ACCEPTED, through the bisection fallback (max depth > 0)
//!   5  (S6) (c-1)/(c+1) > 0.92 (Gt)            must be refused at (S6)
//!   6  (S10) log(c-1) <= cbar/4 - 2 (Le)       must be refused at (S10)
//!   7  the control at the accepted gap 13/5    must be refused at line 68
//!   8  the cover check on the 1344 slabs with one removed, with one doubled,
//!      and on the full set                     must refuse, refuse, accept
//!   9  the comparison routine on touching, overlapping and UNDEFINED sides
//!                                              must give the table in arith.rs

use crate::arith::{holds, Ctx, Refusal, Rel};
use crate::cert::{self, Spec};
use crate::cover::{self, Cell, Q};
use ivl::Interval;

pub struct Case {
    pub number: u32,
    pub pass: bool,
    pub line: String,
}

fn refused_at(r: &Result<cert::Certified, Refusal>, labels: &[&str]) -> (bool, String) {
    match r {
        Ok(_) => (false, "was ACCEPTED".to_string()),
        Err(e) => (labels.contains(&e.label.as_str()), format!("{}", e)),
    }
}

/// Run every case at precision `cx.prec`.
pub fn run(cx: Ctx) -> Vec<Case> {
    let mut out = Vec::new();
    let mut push = |number: u32, pass: bool, what: &str, detail: String| {
        out.push(Case {
            number,
            pass,
            line: format!("selftest {} {}: {}: {}", number, if pass { "PASS" } else { "FAIL" }, what, detail),
        });
    };

    // 0
    match cert::certify(cx) {
        Ok(c) => push(0, true, "the unaltered certificate is accepted", format!("{} cells", c.cover.cells)),
        Err(r) => push(0, false, "the unaltered certificate must be accepted", format!("{}", r)),
    }

    // 1 (the refusal must come from the tail budget)
    let mut s1 = Spec::of_copy(cx);
    s1.upper_gap = cx.q(3, 2);
    let (ok, d) = refused_at(&cert::certify_with(cx, &s1), &["line 57", "line 63"]);
    push(1, ok, "upper gap 3/2 must be refused at line 57 or line 63", d);

    // 2
    let mut s2 = Spec::of_copy(cx);
    s2.thresholds.bound[7] = (cx.q(4, 25), "4/25".to_string());
    let r2 = cert::certify_with(cx, &s2);
    let (mut ok, d) = refused_at(&r2, &["(S8)"]);
    if let Err(e) = &r2 {
        ok = ok && e.note.starts_with("depth 4 reached");
    }
    push(2, ok, "loss3 < 4/25 must be refused at (S8) after the depth limit", d);

    // 3
    let mut s3 = Spec::of_copy(cx);
    s3.gate_c = cx.int(44);
    s3.gate_c_text = "c = 44".to_string();
    let (ok, d) = refused_at(&cert::certify_with(cx, &s3), &["gate 1b"]);
    push(3, ok, "gates at c = 44 must be refused at gate 1b", d);

    // 4: a threshold that a deeper cover CAN satisfy: |err1| < 0.0645 fails
    //    on the first 1/32 slab (upper end 0.06567) but the true sup on
    //    [22,64] is 0.06404 (at c = 22): the fallback must be used and pass.
    let mut s4 = Spec::of_copy(cx);
    s4.thresholds.bound[0] = (cx.q(645, 10000), "0.0645".to_string());
    match cert::certify_with(cx, &s4) {
        Ok(c) => {
            let ok = c.cover.max_depth > 0 && c.cover.cover_check.cells == c.cover.cells;
            push(
                4,
                ok,
                "|err1| < 0.0645 must be accepted through the fallback",
                format!(
                    "{} cells, per depth {:?}, cover check {}",
                    c.cover.cells,
                    c.cover.cells_at_depth,
                    if c.cover.cover_check.cells == c.cover.cells { "passed" } else { "MISSING" }
                ),
            );
        }
        Err(r) => push(4, false, "|err1| < 0.0645 must be accepted through the fallback", format!("{}", r)),
    }

    // 5 (a refusal through the Gt branch, (S6))
    let mut s5 = Spec::of_copy(cx);
    s5.thresholds.bound[5] = (cx.q(92, 100), "0.92".to_string());
    let (ok, d) = refused_at(&cert::certify_with(cx, &s5), &["(S6)"]);
    push(5, ok, "(c-1)/(c+1) > 0.92 must be refused at (S6) (true value 21/23 = 0.913 at c = 22)", d);

    // 6 (a refusal through the Le branch, (S10))
    let mut s6 = Spec::of_copy(cx);
    s6.thresholds.bound[9] = (cx.int(2), "cbar/4 - 2".to_string());
    let (ok, d) = refused_at(&cert::certify_with(cx, &s6), &["(S10)"]);
    push(6, ok, "log(c-1) <= cbar/4 - 2 must be refused at (S10) (log 21 = 3.04 > 3 at c = 22)", d);

    // 7: the negative control must fail when it is given the accepted gap
    let mut s7 = Spec::of_copy(cx);
    s7.control_gap = cx.q(13, 5);
    let (ok, d) = refused_at(&cert::certify_with(cx, &s7), &["line 68"]);
    push(7, ok, "the control at the gap 13/5 (value 0.56) must be refused at line 68", d);

    // 8: the exact cover check itself
    let full: Vec<Cell> = (704..=2047).map(Cell::slab).collect();
    let missing: Vec<Cell> = full.iter().copied().filter(|c| c.lo != Cell::slab(1000).lo).collect();
    let mut doubled = full.clone();
    doubled.push(Cell::slab(1000));
    let a = cover::verify_cells(&full, Q::int(22), Q::int(64));
    let b = cover::verify_cells(&missing, Q::int(22), Q::int(64));
    let c = cover::verify_cells(&doubled, Q::int(22), Q::int(64));
    let ok = a.is_ok() && b.is_err() && c.is_err();
    push(
        8,
        ok,
        "the cover check must accept the 1344 slabs and refuse them with slab 1000 removed or doubled",
        format!(
            "full: {}; removed: {}; doubled: {}",
            if a.is_ok() { "accepted".to_string() } else { a.unwrap_err() },
            match b {
                Ok(_) => "ACCEPTED".to_string(),
                Err(e) => format!("refused ({})", e),
            },
            match c {
                Ok(_) => "ACCEPTED".to_string(),
                Err(e) => format!("refused ({})", e),
            }
        ),
    );

    // 9: the comparison routine
    let (bad, n) = comparison_table(cx);
    push(
        9,
        bad.is_empty(),
        "the certified comparisons on disjoint, touching, overlapping and UNDEFINED sides",
        if bad.is_empty() { format!("{} cases as specified", n) } else { format!("wrong: {}", bad.join("; ")) },
    );
    out
}

/// The specified table of `holds`: returns the cases that differ, and the
/// number of cases.
pub fn comparison_table(cx: Ctx) -> (Vec<String>, usize) {
    let iv = |a: i64, b: i64| cx.int(a).hull(&cx.int(b));
    let und = Interval::undefined(cx.prec);
    let one = iv(1, 1);
    // (lhs, rhs, name, expected [Lt, Gt, Le, Ge])
    let cases: Vec<(Interval, Interval, &str, [bool; 4])> = vec![
        (iv(1, 2), iv(3, 4), "[1,2] vs [3,4] (disjoint, below)", [true, false, true, false]),
        (iv(3, 4), iv(1, 2), "[3,4] vs [1,2] (disjoint, above)", [false, true, false, true]),
        (iv(1, 2), iv(2, 3), "[1,2] vs [2,3] (touching at 2)", [false, false, true, false]),
        (iv(2, 3), iv(1, 2), "[2,3] vs [1,2] (touching at 2)", [false, false, false, true]),
        (iv(1, 3), iv(2, 4), "[1,3] vs [2,4] (overlapping)", [false, false, false, false]),
        (iv(2, 4), iv(1, 3), "[2,4] vs [1,3] (overlapping)", [false, false, false, false]),
        (iv(1, 4), iv(2, 3), "[1,4] vs [2,3] (nested)", [false, false, false, false]),
        (one.clone(), one.clone(), "1 vs 1 (equal points)", [false, false, true, true]),
        (und.clone(), one.clone(), "UNDEFINED vs 1", [false, false, false, false]),
        (one.clone(), und.clone(), "1 vs UNDEFINED", [false, false, false, false]),
        (und.clone(), und.clone(), "UNDEFINED vs UNDEFINED", [false, false, false, false]),
    ];
    let rels = [Rel::Lt, Rel::Gt, Rel::Le, Rel::Ge];
    let mut bad = Vec::new();
    let mut n = 0;
    for (l, r, name, want) in &cases {
        for (k, rel) in rels.iter().enumerate() {
            n += 1;
            let got = holds(l, *rel, r);
            if got != want[k] {
                bad.push(format!("{} {}: got {}, want {}", name, rel.symbol(), got, want[k]));
            }
        }
    }
    (bad, n)
}
