//! Comparison with the numbers the reading copy prints. NOTHING HERE IS A
//! CERTIFIED DECISION: the copy's numbers are read only to print differences
//! (computed in interval arithmetic so that the printed difference is itself
//! an enclosure). Sources of each number are named next to it.

use crate::arith::{show, show_hi, Ctx};
use crate::{corner::Corner, gates::Gate, slabs};
use ivl::Interval;

fn dec(s: &str, prec: u32) -> Interval {
    Interval::from_decimal(s, prec).expect("decimal literal from the copy")
}

/// Ball [mid - rad, mid + rad] as printed by the author's transcript.
fn ball(mid: &str, rad: &str, prec: u32) -> Interval {
    let m = dec(mid, prec);
    let r = dec(rad, prec);
    (&m - &r).hull(&(&m + &r))
}

fn overlap(a: &Interval, b: &Interval) -> bool {
    a.is_finite() && b.is_finite() && !a.lt(b) && !b.lt(a)
}

pub fn report(cx: Ctx, co: &Corner, cv: &slabs::CoverResult, gates: &[Gate], control: &Interval) -> String {
    let p = cx.prec;
    let mut s = String::new();
    s.push_str(&format!("# comparison output of `endpoint compare --prec {}`\n\n", p));

    // ---- the cell count against the transcript's first word ----
    let transcript_cells = 1344usize;
    s.push_str(&format!(
        "cell count: this program {} accepted cells (exact cover check {}); transcript endpoint-5.txt line 1 says {} ratio slabs: {}\n\n",
        cv.cells,
        "passed", // a CoverResult exists only after the exact check passed
        transcript_cells,
        if cv.cells == transcript_cells && cv.cover_check.cells == cv.cells { "same" } else { "DIFFERENT" }
    ));

    // ---- transcript line 1 and line 2 ----
    s.push_str("## endpoint-5.txt line 1 and line 2 (transcript as the copy prints it, C.17 / D.3 / D.4 / D.5)\n\n");
    s.push_str("| quantity | transcript mid +/- rad | this program [lo,hi] | mine.mid - transcript.mid | my width | transcript width 2 rad | balls overlap |\n|---|---|---|---|---|---|---|\n");
    let rows: Vec<(&str, &Interval, &str, &str)> = vec![
        ("up (gap, 2<=u<=u12)", &co.up, "2.6413302607281195995835244389", "7.21e-29"),
        ("small (gap, 1<=u<2)", &co.small, "2.7707070707070707070707070707", "2.82e-29"),
        ("lo (lower gap)", &co.lo, "3.6986776859504132231404958678", "4.51e-29"),
        ("tails", &co.tails, "0.9401994901401066943824929297", "4.77e-29"),
        ("zero", &co.zero, "0.02660805297197240041900554759", "3.63e-30"),
        ("total", &co.total, "0.9668075431120790948014984773", "5.72e-29"),
        ("control (line 2)", control, "2.0105184175220777103574712738", "0"),
    ];
    for (name, mine, mid, rad) in rows {
        let tm = dec(mid, p);
        let diff = &mine.midpoint() - &tm;
        let width = &mine.upper() - &mine.lower();
        let tb = if rad == "0" { tm.clone() } else { ball(mid, rad, p) };
        s.push_str(&format!(
            "| {} | {} +/- {} | {} | {} | {} | {} | {} |\n",
            name,
            mid,
            if rad == "0" { "(radius not printed in the copy)" } else { rad },
            show(mine, 30),
            show(&diff, 3),
            show_hi(&width, 3),
            if rad == "0" { "n/a".to_string() } else { show_hi(&(&dec(rad, p) * &cx.int(2)), 3) },
            if rad == "0" { "n/a (point)".to_string() } else { (if overlap(mine, &tb) { "yes" } else { "NO" }).to_string() }
        ));
    }

    // ---- the same quantities at 512 bits: does each transcript ball contain
    //      the value, and how far is the printed midpoint from it? ----
    let hx = Ctx { prec: 512 };
    let co512 = crate::corner::corner(hx, &hx.q(13, 5));
    let (ctl512, _) = crate::corner::negative_control(hx);
    s.push_str("\n## the transcript's balls against 512-bit enclosures of the same quantities (this program, same formulas)\n\n");
    s.push_str("| quantity | 512-bit enclosure (40 digits) | transcript ball contains it | transcript.mid - value | 100-bit enclosure contains it |\n|---|---|---|---|---|\n");
    let rows3: Vec<(&str, &Interval, &Interval, &str, &str)> = vec![
        ("up", &co512.up, &co.up, "2.6413302607281195995835244389", "7.21e-29"),
        ("small", &co512.small, &co.small, "2.7707070707070707070707070707", "2.82e-29"),
        ("lo", &co512.lo, &co.lo, "3.6986776859504132231404958678", "4.51e-29"),
        ("tails", &co512.tails, &co.tails, "0.9401994901401066943824929297", "4.77e-29"),
        ("zero", &co512.zero, &co.zero, "0.02660805297197240041900554759", "3.63e-30"),
        ("total", &co512.total, &co.total, "0.9668075431120790948014984773", "5.72e-29"),
        ("control", &ctl512, control, "2.0105184175220777103574712738", "0"),
    ];
    for (name, v512, v100, mid, rad) in rows3 {
        let tm = dec(mid, 512);
        let contains = if rad == "0" {
            "n/a (no radius printed)".to_string()
        } else {
            let tb = ball(mid, rad, 512);
            (if tb.encloses(v512) { "yes" } else { "NO" }).to_string()
        };
        s.push_str(&format!(
            "| {} | {} | {} | {} | {} |\n",
            name,
            show(v512, 40),
            contains,
            show(&(&tm - v512), 3),
            if v100.encloses(v512) { "yes" } else { "NO" }
        ));
    }

    // ---- exact rationals the copy gives for the three gaps ----
    s.push_str("\n## enclosures against the exact fractions the copy derives (D.3, C.18, D.5)\n\n");
    let hp = 512;
    let lam45 = co.checks.iter().find(|c| c.label == "line 45").map(|c| c.lhs.clone()).unwrap();
    let dec46 = co.checks.iter().find(|c| c.label == "line 46").map(|c| c.lhs.clone()).unwrap();
    for (name, mine, num, den) in [
        ("up", &co.up, 318754019i64, 120679350i64),
        ("small", &co.small, 2743, 990),
        ("lo", &co.lo, 22377, 6050),
        ("trig (C.18)", &co.trig, 197, 41184),
        ("lambda(89/20) (D.3)", &lam45, 572000, 47081),
        ("decrease test (D.3)", &dec46, 512, 3025),
        ("rate (D.5)", &co.rate, 7459, 48400),
    ] {
        let exact = Interval::from_ratio(num, den, hp);
        s.push_str(&format!(
            "- {} = {}/{}: this program's 100-bit-class enclosure {} the 512-bit enclosure of the fraction {}\n",
            name,
            num,
            den,
            if mine.encloses(&exact) { "CONTAINS" } else { "does NOT contain" },
            show(&exact, 32)
        ));
    }

    // ---- slab extremes ----
    s.push_str("\n## slab inequalities: largest certified upper ends over [22,64] (the transcript prints none; the copy prints its own clean-room ends, C.17 MACHINE, rounded up to 6 digits)\n\n");
    s.push_str("| check | this program: extreme end | copy's clean-room end (Arb, rounded up) | true value at c = 22 (copy, C.10/C.17) | this program at the point c = 22 | cell of the extreme |\n|---|---|---|---|---|---|\n");
    let copy_end = [
        "0.065671", "0.089845", "0.016565", "0.081568", "9.551e-7", "(none printed)", "0.068479", "0.163191", "0.072818", "(none printed)",
    ];
    let copy_true = [
        "0.0640386", "0.0896808", "0.0165414", "0.0813361", "9.5225e-7", "0.9130435 (=21/23)", "0.0682844", "0.1627269", "0.0726109", "log 21 = 3.0445 <= 5",
    ];
    let th = slabs::Thresholds::of_copy(cx);
    let at22 = slabs::checks_on(&cx.int(22), cx, &th);
    for (i, e) in cv.extremes.iter().enumerate() {
        let end = e.worst_end.as_ref().unwrap();
        s.push_str(&format!(
            "| {} {} {} {} | {} | {} | {} | {} | {} |\n",
            e.label,
            e.quantity,
            e.rel.symbol(),
            e.rhs_text,
            show(end, 12),
            copy_end[i],
            copy_true[i],
            show(&at22[i].lhs, 10),
            e.worst_cell
        ));
    }
    s.push_str("\nCertified least margins (lower bounds, over all cells):\n\n");
    for e in &cv.extremes {
        s.push_str(&format!(
            "- {} {}: margin >= {} (at {})\n",
            e.label,
            e.quantity,
            show(&e.least_margin.as_ref().unwrap(), 8),
            e.margin_cell
        ));
    }

    // ---- gates ----
    s.push_str("\n## the seven gates at c = 64 (the transcript prints none; the copy prints the values in D.6 MACHINE)\n\n");
    let copy_gate = [
        "262144", "c-2-dc = 0.048", "(1 > 0.968)", "8.8199...", "27.334...", "4.143... > 0.984...", "(not printed)",
        "0.0678688...", "3.4965... < 8", "0.01515... < 0.125", "0.0362548...", "0.0703125", "0.0068359...",
        "0.0098880...", "0.1406298...", "0.0068359...",
    ];
    s.push_str("| gate | quantity | this program (lhs) | rhs | copy's value |\n|---|---|---|---|---|\n");
    let mut k = 0;
    for g in gates {
        for ck in &g.checks {
            let lhs_show = if ck.label == "gate 1b" {
                format!("{} (c-2-dc = {})", show(&ck.lhs, 16), show(&(&ck.lhs - &ck.rhs), 12))
            } else {
                show(&ck.lhs, 16)
            };
            s.push_str(&format!(
                "| {} {} | {} | {} | {} {} | {} |\n",
                ck.label,
                g.name,
                ck.quantity,
                lhs_show,
                ck.rel.symbol(),
                show(&ck.rhs, 10),
                copy_gate.get(k).copied().unwrap_or("?")
            ));
            k += 1;
        }
    }

    // ---- corner sub-values ----
    s.push_str("\n## corner sub-values the copy prints (C.15, C.18, D.3, D.4, D.5)\n\n");
    s.push_str("| quantity | this program | copy's value (source) |\n|---|---|---|\n");
    let rows2: Vec<(&str, Interval, &str)> = vec![
        ("trig = 5/24(2/264+1/65)", co.trig.clone(), "197/41184 = 0.0047834 (C.18)"),
        ("r_up = e^(-13/5)", co.r_up.clone(), "0.0742735782... (D.4)"),
        ("r_dn = e^(-73/20)", co.r_dn.clone(), "0.0259911287... (D.4)"),
        ("rate = (gamma-eps)/2", co.rate.clone(), "7459/48400 = 0.1541... (D.5)"),
        ("2*2pi e(1+1/780)/(3/4)", co.c15_seven_sq.clone(), "45.6036405 (C.15)"),
        ("2pi e(1+1/780)", co.c15_five_sq.clone(), "17.1013652 (C.15)"),
        ("sqrt of the first (constant 7)", co.c15_seven.clone(), "6.7530468 (C.15)"),
        ("sqrt of the second (constant 5)", co.c15_five.clone(), "4.1353797 (C.15)"),
    ];
    for (n, v, c) in rows2 {
        s.push_str(&format!("| {} | {} | {} |\n", n, show(&v, 20), c));
    }
    for ck in &co.checks {
        if ck.label == "line 43" || ck.label == "line 45" || ck.label == "line 46" || ck.label == "line 53b" || ck.label == "line 59" {
            s.push_str(&format!("| {} {} | {} | {} |\n", ck.label, ck.quantity, show(&ck.lhs, 20), match ck.label.as_str() {
                "line 43" => "1430/119.25 = 11.99... (D.3: u12(65,22) < 9/2)",
                "line 45" => "572000/47081 = 12.149... (D.3)",
                "line 46" => "512/3025 = 0.16925... (D.3)",
                "line 53b" => "0.0602322 (C.18)",
                _ => "63.64... (D.5)",
            }));
        }
    }
    s
}
