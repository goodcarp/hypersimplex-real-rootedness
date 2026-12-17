//! Unit tests. The tests against stored reference values (at least 200
//! arguments per function, 55-digit references) are in tests/functions.rs,
//! tests/leaves.rs and tests/truth.rs; these are the structural ones: the
//! slab rule, refusals, the pinned worst cells, the cover check
//! on real and on broken records, and the driver's no-hang behaviour.

use crate::cover::{check_large_slab, check_partition, check_ratio_tiling, check_small_slab};
use crate::driver::{run_certificate, Config, Outcome, Part, EXIT_ABORTED, EXIT_REFUSED};
use crate::exact::Dec;
use crate::num::{b_ang, bern, int_u128, ratio, split_point, w_top, Q};
use crate::slabs::ratio_slabs;
use crate::small::Leaf;
use crate::{large, small};
use ivl::Interval;

const P: u32 = 128;

fn between(x: &Interval, lo: &str, hi: &str) -> bool {
    let l = Interval::from_decimal(lo, P).unwrap();
    let h = Interval::from_decimal(hi, P).unwrap();
    l.lt(x) && x.lt(&h)
}

fn mw() -> Interval {
    Interval::from_decimal("1e-6", P).unwrap()
}

#[test]
fn slabs_match_the_copy() {
    let s = ratio_slabs();
    assert_eq!(s.len(), 363);
    assert_eq!((s[0].n0, s[0].n1), (2200, 2266));
    assert_eq!((s[1].n0, s[1].n1), (2266, 2334));
    assert_eq!((s[2].n0, s[2].n1), (2334, 2405));
    assert_eq!((s[3].n0, s[3].n1), (2405, 2478));
    assert_eq!((s[362].n0, s[362].n1), (98_305_303, 100_000_000));
    for w in s.windows(2) {
        assert_eq!(w[0].n1, w[1].n0); // consecutive, closed, sharing ends
    }
}

#[test]
fn bern_encloses() {
    // bern(1) = 1/(e-1) = 0.58197670686932642438...
    assert!(between(&bern(&Interval::one(P)), "0.5819767068693264", "0.5819767068693265"));
    // bern(0) = 1
    let b0 = bern(&Interval::zero(P));
    assert!(b0.is_point() && !b0.lt(&Interval::one(P)) && !b0.gt(&Interval::one(P)));
    // on [1,2]: [bern(2), bern(1)] = [0.31303528549933..., 0.58197670686932...]
    let b12 = bern(&Interval::from_decimal_bounds("1", "2", P).unwrap());
    let (l, h) = (b12.lower(), b12.upper());
    assert!(between(&l, "0.3130352854993", "0.3130352854994"));
    assert!(between(&h, "0.5819767068693", "0.5819767068694"));
    // negative argument: undefined
    assert!(bern(&Interval::from_decimal_bounds("-1", "1", P).unwrap()).is_undefined());
}

#[test]
fn b_ang_matches_the_copy() {
    assert!(between(&b_ang(&ratio(1201, 100, P)), "0.04920753711", "0.04920753712"));
    assert!(between(&b_ang(&Interval::from_i64(21, P)), "0.18050312274", "0.18050312275"));
}

#[test]
fn split_point_is_inside() {
    let lo = Interval::zero(P);
    let hi = Interval::from_ratio(1, 3, P).upper();
    let s = split_point(&lo, &hi).unwrap();
    assert!(s.is_point() && lo.lt(&s) && s.lt(&hi));
}

#[test]
fn tail_identity() {
    let lhs = Q::new(8, 1).div(Q::int(4).pow(5)).mul(Q::int(5).sub(Q::new(4, 4))).div(Q::int(1).sub(Q::new(1, 4)).pow(2));
    assert_eq!(lhs, Q::new(1, 18));
    assert_ne!(lhs, Q::new(1, 17));
}

#[test]
fn small_mesh_accepts_and_refuses() {
    let s = ratio_slabs();
    assert!(small::run_slab(&s[4], P, &mw()).is_ok());
    let r = small::run_slab_with(&s[4], P, &mw(), &ratio(1, 1000, P));
    assert!(matches!(r, Err(ref m) if m.starts_with("REFUSED")));
}

#[test]
fn large_mesh_accepts_and_refuses() {
    let s = ratio_slabs();
    assert!(large::run_slab(&s[0], P, &mw()).is_ok());
    let r = large::run_slab_with(&s[0], P, &mw(), &ratio(1, 100, P));
    assert!(matches!(r, Err(ref m) if m.starts_with("REFUSED")));
}

// ---- the cell formulas pinned at the two worst cells (values
// confirmed by an instrumented copy of the Arb program) ----

#[test]
fn worst_small_cell_pinned() {
    let wt = w_top(&ratio(2553, 100, P), &int_u128(80, P));
    let v = small::delta_cell(2478, 2553, 80, 88, &Interval::zero(P), &wt, P);
    assert!(between(&v, ".4409758915767787", ".4409758915767788"), "{}", v.to_decimal_string(20));
    // and the mesh finds it as the largest leaf of slab 4
    let rec = small::run_slab(&ratio_slabs()[4], P, &mw()).unwrap();
    let mut best = Interval::zero(P);
    for r in &rec.ranks {
        for lf in &r.leaves {
            if lf.value.upper().gt(&best) {
                best = lf.value.upper();
            }
        }
    }
    assert!(between(&best, ".4409758915767787", ".4409758915767788"));
}

#[test]
fn worst_large_cell_pinned() {
    let wt = w_top(&ratio(3238, 100, P), &int_u128(65, P));
    let (v, _) = large::base_cell(3143, 3238, 10, &Interval::zero(P), &wt, P);
    assert!(between(&v, ".2499636003033802", ".2499636003033803"), "{}", v.to_decimal_string(20));
    let rec = large::run_slab(&ratio_slabs()[12], P, &mw()).unwrap();
    let mut best = Interval::zero(P);
    for oc in &rec.cells {
        for lf in &oc.leaves {
            if lf.value.upper().gt(&best) {
                best = lf.value.upper();
            }
        }
    }
    assert!(between(&best, ".2499636003033802", ".2499636003033803"));
}

#[test]
fn mesh_thresholds_are_the_statements() {
    // The meshes keep their own copies of .45 and 1/4 (spec.rs has the
    // other): both must be exactly the copy's numbers.
    let s = ratio_slabs();
    // a cell just above .45 must be refused by run_slab: use the worst small
    // cell with the threshold of run_slab; run_slab_with at the exact value
    // of that cell's upper end minus nothing must refuse.
    let rec = small::run_slab(&s[4], P, &mw()).unwrap();
    assert!(rec.ranks.iter().all(|r| r.leaves.iter().all(|l| l.value.lt(&ratio(45, 100, P)))));
    let rec = large::run_slab(&s[12], P, &mw()).unwrap();
    assert!(rec.cells.iter().all(|c| c.leaves.iter().all(|l| l.value.lt(&ratio(1, 4, P)))));
}

// ---- the cover check ----

fn d(s: &str) -> Dec {
    Dec::parse(s).unwrap()
}

#[test]
fn partition_accepts_exact_covers_only() {
    let cells = vec![(d("0"), d("0.5")), (d("0.5"), d("1.25")), (d("1.25"), d("2"))];
    assert!(check_partition("t", &cells, &d("0"), &d("2")).is_ok());
    // any order
    let mut c2 = cells.clone();
    c2.reverse();
    assert!(check_partition("t", &c2, &d("0"), &d("2")).is_ok());
    // a gap
    let gap = vec![(d("0"), d("0.5")), (d("0.6"), d("2"))];
    assert!(check_partition("t", &gap, &d("0"), &d("2")).is_err());
    // an overlap and a gap that together keep the right total length
    let ov = vec![(d("0"), d("1.1")), (d("1"), d("1.5")), (d("1.6"), d("2"))];
    assert!(check_partition("t", &ov, &d("0"), &d("2")).is_err());
    // short of the end
    let short = vec![(d("0"), d("1.999"))];
    assert!(check_partition("t", &short, &d("0"), &d("2")).is_err());
    // outside the domain
    let out = vec![(d("0"), d("2.5"))];
    assert!(check_partition("t", &out, &d("0"), &d("2")).is_err());
    // empty, and a degenerate cell
    assert!(check_partition("t", &[], &d("0"), &d("0")).is_err());
    let deg = vec![(d("0"), d("0")), (d("0"), d("2"))];
    assert!(check_partition("t", &deg, &d("0"), &d("2")).is_err());
    // one part in 10^60 of a gap is still a gap
    let tiny = vec![(d("0"), d("1")), (d(&format!("1.{}1", "0".repeat(59))), d("2"))];
    assert!(check_partition("t", &tiny, &d("0"), &d("2")).is_err());
}

#[test]
fn ratio_tiling_check() {
    let s: Vec<(u64, u64)> = ratio_slabs().iter().map(|x| (x.n0, x.n1)).collect();
    let len = check_ratio_tiling(&s, 2200, 100_000_000).unwrap();
    assert!(len.eq_dec(&d("999978")));
    let mut drop = s.clone();
    drop.remove(200);
    assert!(check_ratio_tiling(&drop, 2200, 100_000_000).is_err());
    let short = s[..362].to_vec();
    assert!(check_ratio_tiling(&short, 2200, 100_000_000).is_err());
}

fn clone_leaf(l: &Leaf) -> Leaf {
    Leaf { wl: l.wl.clone(), wh: l.wh.clone(), depth: l.depth, value: l.value.clone() }
}

#[test]
fn small_cover_check_on_real_and_broken_records() {
    let s = ratio_slabs();
    // slab 0: stopped loop, bisected cells
    for &si in &[0usize, 4, 362] {
        let rec = small::run_slab(&s[si], P, &mw()).unwrap();
        let cov = check_small_slab(&rec, P).unwrap();
        assert_eq!(cov.rank_slabs as usize, rec.ranks.len());
    }
    let base = || small::run_slab(&s[0], P, &mw()).unwrap();
    // a rank slab missing
    let mut r = base();
    r.ranks.remove(5);
    assert!(check_small_slab(&r, P).is_err());
    // the last rank slab missing (the stop no longer matches the end)
    let mut r = base();
    r.ranks.pop();
    assert!(check_small_slab(&r, P).is_err());
    // a stop claimed where it is not certified
    let mut r = base();
    let keep = 10;
    let k_end = r.ranks[keep - 1].k_hi;
    r.ranks.truncate(keep);
    r.stop = Some(k_end);
    assert!(check_small_slab(&r, P).is_err());
    // a w-leaf missing
    let mut r = base();
    // (a rank slab with one leaf left empty is a broken cover too, so this
    // does not depend on the mesh bisecting slab 0)
    let j = r.ranks.iter().position(|x| x.leaves.len() > 1).unwrap_or(0);
    r.ranks[j].leaves.remove(0);
    assert!(check_small_slab(&r, P).is_err());
    // the top of the w-range lowered by one ulp
    let mut r = base();
    let last = r.ranks[3].leaves.len() - 1;
    let lf = clone_leaf(&r.ranks[3].leaves[last]);
    let wh_lower = (&lf.wh - &Interval::from_decimal("1e-30", P).unwrap()).lower();
    r.ranks[3].leaves[last] = Leaf { wh: wh_lower, ..lf };
    assert!(check_small_slab(&r, P).is_err());
    // a leaf value at or above .45
    let mut r = base();
    r.ranks[2].leaves[0].value = ratio(45, 100, P);
    assert!(check_small_slab(&r, P).is_err());
    // not stopped, and short of 100 c1^3
    let mut r = small::run_slab(&s[362], P, &mw()).unwrap();
    r.ranks.pop();
    assert!(check_small_slab(&r, P).is_err());
}

#[test]
fn large_cover_check_on_real_and_broken_records() {
    let s = ratio_slabs();
    for &si in &[0usize, 12, 222, 362] {
        let rec = large::run_slab(&s[si], P, &mw()).unwrap();
        let cov = check_large_slab(&rec, P).unwrap();
        assert_eq!(cov.omega_cells, 120);
    }
    let base = || large::run_slab(&s[0], P, &mw()).unwrap();
    // the first omega-cell missing (omega from 9/128)
    let mut r = base();
    r.cells.remove(0);
    assert!(check_large_slab(&r, P).is_err());
    // a middle omega-cell missing
    let mut r = base();
    r.cells.remove(60);
    assert!(check_large_slab(&r, P).is_err());
    // a w-leaf missing
    let mut r = base();
    let j = r.cells.iter().position(|c| c.leaves.len() > 1).unwrap_or(0);
    r.cells[j].leaves.pop();
    assert!(check_large_slab(&r, P).is_err());
    // a leaf value at 1/4
    let mut r = base();
    r.cells[7].leaves[0].value = ratio(1, 4, P);
    assert!(check_large_slab(&r, P).is_err());
}

// ---- the driver: determinism, refusal, no hangs ----

fn partial(slabs: (usize, usize), threads: usize) -> Config {
    let mut c = Config::full(P);
    c.slab_from = slabs.0;
    c.slab_to = Some(slabs.1);
    c.threads = threads;
    c
}

fn strip_times(lines: &[String]) -> Vec<String> {
    lines
        .iter()
        .map(|l| {
            let mut l = l.clone();
            if let Some(i) = l.find("; seconds") {
                l.truncate(i);
            }
            if l.ends_with("s of thread time") {
                if let Some(i) = l.rfind("; ") {
                    l.truncate(i);
                }
            }
            if let Some(i) = l.find("threads: ") {
                l.truncate(i);
            }
            l
        })
        .collect()
}

#[test]
fn transcript_does_not_depend_on_threads() {
    let a = run_certificate(&partial((0, 6), 1));
    let b = run_certificate(&partial((0, 6), 4));
    match (a, b) {
        (Outcome::Partial { lines: la }, Outcome::Partial { lines: lb }) => assert_eq!(strip_times(&la), strip_times(&lb)),
        _ => panic!("partial runs should pass"),
    }
}

#[test]
fn a_refused_cell_refuses_the_run() {
    let mut c = partial((0, 3), 3);
    c.min_width = "1".into();
    match run_certificate(&c) {
        Outcome::Refused { code, detail, .. } => {
            assert_eq!(code, EXIT_REFUSED);
            assert!(detail.starts_with("REFUSED small sections"), "{}", detail);
        }
        _ => panic!("--min-width 1 must refuse"),
    }
}

#[test]
fn a_worker_panic_refuses_without_hanging() {
    let mut c = partial((0, 8), 3);
    c.test_panic_item = Some(5);
    match run_certificate(&c) {
        Outcome::Refused { code, reason, .. } => {
            assert_eq!(code, EXIT_ABORTED);
            assert!(reason.contains("panicked"), "{}", reason);
        }
        _ => panic!("an injected panic must refuse"),
    }
}

#[test]
fn the_time_limit_is_honoured() {
    let mut c = Config::full(P);
    c.threads = 2;
    c.time_limit_s = 0.2;
    let t = std::time::Instant::now();
    match run_certificate(&c) {
        Outcome::Refused { code, reason, .. } => {
            assert_eq!(code, EXIT_ABORTED);
            assert!(reason.contains("time limit"), "{}", reason);
        }
        _ => panic!("a 0.2 s limit must refuse the full run"),
    }
    assert!(t.elapsed().as_secs_f64() < 5.0);
}

#[test]
fn gates_only_partial_run() {
    let mut c = Config::full(P);
    c.part = Part::Gates;
    assert!(matches!(run_certificate(&c), Outcome::Partial { .. }));
}

// ---- the closing, the RESULT line, `all` ----

use crate::closing::{
    all_exit_code, check_complete, check_gate_constants, check_mesh_constants, expected_slabs, least_margin, least_text, result_line, same, Status, Verified,
};
use crate::cover::{ceiling_reached, exact_int, LargeCover, SmallCover};
use crate::gates;
use crate::spec;

#[test]
fn all_exit_code_is_nonzero_unless_every_certificate_closed() {
    assert_eq!(all_exit_code(&[Status::Closed]), 0);
    assert_eq!(all_exit_code(&[Status::Closed, Status::Closed]), 0);
    assert_eq!(all_exit_code(&[Status::Refused(2), Status::Closed]), 2);
    assert_eq!(all_exit_code(&[Status::Closed, Status::Refused(3)]), 3);
    assert_eq!(all_exit_code(&[Status::Refused(3), Status::Refused(2)]), 3);
    assert_ne!(all_exit_code(&[]), 0);
    assert_ne!(all_exit_code(&[Status::Partial]), 0);
    assert_ne!(all_exit_code(&[Status::Closed, Status::Partial]), 0);
    assert_ne!(all_exit_code(&[Status::Refused(0)]), 0);
}

fn iv(lo: &str, hi: &str) -> Interval {
    Interval::from_decimal_bounds(lo, hi, P).unwrap()
}

#[test]
fn least_is_the_smallest_lower_end_of_the_21_margins() {
    // 21 margins; the least (lower end .0001) is the sixth, not the last
    let mut m: Vec<Interval> = (0..21).map(|i| iv(&format!("0.{}", 5 + i), &format!("0.{}9", 5 + i))).collect();
    m[5] = iv("0.0001220703125", "0.9"); // 2^-13, exact
    m[20] = iv("0.0002", "0.0003");
    let (i, l) = least_margin(&m).unwrap();
    assert_eq!(i, 5);
    assert!(same(&l, &Interval::from_decimal("0.0001220703125", P).unwrap()));
    assert_eq!(least_text(&l), "1.220703125e-4");
    // the last one when it is the least
    m[20] = iv("0.00001", "0.3");
    assert_eq!(least_margin(&m).unwrap().0, 20);
    // the gate margins left out, or one too many: refused
    assert!(least_margin(&m[..2]).is_err());
    let mut more = m.clone();
    more.push(iv("1", "2"));
    assert!(least_margin(&more).is_err());
    // not certified positive: refused
    m[3] = iv("-0.1", "0.2");
    assert!(least_margin(&m).is_err());
}

fn synthetic_verified() -> Verified {
    let slabs = expected_slabs();
    let small = slabs
        .iter()
        .enumerate()
        .map(|(j, &(n0, n1))| SmallCover {
            n0,
            n1,
            rank_slabs: 2,
            leaves: if j == 0 { 4 } else { 2 },
            stopped: j == 1,
            stop: if j == 1 { Some(1234) } else { None },
            k_end: 1000,
            max_depth: if j == 7 { 3 } else { 0 },
            max_upper: "4e-1".to_string(),
        })
        .collect();
    let large = slabs
        .iter()
        .map(|&(n0, n1)| LargeCover { n0, n1, omega_cells: 120, leaves: 121, max_depth: 1, max_upper: "2e-1".to_string() })
        .collect();
    Verified { small, large, gate_lines: spec::GATE_LINES.iter().map(|s| s.to_string()).collect(), identity_ok: true }
}

#[test]
fn result_fields_come_from_the_verified_records() {
    let v = synthetic_verified();
    assert!(check_complete(&v).is_ok());
    let line = result_line(&v, &Interval::from_decimal("0.001953125", P).unwrap(), 96); // 2^-9
    let n = expected_slabs().len() as u64;
    // cells: every small and every large leaf; depth: the largest of both meshes
    let cells = (n * 2 + 2) + n * 121;
    assert!(line.starts_with(&format!("RESULT unit=sparse certificate=sparse-5 status=CLOSED cells={} depth=3 least=1.953125000e-3 prec=96 domain=\"", cells)), "{}", line);
    assert!(line.contains(&format!("in {} closed ratio slabs", n)), "{}", line);
    assert!(line.contains(&format!("in {} closed rank slabs", 2 * n)), "{}", line);
    assert!(line.contains("at k_lo = 1234)"), "{}", line);
    assert!(line.contains(&format!("{} w-cells, delta_cell < .45", 2 * n + 2)), "{}", line);
    assert!(line.contains(&format!("in {} cells [i/128", 120 * n)), "{}", line);
    assert!(line.contains(&format!("{} w-cells, base_cell < 1/4", 121 * n)), "{}", line);
    assert!(line.contains("18 further fixed-number inequalities"), "{}", line);
    assert!(line.ends_with("into F-T\""), "{}", line);
}

#[test]
fn closing_refuses_what_is_not_the_whole_domain() {
    let base = synthetic_verified();
    // a small slab missing
    let mut v = base.clone();
    v.small.remove(100);
    assert!(check_complete(&v).is_err());
    // a large slab run twice instead of another
    let mut v = base.clone();
    v.large[5] = v.large[4].clone();
    assert!(check_complete(&v).is_err());
    // the large sections not run at all (a partial run)
    let mut v = base.clone();
    v.large.clear();
    assert!(check_complete(&v).is_err());
    // the small sections not run at all
    let mut v = base.clone();
    v.small.clear();
    assert!(check_complete(&v).is_err());
    // an omega-cell missing
    let mut v = base.clone();
    v.large[0].omega_cells = 119;
    assert!(check_complete(&v).is_err());
    // a gate missing, or the gates not run
    let mut v = base.clone();
    v.gate_lines.pop();
    assert!(check_complete(&v).is_err());
    let mut v = base.clone();
    v.gate_lines.clear();
    assert!(check_complete(&v).is_err());
    // the identity not certified
    let mut v = base.clone();
    v.identity_ok = false;
    assert!(check_complete(&v).is_err());
    // the slab list of the stated rule: 363 slabs, as the copy says
    let s = expected_slabs();
    assert_eq!(s.len(), 363);
    assert_eq!(s[0], (2200, 2266));
    assert_eq!(s[362], (98_305_303, 100_000_000));
}

#[test]
fn mesh_and_gate_constants_are_the_stated_ones() {
    for p in [96u32, 128, 256] {
        check_mesh_constants(p).unwrap();
        check_gate_constants(&gates::run(p), p).unwrap();
        // the two ways of writing a stated decimal give the same enclosure
        assert!(same(&spec::SMALL_BOUND.iv(p), &Interval::from_decimal(".45", p).unwrap()));
        assert!(same(&spec::BUDGET_BOUND.iv(p), &Interval::from_decimal(".775658", p).unwrap()));
    }
}

#[test]
fn cover_refuses_a_leaf_record_that_is_not_its_cell() {
    let s = ratio_slabs();
    let mut r = small::run_slab(&s[0], P, &mw()).unwrap();
    // a value below .45 that is not the enclosure of the recorded cell
    r.ranks[2].leaves[0].value = ratio(1, 10, P);
    let e = check_small_slab(&r, P).unwrap_err();
    assert!(e.contains("not the enclosure of its own cell"), "{}", e);
    // the value of the cell at (w_hi, w_hi), recorded with the ends (w_lo, w_hi)
    let mut r = small::run_slab(&s[0], P, &mw()).unwrap();
    let (kl, kh) = (r.ranks[0].k_lo, r.ranks[0].k_hi);
    let lf = &r.ranks[0].leaves[0];
    let v = small::delta_cell(2200, 2266, kl, kh, &lf.wh, &lf.wh, P);
    r.ranks[0].leaves[0].value = v;
    assert!(check_small_slab(&r, P).is_err());
    let mut r = large::run_slab(&s[0], P, &mw()).unwrap();
    r.cells[3].leaves[0].value = ratio(1, 10, P);
    let e = check_large_slab(&r, P).unwrap_err();
    assert!(e.contains("not the enclosure of its own cell"), "{}", e);
}

#[test]
fn the_independent_ceiling_check() {
    // at the mesh's own top it holds; one part in 10^30 lower it fails
    for (n1, k) in [(2266u64, 65u128), (2553, 80), (2266, 1000), (2266, 300000), (1_000_000, 65)] {
        let c1 = ratio(n1 as i64, 100, P);
        let top = w_top(&c1, &int_u128(k, P));
        assert!(ceiling_reached(&top, n1, k, P), "n1 {} k {}", n1, k);
        if top.lt(&Interval::from_i64(8, P)) {
            let lower = (&top - &Interval::from_decimal("1e-30", P).unwrap()).lower();
            assert!(!ceiling_reached(&lower, n1, k, P), "n1 {} k {}", n1, k);
        }
        // the top of rank k + k/1000 is too low for rank k (k >= 1000)
        if k >= 1000 {
            let t2 = w_top(&c1, &int_u128(k + k / 1000, P));
            assert!(!ceiling_reached(&t2, n1, k, P), "n1 {} k {}", n1, k);
        }
    }
    // 8 itself is always enough; a non-point is never
    assert!(ceiling_reached(&Interval::from_i64(8, P), 2266, 65, P));
    assert!(!ceiling_reached(&Interval::from_decimal_bounds("9", "10", P).unwrap(), 2266, 65, P));
    // the integers built apart from num::int_u128
    for k in [0u128, 65, 1263118, 100_000_000_000_000_000_001, (1u128 << 66) + 12345] {
        assert!(same(&exact_int(k, P), &Interval::from_decimal(&k.to_string(), P).unwrap()), "{}", k);
    }
}

#[test]
fn a_gates_only_run_never_closes() {
    for part in [Part::Gates, Part::Small, Part::Large] {
        let mut c = Config::full(P);
        c.part = part;
        c.slab_to = Some(if part == Part::Gates { 363 } else { 3 });
        c.threads = 2;
        assert!(!matches!(run_certificate(&c), Outcome::Closed { .. }), "{:?}", part);
    }
}
