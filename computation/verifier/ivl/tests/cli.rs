//! End-to-end tests of the ivl-eval binary: one output line per input line,
//! outward printing, UNDEFINED, comparisons, and ERROR (never a panic).

use std::io::Write;
use std::process::{Command, Stdio};

fn run(input: &str) -> Vec<String> {
    let mut child = Command::new(env!("CARGO_BIN_EXE_ivl-eval"))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn ivl-eval");
    child.stdin.take().unwrap().write_all(input.as_bytes()).unwrap();
    let out = child.wait_with_output().unwrap();
    assert!(out.status.success(), "exit status {:?}", out.status);
    String::from_utf8(out.stdout).unwrap().lines().map(|s| s.to_string()).collect()
}

fn one(req: &str) -> String {
    let v = run(&format!("{}\n", req));
    assert_eq!(v.len(), 1, "{:?}", v);
    v[0].clone()
}

fn zeros(n: usize) -> String {
    "0".repeat(n)
}

#[test]
fn exact_results_print_as_points() {
    let three = format!("3.{}e+0", zeros(49));
    assert_eq!(one("128 add 1 2"), format!("[{},{}]", three, three));
    let nine = format!("9.{}e+0", zeros(49));
    assert_eq!(one("128 powi [-2,3] 2"), format!("[0,{}]", nine));
    let v120 = format!("1.2{}e+2", zeros(48));
    assert_eq!(one("128 fac 5"), format!("[{},{}]", v120, v120));
    assert_eq!(one("128 sqrt 4"), format!("[2.{}e+0,2.{}e+0]", zeros(49), zeros(49)));
    assert_eq!(one("128 exp 0"), format!("[1.{}e+0,1.{}e+0]", zeros(49), zeros(49)));
    assert_eq!(one("128 hull [1,2] [5,6]"), format!("[1.{}e+0,6.{}e+0]", zeros(49), zeros(49)));
    assert_eq!(one("128 lower [1, 2]"), format!("[1.{}e+0,1.{}e+0]", zeros(49), zeros(49)));
    assert_eq!(one("128 upper [ 1 , 2 ]"), format!("[2.{}e+0,2.{}e+0]", zeros(49), zeros(49)));
    assert_eq!(one("128 neg -.5"), format!("[5.{}e-1,5.{}e-1]", zeros(49), zeros(49)));
}

#[test]
fn inexact_results_are_outward() {
    let r = one("128 div 1 3");
    let (lo, hi) = r.trim_matches(['[', ']']).split_once(',').unwrap();
    assert!(lo.starts_with("3.33333333333333333333333333333") && lo.ends_with("e-1"), "{}", r);
    assert!(hi.starts_with("3.33333333333333333333333333333") && hi.ends_with("e-1"), "{}", r);
    assert_ne!(lo, hi);
    // 50 significant digits each
    assert_eq!(lo.split('e').next().unwrap().replace('.', "").len(), 50);
    let p = one("128 pi");
    assert!(p.starts_with("[3.14159265358979323846264338327"), "{}", p);
    let s = one("128 sin [3.14159265358979323846264338327950288,3.14159265358979323846264338327950289]");
    assert!(s.starts_with("[-") && !s.contains(",-"), "sin near pi must straddle 0: {}", s);
    // log Gamma(1.214) < 0; the decimal is a one-ulp interval, monotone piece
    let g = one("128 lgamma 1.214");
    assert!(g.starts_with("[-8.92971163958452834519") && g.contains(",-8.92971163958452834519"), "{}", g);
    assert!(g.ends_with("e-2]"), "{}", g);
    let e = one("200 exp 1");
    assert!(e.starts_with("[2.71828182845904523536028747135266249775724709369"), "{}", e);
    // atan(1) = pi/4 = 0.78539816339744830961566084581987572104929234984377...
    let a = one("128 atan 1");
    assert!(a.starts_with("[7.853981633974483096156608458198757210") && a.contains(",7.853981633974483096156608458198757210"), "{}", a);
    let (alo, ahi) = a.trim_matches(['[', ']']).split_once(',').unwrap();
    assert_ne!(alo, ahi);
    // an interval straddling 0 maps to [atan(lo), atan(hi)]
    let w = one("128 atan [-1,1]");
    assert!(w.starts_with("[-7.8539816339744830961566") && w.contains(",7.8539816339744830961566"), "{}", w);
    assert_eq!(one("128 atan 0"), "[0,0]");
}

#[test]
fn undefined_cases() {
    for req in [
        "128 div 1 [-1,1]",
        "128 div 1 0",
        "128 sqrt [-1,4]",
        "128 log 0",
        "128 log [-1,1]",
        "128 log1p -1",
        "128 powi [-1,1] -1",
        "128 powr [0,1] [0,1]",
        "128 powr [-1,1] 2",
        "128 lgamma [0,3]",
        "128 lgamma -1",
        "128 exp 1e12",
    ] {
        assert_eq!(one(req), "UNDEFINED", "{}", req);
    }
    assert_eq!(one("128 powr [0,1] 0"), format!("[1.{}e+0,1.{}e+0]", zeros(49), zeros(49)));
}

#[test]
fn comparisons() {
    assert_eq!(one("128 lt 1 2"), "true");
    assert_eq!(one("128 gt 2 1"), "true");
    assert_eq!(one("128 lt [1,2] [2,3]"), "false");
    assert_eq!(one("128 gt [2,3] [1,2]"), "false");
    assert_eq!(one("128 lt [1,3] [2,4]"), "false");
    assert_eq!(one("128 gt [1,3] [2,4]"), "false");
    assert_eq!(one("128 lt .999 1"), "true");
    assert_eq!(one("128 lt 0.1 [0.1,0.2]"), "false");
}

#[test]
fn errors_never_panic() {
    let bad = [
        "",
        "   ",
        "abc add 1 2",
        "1 add 1 2",
        "0 add 1 2",
        "99999999999 add 1 2",
        "128",
        "128 foo 1",
        "128 add 1",
        "128 add 1 2 3",
        "128 add [1,2 3",
        "128 add [1,2,3] 0",
        "128 add [2,1] 0",
        "128 add inf 1",
        "128 add nan 1",
        "128 add 1] 2",
        "128 add [[1,2] 2",
        "128 sqrt 0x10",
        "128 fac -1",
        "128 fac 1.5",
        "128 fac 99999999999999999999999",
        "128 fac 1048577",
        "128 powi 2 1.5",
        "128 powi 2 99999999999999999999",
        "128 pi 1",
        "128 lt 1",
        "128 exp 1e1234567890",
    ];
    let input: String = bad.iter().map(|s| format!("{}\n", s)).collect();
    let out = run(&input);
    assert_eq!(out.len(), bad.len());
    for (req, r) in bad.iter().zip(out.iter()) {
        assert!(r.starts_with("ERROR "), "{:?} -> {:?}", req, r);
    }
}

#[test]
fn one_line_out_per_line_in_and_bad_utf8() {
    let mut child = Command::new(env!("CARGO_BIN_EXE_ivl-eval"))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    {
        let mut stdin = child.stdin.take().unwrap();
        stdin.write_all(b"128 add 1 1\n\xff\xfe\n128 mul 2 3\r\n128 sub 1 1").unwrap();
    }
    let out = child.wait_with_output().unwrap();
    let text = String::from_utf8(out.stdout).unwrap();
    let lines: Vec<&str> = text.lines().collect();
    assert_eq!(lines.len(), 4, "{:?}", lines);
    assert!(lines[0].starts_with("[2."));
    assert!(lines[1].starts_with("ERROR"));
    assert!(lines[2].starts_with("[6."));
    assert_eq!(lines[3], "[0,0]");
}

/// Blanks may not join pieces of a number inside brackets, and a group must
/// be followed by a blank: each of these used to print an interval for a
/// request the parser had misread.
#[test]
fn bracket_blanks_are_strict() {
    for req in [
        "128 add [1 2,30] 0",
        "128 add [1e 5,2e5] 0",
        "128 add [1. 5,2] 0",
        "128 add [- 1,2] 0",
        "128 add [1,2 0] 0",
        "128 add [1,2][3,4]",
        "128 add [1,2]0 1",
        "128 neg [1,2]x",
    ] {
        let r = one(req);
        assert!(r.starts_with("ERROR "), "{:?} -> {:?}", req, r);
    }
    // blanks next to '[', ',' and ']' are still fine
    let want = one("128 add [1,2] [3,4]");
    assert!(want.starts_with("[4.") && want.contains(",6."), "{}", want);
    for req in ["128 add [ 1 , 2 ] [3,4]", "128 add [1, 2] [3 ,4]", "128 add [ 1,2] [3,4 ]", "128 add [1,2]\t[3,4]"] {
        assert_eq!(one(req), want, "{:?}", req);
    }
}

/// max(50, floor(PREC*0.30103)+3) digits, so that a one-ulp error stays
/// visible at high precision.
#[test]
fn digits_grow_with_precision() {
    let ndig = |r: &str| -> usize {
        let (lo, _) = r.trim_matches(['[', ']']).split_once(',').unwrap();
        lo.split('e').next().unwrap().replace(['.', '-'], "").len()
    };
    assert_eq!(ndig(&one("64 div 1 3")), 50);
    assert_eq!(ndig(&one("128 div 1 3")), 50);
    assert_eq!(ndig(&one("166 div 1 3")), 52);
    assert_eq!(ndig(&one("256 div 1 3")), 80);
    assert_eq!(ndig(&one("1000 div 1 3")), 304);
    // at 256 bits the printed lower end of 1/3 is within a tenth of an ulp
    let r = one("256 div 1 3");
    let (lo, hi) = r.trim_matches(['[', ']']).split_once(',').unwrap();
    assert!(lo.starts_with(&format!("3.{}", "3".repeat(70))), "{}", r);
    assert_ne!(lo, hi);
}

#[test]
fn constructors_and_predicates() {
    let z = |n| zeros(n);
    assert_eq!(one("128 int -7"), format!("[-7.{}e+0,-7.{}e+0]", z(49), z(49)));
    assert_eq!(one("2 int 7"), format!("[6.{}e+0,8.{}e+0]", z(49), z(49)));
    let u = one("64 uint 18446744073709551615");
    assert_eq!(u, format!("[1.8446744073709551615{0}e+19,1.8446744073709551615{0}e+19]", z(30)));
    assert_eq!(one("128 ratio -3 4"), format!("[-7.5{}e-1,-7.5{}e-1]", z(48), z(48)));
    let t = one("128 ratio 1 3");
    let (a, b) = t.trim_matches(['[', ']']).split_once(',').unwrap();
    assert!(a.starts_with("3.3333") && b.starts_with("3.3333") && a != b, "{}", t);
    assert_eq!(one("128 ratio 1 0"), "UNDEFINED");
    // -(2^63 - 1) / 2^63 = -0.99999999999999999989157978275144955659925471991300...
    // (exact at 128 bits; the 50-digit printing is outward)
    let r = one("128 ratio 9223372036854775807 -9223372036854775808");
    let pre = format!("-9.{}891579782751449556599254719913", "9".repeat(17));
    assert_eq!(r, format!("[{0}01e-1,{0}00e-1]", pre));
    for (req, want) in [
        ("128 isfinite 1", "true"),
        ("128 isfinite [-1,2]", "true"),
        ("128 isfinite 1e999999999", "false"),
        ("128 has0 [-1,1]", "true"),
        ("128 has0 [0,1]", "true"),
        ("128 has0 [1e-75,1]", "false"),
        ("128 has0 1e999999999", "true"),
        ("128 has0 1e-999999999", "true"),
        ("128 nonzero [-1,1]", "false"),
        ("128 nonzero [-1,-0]", "false"),
        ("128 nonzero -1e-75", "true"),
        ("128 nonzero 1e999999999", "false"),
    ] {
        assert_eq!(one(req), want, "{}", req);
    }
    for bad in ["128 int 1.5", "128 int 99999999999999999999", "128 uint -1", "128 ratio 1", "128 ratio 1 2 3", "128 isfinite"] {
        assert!(one(bad).starts_with("ERROR "), "{}", bad);
    }
}

/// Underflow is a valid enclosure with a 0 endpoint; overflow is UNDEFINED.
#[test]
fn exponent_range() {
    let r = one("128 add 1e-999999999 0");
    assert!(r.starts_with("[0,2.38256490488795107321") && r.ends_with("e-323228497]"), "{}", r);
    let n = one("128 add -1e-999999999 0");
    assert!(n.starts_with("[-2.38256490488795107321") && n.ends_with(",0]"), "{}", n);
    assert_eq!(one("128 add 1e999999999 0"), "UNDEFINED");
    assert_eq!(one("128 add 1e0000000001 0"), one("128 add 10 0"));
}

#[test]
fn version_flag() {
    let out = Command::new(env!("CARGO_BIN_EXE_ivl-eval")).arg("--version").output().unwrap();
    let s = String::from_utf8(out.stdout).unwrap();
    assert!(s.starts_with("ivl-eval ") && s.contains("MPFR 4."), "{}", s);
}
