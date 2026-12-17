//! The parse of the 28 transcripts against the thresholds the copy states (Part L, L.14 items
//! 2, 3, 4; Table L.10.1; the zone constants of L.14 "line 18"; G-T for the zone bands).
//!
//! Every ball is read with a finiteness test (the grammar of `exact::Ball` has no inf/nan), and
//! every comparison is exact on the printed decimal ball [mid - rad, mid + rad].  Where L.14
//! lists something the author's join fails to compare, it is compared here, and the transcript
//! line carries the tag "(repair)".

use crate::domain::{LOW_FILES, LOW_K_FIRST, LOW_K_LAST, LOW_RATIO};
use crate::exact::{balls_in, d, need, refuse, Ball, Dec, Rat, R};
use std::collections::{BTreeMap, BTreeSet};

// ------------------------------------------------------------------------------------------
// small helpers
// ------------------------------------------------------------------------------------------

/// The lines of a transcript: at most one final newline, no empty line, no '\r', no tab.
pub fn lines_of<'a>(text: &'a str, what: &str) -> R<Vec<&'a str>> {
    need(!text.contains('\r') && !text.contains('\t'), || format!("{}: carriage return or tab in the transcript", what))?;
    let body = text.strip_suffix('\n').unwrap_or(text);
    need(!body.is_empty(), || format!("{}: empty transcript", what))?;
    let v: Vec<&str> = body.split('\n').collect();
    for (i, l) in v.iter().enumerate() {
        need(!l.is_empty(), || format!("{}: line {} is empty", what, i + 1))?;
    }
    Ok(v)
}

/// Tokens separated by single blanks; a bracketed ball "[mid +/- rad]" is one token.
pub fn tokens(line: &str, what: &str) -> R<Vec<String>> {
    need(!line.starts_with(' ') && !line.ends_with(' ') && !line.contains("  "), || {
        format!("{}: irregular blanks in {:?}", what, line)
    })?;
    let mut out = Vec::new();
    let mut cur = String::new();
    let mut depth = 0;
    for ch in line.chars() {
        match ch {
            '[' => {
                need(depth == 0, || format!("{}: nested '[' in {:?}", what, line))?;
                depth = 1;
                cur.push(ch);
            }
            ']' => {
                need(depth == 1, || format!("{}: stray ']' in {:?}", what, line))?;
                depth = 0;
                cur.push(ch);
            }
            ' ' if depth == 0 => {
                out.push(std::mem::take(&mut cur));
            }
            _ => cur.push(ch),
        }
    }
    need(depth == 0, || format!("{}: unclosed '[' in {:?}", what, line))?;
    out.push(cur);
    Ok(out)
}

/// A canonical nonnegative integer token (no sign, no leading zero).
pub fn int_tok(t: &str, what: &str) -> R<i64> {
    let ok = !t.is_empty() && t.len() <= 18 && t.bytes().all(|b| b.is_ascii_digit()) && (t == "0" || !t.starts_with('0'));
    need(ok, || format!("{}: {:?} is not a canonical integer", what, t))?;
    Ok(t.parse::<i64>().unwrap())
}

pub fn ball_tok(t: &str, what: &str) -> R<Ball> {
    match Ball::parse(t) {
        Some(b) => Ok(b),
        None => refuse(format!("{}: {:?} is not a finite ball", what, t)),
    }
}

pub fn rat_tok(t: &str, what: &str) -> R<Rat> {
    match Rat::parse_canonical(t) {
        Some(r) => Ok(r),
        None => refuse(format!("{}: {:?} is not a canonical fraction", what, t)),
    }
}

fn word(toks: &[String], i: usize, w: &str, what: &str) -> R<()> {
    need(toks[i] == w, || format!("{}: token {} is {:?}, expected {:?}", what, i + 1, toks[i], w))
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Rel {
    Below,
    Above,
}

/// The least slack of the ball gates decided so far (exact), with the gate's label, and the
/// number of gates seen.
#[derive(Default, Clone, Debug)]
pub struct Least {
    pub v: Option<(Dec, String)>,
    pub gates: usize,
}

impl Least {
    pub fn see(&mut self, slack: &Dec, label: &str) {
        self.gates += 1;
        if self.v.as_ref().map_or(true, |(x, _)| slack.lt(x)) {
            self.v = Some((slack.clone(), label.to_string()));
        }
    }
}

/// One gate: the ball must lie certainly below (or above) the threshold.  Logged with the
/// deciding end and the slack (the slack is printed truncated, for reading only).
pub fn gate(log: &mut Vec<String>, least: &mut Least, label: &str, b: &Ball, rel: Rel, thr: &Dec) -> R<Dec> {
    let (ok, end, slack, sym) = match rel {
        Rel::Below => {
            let hi = b.hi();
            (b.below(thr), hi.clone(), thr.sub(&hi), "<")
        }
        Rel::Above => {
            let lo = b.lo();
            (b.above(thr), lo.clone(), lo.sub(thr), ">")
        }
    };
    need(ok, || {
        format!(
            "gate NOT certified: {} = {} has {} end {} which is not {} {}",
            label,
            b.text,
            if rel == Rel::Below { "upper" } else { "lower" },
            end,
            sym,
            thr
        )
    })?;
    log.push(format!(
        "  {:<44} {}  {} end {} {} {}   slack {}",
        label,
        b.text,
        if rel == Rel::Below { "upper" } else { "lower" },
        end.approx(12),
        sym,
        thr,
        slack.approx(4)
    ));
    least.see(&slack, label);
    Ok(slack)
}

// ------------------------------------------------------------------------------------------
// L.14 item 2: the three low-rank transcripts
// ------------------------------------------------------------------------------------------

/// J_k of K-T (L.5): 0 at k = 3, 4; 1 at 5..9; 2 at 10..64.
pub fn j_k(k: i64) -> i64 {
    if k < 5 {
        0
    } else if k < 10 {
        1
    } else {
        2
    }
}

pub fn lowranks(texts: &BTreeMap<String, String>, log: &mut Vec<String>, least: &mut Least) -> R<(BTreeSet<i64>, usize)> {
    let mut ncmp = 0usize;
    // the files, their ranks and the ratio are stated in domain.rs
    let files = LOW_FILES;
    let mut seen = BTreeSet::new();
    let (mut worst_ball, mut worst_cm): (Option<(Dec, String)>, Option<(Dec, String)>) = (None, None);
    let (thr_ball, thr_cm) = (d("0.999"), d("0.99"));
    for (tag, k0, k1) in files.iter() {
        let what = format!("{}", tag);
        let lines = lines_of(&texts[*tag], &what)?;
        let mut here = BTreeSet::new();
        for (li, line) in lines.iter().enumerate() {
            let w = format!("{} line {}", tag, li + 1);
            let t = tokens(line, &w)?;
            need(t.len() == 16, || format!("{}: {} tokens, expected 16 in {:?}", w, t.len(), line))?;
            word(&t, 0, "rank", &w)?;
            word(&t, 2, "c>=", &w)?;
            word(&t, 4, "forward-count", &w)?;
            word(&t, 6, "count-max", &w)?;
            word(&t, 8, "forward", &w)?;
            word(&t, 12, "reverse", &w)?;
            let k = int_tok(&t[1], &w)?;
            need(seen.insert(k), || format!("{}: rank {} appears twice", w, k))?;
            here.insert(k);
            let ratio = int_tok(&t[3], &w)?;
            need(ratio == LOW_RATIO, || format!("{}: rank {} prints c>= {}, expected {}", w, k, ratio, LOW_RATIO))?;
            let fc = int_tok(&t[5], &w)?;
            need(fc == j_k(k), || format!("{}: rank {} forward-count {} but J_k = {}", w, k, fc, j_k(k)))?;
            // count-max: the literal 0 exactly when J_k = 0, else a ball < .99
            if j_k(k) == 0 {
                need(t[7] == "0", || format!("{}: rank {} has J_k = 0, count-max must be the literal 0, got {:?} (repair)", w, k, t[7]))?;
            } else {
                need(t[7] != "0", || {
                    format!("{}: rank {} has J_k = {} >= 1 but prints count-max 0 (L.14)", w, k, j_k(k))
                })?;
                let b = ball_tok(&t[7], &w)?;
                need(b.below(&thr_cm), || format!("{}: rank {} count-max {} not certainly below .99", w, k, b.text))?;
                ncmp += 1;
                let hi = b.hi();
                least.see(&thr_cm.sub(&hi), &format!("low-rank count-max at rank {}", k));
                if worst_cm.as_ref().map_or(true, |(x, _)| hi.gt(x)) {
                    worst_cm = Some((hi, format!("rank {}", k)));
                }
            }
            for (side, a) in [("forward", 9usize), ("reverse", 13usize)] {
                let leaves = int_tok(&t[a], &w)?;
                let depth = int_tok(&t[a + 1], &w)?;
                need(leaves > 0, || format!("{}: rank {} {} leaves {} not positive", w, k, side, leaves))?;
                need(depth > 0, || format!("{}: rank {} {} depth {} not positive (repair: depth read)", w, k, side, depth))?;
                let b = ball_tok(&t[a + 2], &w)?;
                need(b.below(&thr_ball), || format!("{}: rank {} {} ball {} not certainly below .999", w, k, side, b.text))?;
                ncmp += 1;
                let hi = b.hi();
                least.see(&thr_ball.sub(&hi), &format!("low-rank {} ball at rank {}", side, k));
                if worst_ball.as_ref().map_or(true, |(x, _)| hi.gt(x)) {
                    worst_ball = Some((hi, format!("rank {} {}", k, side)));
                }
            }
        }
        let want: BTreeSet<i64> = (*k0..=*k1).collect();
        need(here == want, || format!("{}: holds ranks {:?}, its command names {}..{}", tag, here, k0, k1))?;
        log.push(format!("  {:<12} ranks {}..{}: {} lines, every line parsed", tag, k0, k1, lines.len()));
    }
    let want: BTreeSet<i64> = (LOW_K_FIRST..=LOW_K_LAST).collect();
    need(seen == want, || format!("low ranks: the set of ranks is not exactly {}..{}", LOW_K_FIRST, LOW_K_LAST))?;
    let (wb, wbat) = worst_ball.unwrap();
    let (wc, wcat) = worst_cm.unwrap();
    log.push(format!(
        "  low-rank balls: largest upper end {} at {} < 0.999 (slack {}); largest count-max upper end {} at {} < 0.99 (slack {})",
        wb.approx(10),
        wbat,
        thr_ball.sub(&wb).approx(4),
        wc.approx(10),
        wcat,
        thr_cm.sub(&wc).approx(4)
    ));
    log.push("  J_k rule (0 at k<5, 1 at k<10, 2 otherwise) holds at all 62 ranks; count-max is the literal 0 exactly at ranks 3 and 4 (repair)".into());
    Ok((seen, ncmp))
}

// ------------------------------------------------------------------------------------------
// L.14 item 3: the eleven scalar transcripts
// ------------------------------------------------------------------------------------------

pub struct DensityRegion {
    pub c_den: i64,
    pub d_den: i64,
}

/// The counting leaves "<text> <token> <integers>" of lines 3.. (L.14 item 3).
fn counting_leaves(tag: &str, lines: &[&str], log: &mut Vec<String>) -> R<()> {
    let mut pool: BTreeMap<&str, Vec<i64>> = BTreeMap::new();
    let mut nleaf = 0;
    for (i, line) in lines.iter().enumerate().skip(2) {
        let w = format!("{} line {}", tag, i + 1);
        if line.starts_with("control") {
            // Not compared with anything (the copy gives no threshold); its balls, if any,
            // must still be finite balls (repair: the line is read, not skipped blindly).
            let b = balls_in(line, &w)?;
            log.push(format!("  {:<44} {:?} read, {} ball(s), no threshold stated in the copy", format!("{} control line", tag), line, b.len()));
            continue;
        }
        let t = tokens(line, &w)?;
        let mut j = t.len();
        while j > 0 && !t[j - 1].is_empty() && t[j - 1].bytes().all(|b| b.is_ascii_digit()) {
            j -= 1;
        }
        need(j < t.len(), || format!("{}: no integers at the end of {:?}", w, line))?;
        need(j >= 2, || format!("{}: no text before the token in {:?}", w, line))?;
        let tok = t[j - 1].as_str();
        need(tok == "True" || tok == "False", || format!("{}: token {:?} is not True or False in {:?}", w, tok, line))?;
        need(!line.contains('['), || format!("{}: a counting-leaf line holds a ball: {:?}", w, line))?;
        for s in &t[j..] {
            let v = int_tok(s, &w)?;
            pool.entry(if tok == "True" { "True" } else { "False" }).or_default().push(v);
        }
        nleaf += 1;
    }
    need(nleaf >= 1, || format!("{}: no counting-leaf line", tag))?;
    for tok in ["False", "True"] {
        let v = pool.get(tok).cloned().unwrap_or_default();
        need(v.len() == 3, || format!("{}: token {} pools {} integers, expected exactly 3 (both orientations required)", tag, tok, v.len()))?;
        need(v.iter().all(|&x| x > 0), || format!("{}: token {} pools a non-positive integer {:?}", tag, tok, v))?;
        log.push(format!("  {:<44} {} leaves {:?} (three, all positive)", format!("{} orientation", tag), tok, v));
    }
    Ok(())
}

pub fn scalars(texts: &BTreeMap<String, String>, log: &mut Vec<String>, least: &mut Least) -> R<DensityRegion> {
    // count-low, count-five, count-four, count-extension, count-high (L.14 item 3).
    // (tag, mass lower, mass upper (count-low only), prefactor upper, line-2 upper)
    let counting: [(&str, &str, Option<&str>, &str, &str); 5] = [
        ("count-low", "0", Some("0.425"), "3.05", "0.853"),
        ("count-five", "0.37", None, "1.57", "0.852"),
        ("count-four", "0.37", None, "1.4", "0.778"),
        ("count-extension", "0.37", None, "1.4", "0.866"),
        ("count-high", "0.37", None, "1.4", "0.866"),
    ];
    for (tag, mlo, mhi, pre, l2) in counting.iter() {
        let lines = lines_of(&texts[*tag], tag)?;
        need(lines.len() >= 3, || format!("{}: {} lines, at least 3 needed", tag, lines.len()))?;
        let b1 = balls_in(lines[0], &format!("{} line 1", tag))?;
        need(b1.len() == 2, || format!("{} line 1: {} balls, expected exactly 2 (mass, prefactor)", tag, b1.len()))?;
        gate(log, least, &format!("{} mass", tag), &b1[0], Rel::Above, &d(mlo))?;
        if let Some(h) = mhi {
            gate(log, least, &format!("{} mass", tag), &b1[0], Rel::Below, &d(h))?;
        }
        gate(log, least, &format!("{} prefactor", tag), &b1[1], Rel::Below, &d(pre))?;
        let b2 = balls_in(lines[1], &format!("{} line 2", tag))?;
        need(b2.len() == 1, || format!("{} line 2: {} balls, expected exactly 1", tag, b2.len()))?;
        gate(log, least, &format!("{} line 2 (large-index budget)", tag), &b2[0], Rel::Below, &d(l2))?;
        counting_leaves(tag, &lines, log)?;
    }

    // count-infinite: exactly three balls in the whole transcript.
    {
        let tag = "count-infinite";
        lines_of(&texts[tag], tag)?;
        let b = balls_in(&texts[tag], tag)?;
        need(b.len() == 3, || format!("{}: {} balls, expected exactly 3", tag, b.len()))?;
        gate(log, least, "count-infinite mass", &b[0], Rel::Above, &d("0.39"))?;
        gate(log, least, "count-infinite prefactor", &b[1], Rel::Below, &d("1.4"))?;
        gate(log, least, "count-infinite cost", &b[2], Rel::Below, &d("0.921"))?;
    }

    // endpoint: first line exactly six balls; BOTH upper gaps compared (repair of line 158).
    {
        let tag = "endpoint";
        let lines = lines_of(&texts[tag], tag)?;
        let b = balls_in(lines[0], "endpoint line 1")?;
        need(b.len() == 6, || format!("endpoint line 1: {} balls, expected exactly 6", b.len()))?;
        gate(log, least, "endpoint upper gap", &b[0], Rel::Above, &d("2.6"))?;
        gate(log, least, "endpoint second upper gap 'small' (repair)", &b[1], Rel::Above, &d("2.6"))?;
        // The copy (L.14) gives small = 2743/990 exactly; the printed ball must contain it.
        let (lo, hi) = (scale(&b[1].lo(), 990), scale(&b[1].hi(), 990));
        need(!lo.gt(&Dec::from_i64(2743)) && !hi.lt(&Dec::from_i64(2743)), || {
            format!("endpoint: the ball of 'small' {} does not contain 2743/990, the copy's exact value", b[1].text)
        })?;
        log.push(format!("  {:<44} contains 2743/990 = 2.770707..., the copy's closed form (L.14)", "endpoint 'small'"));
        gate(log, least, "endpoint lower gap", &b[2], Rel::Above, &d("3.65"))?;
        gate(log, least, "endpoint nonzero tail", &b[3], Rel::Below, &d("0.941"))?;
        gate(log, least, "endpoint zero term", &b[4], Rel::Above, &Dec::zero())?;
        gate(log, least, "endpoint total", &b[5], Rel::Below, &d("0.967"))?;
        for (i, l) in lines.iter().enumerate().skip(1) {
            need(l.starts_with("control"), || format!("endpoint line {}: a later line must be a control line, got {:?}", i + 1, l))?;
            let cb = balls_in(l, &format!("endpoint line {}", i + 1))?;
            log.push(format!("  {:<44} {:?}: {} finite ball(s), no threshold stated in the copy", "endpoint control line", l, cb.len()));
        }
    }

    // zone-radial: exactly two lines.
    {
        let tag = "zone-radial";
        let lines = lines_of(&texts[tag], tag)?;
        need(lines.len() == 2, || format!("zone-radial: {} lines, expected exactly 2", lines.len()))?;
        for (i, (a, b, thr)) in [("6", "9", "0.44"), ("9", "22", "0.30")].iter().enumerate() {
            let w = format!("zone-radial line {}", i + 1);
            let t = tokens(lines[i], &w)?;
            need(t.len() == 5, || format!("{}: {} tokens, expected 5", w, t.len()))?;
            word(&t, 0, "radial", &w)?;
            word(&t, 1, a, &w)?;
            word(&t, 2, b, &w)?;
            let cnt = int_tok(&t[3], &w)?;
            need(cnt > 0, || format!("{}: count {} not positive", w, cnt))?;
            let ball = ball_tok(&t[4], &w)?;
            gate(log, least, &format!("zone-radial {} {} (count {})", a, b, cnt), &ball, Rel::Below, &d(thr))?;
        }
    }

    // sparse: the single line; the budget ball is read with a finiteness test (repair).
    {
        let tag = "sparse";
        let lines = lines_of(&texts[tag], tag)?;
        need(lines.len() == 1, || format!("sparse: {} lines, expected exactly 1", lines.len()))?;
        let t = tokens(lines[0], "sparse")?;
        need(t.len() == 7, || format!("sparse: {} tokens, expected 7", t.len()))?;
        word(&t, 0, "high", "sparse")?;
        word(&t, 1, "sections", "sparse")?;
        word(&t, 2, "leaves", "sparse")?;
        word(&t, 5, "budget", "sparse")?;
        let (c1, c2) = (int_tok(&t[3], "sparse")?, int_tok(&t[4], "sparse")?);
        need(c1 > 0 && c2 > 0, || format!("sparse: leaf counts {} {} not both positive", c1, c2))?;
        let b = ball_tok(&t[6], "sparse")?;
        gate(log, least, &format!("sparse budget (leaves {} {})", c1, c2), &b, Rel::Below, &d("0.775658"))?;
    }

    // density: two lines, three balls each, and the density region.
    let region;
    {
        let tag = "density";
        let lines = lines_of(&texts[tag], tag)?;
        need(lines.len() == 2, || format!("density: {} lines, expected exactly 2", lines.len()))?;
        let b = balls_in(lines[0], "density line 1")?;
        need(b.len() == 3, || format!("density line 1: {} balls, expected 3", b.len()))?;
        gate(log, least, "density M0", &b[0], Rel::Below, &d("1.237768"))?;
        gate(log, least, "density M1", &b[1], Rel::Below, &d("5.381968"))?;
        gate(log, least, "density other", &b[2], Rel::Below, &d("0.087358"))?;
        let b = balls_in(lines[1], "density line 2")?;
        need(b.len() == 3, || format!("density line 2: {} balls, expected 3", b.len()))?;
        gate(log, least, "density phase", &b[0], Rel::Below, &d("0.82409"))?;
        gate(log, least, "density local error", &b[1], Rel::Below, &d("0.42875"))?;
        gate(log, least, "density margin before remote terms", &b[2], Rel::Above, &d("0.02093"))?;
        // the region "c>=<c>, n>=<d> c^2," at the start of the last line
        let l = lines[1];
        let rest = match l.strip_prefix("c>=") {
            Some(r) => r,
            None => return refuse(format!("density line 2 does not begin with \"c>=\": {:?}", l)),
        };
        let i = rest.find(", n>=").ok_or_else(|| crate::exact::Refuse(format!("density region: no \", n>=\" in {:?}", l)))?;
        let c_den = int_tok(&rest[..i], "density region c")?;
        let rest2 = &rest[i + 5..];
        let j = rest2.find(" c^2,").ok_or_else(|| crate::exact::Refuse(format!("density region: no \" c^2,\" in {:?}", l)))?;
        let d_den = int_tok(&rest2[..j], "density region n")?;
        need(c_den > 0 && d_den > 0, || format!("density region ({}, {}) not positive", c_den, d_den))?;
        // the region must be the one H-T states, c >= 8 and n >= 900 c^2
        need(c_den == 8 && d_den == 900, || {
            format!("density region c>={}, n>={} c^2 is not H-T's c>=8, n>=900 c^2 (repair)", c_den, d_den)
        })?;
        log.push(format!(
            "  {:<44} c>={}, n>={} c^2 read; equal to H-T's typed region (8, 900) (repair: the author's join tests positivity only)",
            "density region", c_den, d_den
        ));
        region = DensityRegion { c_den, d_den };
    }

    // density-tail: exactly three balls.
    {
        let tag = "density-tail";
        lines_of(&texts[tag], tag)?;
        let b = balls_in(&texts[tag], tag)?;
        need(b.len() == 3, || format!("density-tail: {} balls, expected exactly 3", b.len()))?;
        gate(log, least, "density-tail rate 1", &b[0], Rel::Below, &d("-0.19468"))?;
        gate(log, least, "density-tail rate 2", &b[1], Rel::Below, &d("-0.10526"))?;
        gate(log, least, "density-tail rate 3", &b[2], Rel::Below, &d("-0.1"))?;
    }
    Ok(region)
}

pub fn scale(x: &Dec, m: i64) -> Dec {
    // exact product of a decimal by a small positive integer (binary method: doubling and adding)
    let mut acc = Dec::zero();
    let mut base = x.clone();
    let mut k = m;
    while k > 0 {
        if k & 1 == 1 {
            acc = acc.add(&base);
        }
        base = base.add(&base);
        k >>= 1;
    }
    acc
}

// ------------------------------------------------------------------------------------------
// L.14 item 4: prisms and zones; the tables T_f and T_r
// ------------------------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct Owner {
    pub name: String,
    pub lo: Rat,
    pub hi: Rat,
    pub floor: i64,
    pub top: Option<i64>, // None: no rank ceiling (a prism)
}

pub struct Tables {
    pub fwd: Vec<Owner>,
    pub rev: Vec<Owner>,
    /// the ratio cells of each prism, as read (for the cover check of `cover_check.rs`)
    pub tilings: Vec<Tiling>,
}

/// The ratio cells [a, b] of one prism, and its band [lo, hi].
#[derive(Clone, Debug)]
pub struct Tiling {
    pub name: String,
    pub lo: Rat,
    pub hi: Rat,
    pub cells: Vec<(Rat, Rat)>,
}

// Table L.10.1 (PRISMS) and the signed rectangles of G-T (ZONES) are stated in domain.rs.
pub use crate::domain::{PRISMS, ZONES};

/// lambda_0 at the left end of a band (L.7): 8 if c < 4, 5 if c < 11/2, else 4.
pub fn cap(c_lo: &Rat) -> R<i64> {
    Ok(if c_lo.lt(&Rat::int(4))? {
        8
    } else if c_lo.lt(&Rat::new(11, 2)?)? {
        5
    } else {
        4
    })
}

pub fn domains(texts: &BTreeMap<String, String>, log: &mut Vec<String>, least: &mut Least) -> R<Tables> {
    let mut fwd = Vec::new();
    let mut rev = Vec::new();
    let mut tilings = Vec::new();
    for (tag, blo, bhi, floor, tlo, thi, leaves, margin, depth) in PRISMS.iter() {
        let key = format!("prism-{}", tag);
        let lines = lines_of(&texts[&key], &key)?;
        need(lines.len() >= 2, || format!("{}: {} lines, at least one ratio cell and the last line needed", key, lines.len()))?;
        // the last line
        let w = format!("{} last line", key);
        let t = tokens(lines[lines.len() - 1], &w)?;
        need(t.len() == 20, || format!("{}: {} tokens, expected 20", w, t.len()))?;
        for (i, s) in [(0, "ratio"), (3, "ranks"), (4, ">="), (6, "scaled"), (7, "radii"), (10, "cells"), (12, "depth"), (14, "least"), (15, "lower"), (17, "greatest"), (18, "upper")] {
            word(&t, i, s, &w)?;
        }
        let lo = rat_tok(&t[1], &w)?;
        let hi = rat_tok(&t[2], &w)?;
        let fl = int_tok(&t[5], &w)?;
        let tl = rat_tok(&t[8], &w)?;
        let th = rat_tok(&t[9], &w)?;
        let lv = int_tok(&t[11], &w)?;
        let dp = int_tok(&t[13], &w)?;
        let least_ball = ball_tok(&t[16], &w)?;
        let _greatest = ball_tok(&t[19], &w)?; // finite by the grammar
        let (tlo_r, thi_r) = (Rat::parse_canonical(tlo).unwrap(), Rat::parse_canonical(thi).unwrap());
        need(lo == Rat::parse_canonical(blo).unwrap() && hi == Rat::parse_canonical(bhi).unwrap(), || {
            format!("{}: band [{}, {}] is not the typed [{}, {}]", key, lo, hi, blo, bhi)
        })?;
        need(fl == *floor, || format!("{}: rank floor {} is not the typed {}", key, fl, floor))?;
        need(lv == *leaves, || format!("{}: {} leaves, typed {}", key, lv, leaves))?;
        need(tl == tlo_r && th == thi_r, || format!("{}: radii [{}, {}] are not Table L.10.1's [{}, {}] (repair: compared)", key, tl, th, tlo, thi))?;
        need(dp == *depth, || format!("{}: depth {} is not the copy's {} (L.10)", key, dp, depth))?;
        need(lo.lt(&hi)?, || format!("{}: band [{}, {}] empty", key, lo, hi))?;
        gate(log, least, &format!("prism {} least lower bound on M", tag), &least_ball, Rel::Above, &d(margin))?;
        // the ratio cells tile the band from left to right
        let mut at = lo;
        let mut sum = 0i64;
        let mut cells = Vec::new();
        for (i, line) in lines[..lines.len() - 1].iter().enumerate() {
            let w = format!("{} line {}", key, i + 1);
            let c = tokens(line, &w)?;
            need(c.len() == 6, || format!("{}: {} tokens, expected 6", w, c.len()))?;
            word(&c, 0, "ratio", &w)?;
            word(&c, 1, "cell", &w)?;
            word(&c, 4, "leaves", &w)?;
            let a = rat_tok(&c[2], &w)?;
            let b = rat_tok(&c[3], &w)?;
            let n = int_tok(&c[5], &w)?;
            need(a == at, || format!("{}: cell starts at {}, the previous cell ended at {}", w, a, at))?;
            need(a.lt(&b)?, || format!("{}: cell [{}, {}] empty", w, a, b))?;
            need(n > 0, || format!("{}: cell leaf count {} not positive", w, n))?;
            // checked: leaf counts of 18 digits must refuse, not overflow
            sum = match sum.checked_add(n) {
                Some(v) => v,
                None => return refuse(format!("{}: the cell leaf counts overflow a 64-bit sum", key)),
            };
            cells.push((a, b));
            at = b;
        }
        need(at == hi, || format!("{}: cells end at {}, the band at {}", key, at, hi))?;
        need(sum == *leaves, || format!("{}: cell leaves sum to {}, typed {}", key, sum, leaves))?;
        // the radius against the curvature cap at the left end (L.7, L.8)
        let cp = cap(&lo)?;
        let capr = Rat::int(cp);
        need(tl.le(&Rat::int(0))? && Rat::int(0).lt(&th)?, || format!("{}: radii [{}, {}] do not straddle 0 as required", key, tl, th))?;
        need(capr.le(&th.mul(&th)?)?, || format!("{}: t_hi^2 = {} below the cap {}", key, th.mul(&th).unwrap(), cp))?;
        let two_sided = if tl.is_zero() {
            need(*tag == "forward", || format!("{}: t_lo = 0 is allowed for the forward prism only", key))?;
            false
        } else {
            need(*tag != "forward", || format!("{}: the forward prism must have t_lo = 0", key))?;
            need(capr.le(&tl.mul(&tl)?)?, || format!("{}: t_lo^2 = {} below the cap {}", key, tl.mul(&tl).unwrap(), cp))?;
            true
        };
        log.push(format!(
            "  {:<44} band [{}, {}] floor {} radii [{}, {}] cap {} t_hi^2 = {} >= {}; {} cells tile the band, {} leaves; depth {}; {}",
            format!("prism {}", tag),
            lo,
            hi,
            fl,
            tl,
            th,
            cp,
            th.mul(&th)?,
            cp,
            lines.len() - 1,
            sum,
            dp,
            if two_sided { "both halves" } else { "forward half only" }
        ));
        tilings.push(Tiling { name: format!("prism {}", tag), lo, hi, cells });
        let o = Owner { name: format!("prism {}", tag), lo, hi, floor: fl, top: None };
        fwd.push(o.clone());
        if two_sided {
            rev.push(o);
        }
    }
    for (tag, blo, bhi, first, last, revonly, leaves, margin) in ZONES.iter() {
        let key = format!("zone-{}", tag);
        let lines = lines_of(&texts[&key], &key)?;
        need(lines.len() == 1, || format!("{}: {} lines, expected exactly 1", key, lines.len()))?;
        let t = tokens(lines[0], &key)?;
        need(t.len() == 13, || format!("{}: {} tokens, expected 13", key, t.len()))?;
        for (i, s) in [(0, "signed"), (1, "boxes"), (6, "reverse"), (7, "only"), (9, "leaves"), (11, "minimum")] {
            word(&t, i, s, &key)?;
        }
        let lo = rat_tok(&t[2], &key)?;
        let hi = rat_tok(&t[3], &key)?;
        let f = int_tok(&t[4], &key)?;
        let l = int_tok(&t[5], &key)?;
        need(t[8] == "True" || t[8] == "False", || format!("{}: orientation token {:?} is not exactly True or False", key, t[8]))?;
        let ro = t[8] == "True";
        let lv = int_tok(&t[10], &key)?;
        let b = ball_tok(&t[12], &key)?;
        need(lv == *leaves, || format!("{}: {} leaves, typed {}", key, lv, leaves))?;
        gate(log, least, &format!("zone {} signed minimum", tag), &b, Rel::Above, &d(margin))?;
        // band, ranks and token against the typed G-T values
        need(lo == Rat::parse_canonical(blo).unwrap() && hi == Rat::parse_canonical(bhi).unwrap(), || {
            format!("{}: band [{}, {}] is not G-T's [{}, {}] (repair)", key, lo, hi, blo, bhi)
        })?;
        need(f == *first && l == *last, || format!("{}: ranks {}..{} are not G-T's {}..{} (repair)", key, f, l, first, last))?;
        need(ro == *revonly, || format!("{}: 'reverse only {}' is not G-T's {} (repair)", key, t[8], revonly))?;
        need(lo.lt(&hi)?, || format!("{}: band [{}, {}] empty (repair)", key, lo, hi))?;
        need(f <= l, || format!("{}: first rank {} above last rank {} (repair)", key, f, l))?;
        // lambda_0 = 4 on the whole band (left end >= 11/2), so a remaining node has lambda < 4,
        // inside G-T's lambda <= 4 (L.8).  The zone's own lambda width is not in any transcript.
        need(Rat::new(11, 2)?.le(&lo)?, || format!("{}: band starts at {} < 11/2, where lambda_0 > 4 (repair)", key, lo))?;
        log.push(format!(
            "  {:<44} band [{}, {}] ranks {}..{} reverse only {}: equal to G-T (repair); {} leaves; lambda_0 = 4 on the band",
            format!("zone {}", tag),
            lo,
            hi,
            f,
            l,
            t[8],
            lv
        ));
        let o = Owner { name: format!("zone {}", tag), lo, hi, floor: f, top: Some(l) };
        rev.push(o.clone());
        if !ro {
            fwd.push(o);
        }
    }
    Ok(Tables { fwd, rev, tilings })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn base_texts() -> BTreeMap<String, String> {
        let mut m = BTreeMap::new();
        m.insert("zone-radial".into(), "radial 6 9 2304 [0.3925228593 +/- 7.41e-12]\nradial 9 22 9984 [0.06979488495 +/- 3.56e-12]\n".into());
        m
    }

    /// K-P2: the least slack is the least of all gates seen, wherever it comes in the order.
    #[test]
    fn least_is_the_least_slack_not_the_last_or_the_greatest() {
        let mut l = Least::default();
        for (s, lab) in [("0.5", "a"), ("0.000001", "b"), ("3", "c"), ("0.25", "d")] {
            l.see(&d(s), lab);
        }
        let (v, lab) = l.v.clone().unwrap();
        assert_eq!(lab, "b");
        assert!(!v.lt(&d("0.000001")) && !d("0.000001").lt(&v));
        assert_eq!(l.gates, 4);
        // the first gate is the least
        let mut m = Least::default();
        m.see(&d("1e-12"), "first");
        m.see(&d("2"), "second");
        assert_eq!(m.v.unwrap().1, "first");
    }

    #[test]
    fn tokens_group_balls() {
        let t = tokens("rank 5 c>= 22 count-max [0.28950190 +/- 4.44e-9] x", "t").unwrap();
        assert_eq!(t.len(), 7);
        assert_eq!(t[5], "[0.28950190 +/- 4.44e-9]");
        assert!(tokens("a  b", "t").is_err());
        assert!(tokens(" a", "t").is_err());
        assert!(tokens("a [1 +/- 2", "t").is_err());
    }

    #[test]
    fn lowrank_count_max_zero_refused_at_jk1() {
        // count-max 0 at rank 5 (J_5 = 1)
        let good = "rank 5 c>= 22 forward-count 1 count-max [0.28950190 +/- 4.44e-9] forward 6 4 [0.52119345 +/- 1.96e-9] reverse 5 4 [0.0085265570 +/- 4.21e-11]";
        let bad = "rank 5 c>= 22 forward-count 1 count-max 0 forward 6 4 [0.52119345 +/- 1.96e-9] reverse 5 4 [0.0085265570 +/- 4.21e-11]";
        let mut m = BTreeMap::new();
        let mk = |l5: &str| {
            let mut s = String::new();
            for k in 3..=23 {
                if k == 5 {
                    s.push_str(l5);
                } else if k < 5 {
                    s.push_str(&format!("rank {} c>= 22 forward-count 0 count-max 0 forward 7 3 [0.5 +/- 1e-9] reverse 4 3 [0.06 +/- 1e-9]", k));
                } else {
                    s.push_str(&format!("rank {} c>= 22 forward-count {} count-max [0.2 +/- 1e-9] forward 7 3 [0.5 +/- 1e-9] reverse 4 3 [0.06 +/- 1e-9]", k, j_k(k)));
                }
                s.push('\n');
            }
            s
        };
        let rest = |a: i64, b: i64| {
            let mut s = String::new();
            for k in a..=b {
                s.push_str(&format!("rank {} c>= 22 forward-count 2 count-max [0.2 +/- 1e-9] forward 7 3 [0.5 +/- 1e-9] reverse 4 3 [0.06 +/- 1e-9]\n", k));
            }
            s
        };
        m.insert("low-24-45".to_string(), rest(24, 45));
        m.insert("low-46-64".to_string(), rest(46, 64));
        m.insert("low-3-23".to_string(), mk(good));
        assert_eq!(lowranks(&m, &mut vec![], &mut Least::default()).unwrap().1, 62 * 2 + 60);
        m.insert("low-3-23".to_string(), mk(bad));
        let e = lowranks(&m, &mut vec![], &mut Least::default()).err().unwrap();
        assert!(e.0.contains("prints count-max 0"), "{}", e.0);
        // an infinite ball is refused by the grammar (L.14, lines 46/57/71/166)
        m.insert("low-3-23".to_string(), mk(&good.replace("[0.52119345 +/- 1.96e-9]", "[-inf +/- 0]")));
        assert!(lowranks(&m, &mut vec![], &mut Least::default()).is_err());
    }

    #[test]
    fn zone_radial_parses() {
        let m = base_texts();
        let lines = lines_of(&m["zone-radial"], "z").unwrap();
        assert_eq!(lines.len(), 2);
    }

    #[test]
    fn counting_leaves_need_both_tokens() {
        let mut log = vec![];
        let ok = ["a [1 +/- 0]", "b", "x y False 1 2 3", "x y True 4 5 6"];
        assert!(counting_leaves("t", &ok, &mut log).is_ok());
        let one = ["a", "b", "x y False 1 2 3"];
        assert!(counting_leaves("t", &one, &mut log).is_err());
        let four = ["a", "b", "x False 1 2 3 4", "x True 4 5 6"];
        assert!(counting_leaves("t", &four, &mut log).is_err());
        let zero = ["a", "b", "x False 1 0 3", "x True 4 5 6"];
        assert!(counting_leaves("t", &zero, &mut log).is_err());
        let split = ["a", "b", "x False 1", "y False 2", "z False 3", "x True 4 5 6", "control anything"];
        assert!(counting_leaves("t", &split, &mut log).is_ok());
    }
}
