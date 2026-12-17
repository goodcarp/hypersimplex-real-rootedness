//! The row tests and strip tests of the four machine files (L.12, L.13, L.14 item 6), on the
//! first sign table `data/machine/` (columns in its docstring:
//! k,n,D,certified,grid_bad,margin_floor,margin_at_j,max_prec_bits,engine_digest,source).
//!
//! Repairs of L.14: the `certified` flag, `grid_bad` and the engine digest are tested on every
//! row of every file (the export carries them in all four files); a missing pair of the fourth
//! strip must lie in the copy's A_as (L.13 table, typed here), which the author's join never
//! checks. Whether missing pairs are then accepted as the hypothesis (Hyp-3)
//! is decided by the mode (app.rs): the default refuses any missing pair;
//! only `--allow-assumed` accepts them, and then the run is conditional and exits 3.

use crate::exact::{need, refuse, Dec, R};
use crate::transcripts::int_tok;
use std::collections::{BTreeMap, BTreeSet, HashSet};

pub const ENGINE_DIGEST: &str = "67f9f88881038ebb";
pub const HEADER: &str = "k,n,D,certified,grid_bad,margin_floor,margin_at_j,max_prec_bits,engine_digest,source";

/// L.13: the least size n_*(k) of the assumed block at ranks 111..128 (block n_*(k)..22k-1),
/// and its number of pairs, typed from the copy's table.
pub const ASSUMED_BLOCKS: [(i64, i64, i64); 18] = [
    (111, 2402, 40),
    (112, 2360, 104),
    (113, 2318, 168),
    (114, 2278, 230),
    (115, 2238, 292),
    (116, 2200, 352),
    (117, 2162, 412),
    (118, 2126, 470),
    (119, 2090, 528),
    (120, 2055, 585),
    (121, 2022, 640),
    (122, 1989, 695),
    (123, 1956, 750),
    (124, 1925, 803),
    (125, 1894, 856),
    (126, 1864, 908),
    (127, 1835, 959),
    (128, 1807, 1009),
];

// the strips of the four files are stated in domain.rs
pub use crate::domain::{FileSpec, FILES};

pub struct FileResult {
    pub pairs: HashSet<(i64, i64)>,
    pub rows: usize,
    pub certified: usize,
    pub strip: usize,
    pub least: Option<(Dec, i64, i64, String)>,
    pub sources: BTreeMap<String, usize>,
    pub rows_text: BTreeMap<(i64, i64), String>,
    /// the pair accepted as the marked exception, if any (recorded for the closing check)
    pub exception_at: Option<(i64, i64)>,
}

fn ceil_div(a: i64, b: i64) -> i64 {
    (a + b - 1) / b
}

pub fn check_file(spec: &FileSpec, text: &str, keep: &[(i64, i64)]) -> R<FileResult> {
    let f = spec.name;
    need(!text.contains('\r'), || format!("{}: carriage return in the file", f))?;
    let body = match text.strip_suffix('\n') {
        Some(b) => b,
        None => return refuse(format!("{}: the file does not end with a newline", f)),
    };
    let mut lines = body.split('\n');
    let head = lines.next().unwrap_or("");
    need(head == HEADER, || format!("{}: header {:?} is not the export's {:?}", f, head, HEADER))?;
    let ladder = ["128", "256", "512", "1024", "2048", "4096", "8192"];
    let mut res = FileResult {
        pairs: HashSet::new(),
        rows: 0,
        certified: 0,
        strip: 0,
        least: None,
        sources: BTreeMap::new(),
        rows_text: BTreeMap::new(),
        exception_at: None,
    };
    let mut saw_exception = false;
    for (i, line) in lines.enumerate() {
        let w = format!("{} row {}", f, i + 2);
        let c: Vec<&str> = line.split(',').collect();
        need(c.len() == 10, || format!("{}: {} fields, expected 10: {:?}", w, c.len(), line))?;
        let k = int_tok(c[0], &w)?;
        let n = int_tok(c[1], &w)?;
        let dd = int_tok(c[2], &w)?;
        need(k >= spec.k0 && k <= spec.k1 && n >= spec.lo * k && n < spec.hi * k, || {
            format!("{}: pair (k,n) = ({},{}) lies outside the strip {}<=k<={}, {}k<=n<{}k", w, k, n, spec.k0, spec.k1, spec.lo, spec.hi)
        })?;
        need(res.pairs.insert((k, n)), || format!("{}: pair (k,n) = ({},{}) appears twice", w, k, n))?;
        let want_d = n - ceil_div(n, k);
        need(dd == want_d, || format!("{}: (k,n) = ({},{}) has D = {}, but n - ceil(n/k) = {}", w, k, n, dd, want_d))?;
        need(c[8] == ENGINE_DIGEST, || format!("{}: engine digest {:?} is not {} (repair: checked on every row)", w, c[8], ENGINE_DIGEST))?;
        need(!c[9].is_empty(), || format!("{}: empty source", w))?;
        *res.sources.entry(c[9].to_string()).or_insert(0) += 1;
        if keep.contains(&(k, n)) {
            res.rows_text.insert((k, n), line.to_string());
        }
        res.rows += 1;
        if (k, n) == (2, 4) {
            need(spec.exception, || format!("{}: the exception (k,n) = (2,4) is allowed only in ranks_2_5_below_64k.csv", w))?;
            need(c[3] == "0" && c[5].is_empty() && c[6].is_empty(), || {
                format!("{}: the exception (2,4) must read certified 0 with an empty margin, got {:?}", w, line)
            })?;
            saw_exception = true;
            res.exception_at = Some((k, n));
            continue;
        }
        need(c[3] == "1", || format!("{}: (k,n) = ({},{}) has certified {:?}, not 1 (repair: checked in every file)", w, k, n, c[3]))?;
        need(c[4] == "0", || format!("{}: (k,n) = ({},{}) has grid_bad {:?}, not 0 (repair)", w, k, n, c[4]))?;
        let m = match Dec::parse(c[5]) {
            Some(m) => m,
            None => return refuse(format!("{}: margin {:?} is not a decimal", w, c[5])),
        };
        need(m.is_pos(), || format!("{}: (k,n) = ({},{}) has margin {} which is not > 0", w, k, n, c[5]))?;
        let j = int_tok(c[6], &w)?;
        need(j >= 1 && j <= dd - 1, || format!("{}: margin_at_j = {} is not a node 1..D-1 = 1..{}", w, j, dd - 1))?;
        need(ladder.contains(&c[7]), || format!("{}: max_prec_bits {:?} is not on the ladder 128..8192", w, c[7]))?;
        if res.least.as_ref().map_or(true, |(x, _, _, _)| m.lt(x)) {
            res.least = Some((m, k, n, c[5].to_string()));
        }
        res.certified += 1;
    }
    res.strip = ((spec.k0..=spec.k1).map(|k| (spec.hi - spec.lo) * k).sum::<i64>()) as usize;
    if spec.exception {
        need(saw_exception, || format!("{}: the marked exception (2,4) is missing", f))?;
    }
    if spec.exact {
        // every row is in the strip and no pair repeats, so equal counts mean equal sets
        need(res.rows == res.strip, || format!("{}: {} rows, but the strip has {} pairs", f, res.rows, res.strip))?;
    }
    Ok(res)
}

pub struct MachineOutcome {
    pub rows: [usize; 4],
    pub certified_total: usize,
    pub missing: Vec<(i64, i64)>,
    pub strip4: usize,
    /// the required pairs 3<=k<=128, 2k<=n<22k, and how many are rows of each file
    pub required: usize,
    pub from: [usize; 4],
    /// the ranges the two pair loops below ran over, recorded for the closing check: for each
    /// rank k, (k, least n, greatest n, number of n), of the required pairs and of the strip whose
    /// complement is the missing set
    pub required_ranges: Vec<(i64, i64, i64, i64)>,
    pub strip_ranges: Vec<(i64, i64, i64, i64)>,
    /// the exception each file accepted (None for a file without one)
    pub exceptions: [Option<(i64, i64)>; 4],
}

/// Record one pair (k, n) of a loop in per-rank ranges (k, least n, greatest n, count).
fn note(v: &mut Vec<(i64, i64, i64, i64)>, k: i64, n: i64) {
    match v.last_mut() {
        Some(r) if r.0 == k => {
            r.1 = r.1.min(n);
            r.2 = r.2.max(n);
            r.3 += 1;
        }
        _ => v.push((k, n, n, 1)),
    }
}

pub fn machine(csvs: &BTreeMap<String, String>, log: &mut Vec<String>) -> R<MachineOutcome> {
    let keep = [(2i64, 5i64), (128, 256), (128, 1807), (128, 2815)];
    let mut res = Vec::new();
    for spec in FILES.iter() {
        let r = check_file(spec, &csvs[spec.name], &keep)?;
        let least = r.least.as_ref().map(|(_, k, n, s)| format!("{} at (k,n) = ({},{})", s, k, n)).unwrap_or_default();
        log.push(format!(
            "  {:<30} {} rows ({} certified{}), strip {}<=k<={}, {}k<=n<{}k: {} pairs; {}; every row: D = n - ceil(n/k), certified 1, grid_bad 0, margin > 0, node in 1..D-1, precision on the ladder, digest {}; least margin_floor {}; sources {:?}",
            spec.name,
            r.rows,
            r.certified,
            if spec.exception { ", one exception (2,4)" } else { "" },
            spec.k0,
            spec.k1,
            spec.lo,
            spec.hi,
            r.strip,
            if spec.exact { "the file holds exactly the strip" } else { "the file is a subset of the strip" },
            ENGINE_DIGEST,
            least,
            r.sources
        ));
        res.push(r);
    }
    // the complement of file 4 in its strip, and A_as as the copy prints it (L.13)
    let mut a_as: BTreeSet<(i64, i64)> = BTreeSet::new();
    let mut total = 0;
    for (k, ns, cnt) in ASSUMED_BLOCKS.iter() {
        need(22 * k - ns == *cnt, || format!("L.13 table: rank {} block {}..{} has {} pairs, the table says {}", k, ns, 22 * k - 1, 22 * k - ns, cnt))?;
        for n in *ns..22 * k {
            a_as.insert((*k, n));
        }
        total += cnt;
    }
    need(total == 9801 && a_as.len() == 9801, || format!("L.13 table sums to {}, not 9801", total))?;
    let mut missing = Vec::new();
    let mut strip_ranges = Vec::new();
    for k in 65..=128i64 {
        for n in 13 * k..22 * k {
            note(&mut strip_ranges, k, n);
            if !res[3].pairs.contains(&(k, n)) {
                missing.push((k, n));
            }
        }
    }
    for p in &missing {
        need(a_as.contains(p), || format!("the pair (k,n) = ({},{}) of the strip 13k<=n<22k is in no file and not in the copy's assumed set A_as", p.0, p.1))?;
    }
    let discharged = a_as.iter().filter(|p| res[3].pairs.contains(p)).count();
    log.push(format!(
        "  strip 65<=k<=128, 13k<=n<22k: {} pairs, {} in {}, {} missing; every missing pair is in A_as (L.13 table, 9801 pairs typed); {} of the 9801 pairs of A_as are rows of the export with certified 1",
        res[3].strip,
        res[3].rows,
        FILES[3].name,
        missing.len(),
        discharged
    ));
    // every required pair 3<=k<=128, 2k<=n<22k is a certified row or in the complement
    let mut required = 0usize;
    let mut from = [0usize; 4];
    let mut required_ranges = Vec::new();
    let miss: HashSet<(i64, i64)> = missing.iter().cloned().collect();
    for k in 3..=128i64 {
        for n in 2 * k..22 * k {
            required += 1;
            note(&mut required_ranges, k, n);
            let i = if k <= 5 { 0 } else if k <= 64 { 1 } else if n < 13 * k { 2 } else { 3 };
            if res[i].pairs.contains(&(k, n)) && (k, n) != (2, 4) {
                from[i] += 1;
            } else {
                need(miss.contains(&(k, n)), || format!("required pair (k,n) = ({},{}) is in no file and not assumed", k, n))?;
            }
        }
    }
    log.push(format!(
        "  required pairs 3<=k<=128, 2k<=n<22k: {} = {} (ranks 3-5) + {} (ranks 6-64) + {} (ranks 65-128, n<13k) + {} (ranks 65-128, 13k<=n<22k) + {} assumed",
        required, from[0], from[1], from[2], from[3], missing.len()
    ));
    // the files are pairwise disjoint (their strips are)
    let mut all: HashSet<(i64, i64)> = HashSet::new();
    let mut certified_total = 0;
    for r in &res {
        for p in &r.pairs {
            need(all.insert(*p), || format!("pair {:?} is in two files", p))?;
        }
        certified_total += r.certified;
    }
    log.push(format!(
        "  rows with certified 1 in all: {} (distinct pairs: {}; the files are pairwise disjoint, so there is no overlap)",
        certified_total,
        all.len() - 1
    ));
    for (p, file) in [((2i64, 5i64), 0usize), ((128, 256), 2), ((128, 1807), 3), ((128, 2815), 3)] {
        if let Some(t) = res[file].rows_text.get(&p) {
            log.push(format!("  row of (k,n) = ({},{}) in {}: {}", p.0, p.1, FILES[file].name, t));
        }
    }
    Ok(MachineOutcome {
        rows: [res[0].rows, res[1].rows, res[2].rows, res[3].rows],
        certified_total,
        missing,
        strip4: res[3].strip,
        required,
        from,
        required_ranges,
        strip_ranges,
        exceptions: [res[0].exception_at, res[1].exception_at, res[2].exception_at, res[3].exception_at],
    })
}
