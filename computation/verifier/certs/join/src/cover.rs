//! The integer cover of the sizes 2k <= n <= 22k by the owners' ratio bands, for every rank
//! 129 <= k <= 19801 and each half (L.15), and the seams (L.9, L.6).
//!
//! Three views of the same statement are computed, all in exact integers/rationals:
//!  1. `integer_cover`: the merge of the integer segments [ceil(k lo), floor(k hi)] (and the
//!     density segment [c_den k, min(22k, floor(k^2/d_den))]) from reach = 2k-1 to 22k, the
//!     statement of L.15 (this is the certificate);
//!  2. `real_cover`: the closed real bands of the active owners cover [2, 22] (the hand table's
//!     statement, L.10/L.15), which implies 1;
//!  3. `direct_sizes`: at every rank, every integer n in [2k, 22k] is tested against every
//!     band by the integer inequalities lo*k <= n <= hi*k (no floor or ceiling), a check of 1
//!     that does not share its rounding.
//! In addition, `cover_check::covered_sizes` counts, at every rank-half, the sizes of
//! [2k, 22k] in the union of the segments by a sweep; the count must be 20k+1 (the measure
//! check of the cover). The sweep is a different loop from the merge but runs on the merge's own
//! segments (`segments`, with its ceilings and floors), so it is a consistency check of the
//! merge, not an independent check of the segments; the independent one is `direct_sizes`.
//! The seams use the interval layer (ivl, MPFR, outward rounding) through `seams.rs`.

use crate::cover_check::{covered_sizes, CoverMeasure};
use crate::exact::{need, refuse, Rat, R};
use crate::parallel::run_items;
use crate::seams::{den_seam, exp_int, sparse_rank, sparse_seam};
use crate::transcripts::{cap, DensityRegion, Owner, Tables};
use ivl::Interval;
use std::sync::atomic::{AtomicU32, Ordering};
use std::time::Instant;

// the rank range and the top ratio of the cover are stated in domain.rs (one statement)
pub use crate::domain::{K_FIRST, K_LAST, RATIO_TOP};

fn active<'a>(table: &'a [Owner], k: i64, drop: Option<&str>) -> impl Iterator<Item = &'a Owner> + 'a {
    let drop = drop.map(|s| s.to_string());
    table.iter().filter(move |o| {
        k >= o.floor && o.top.map_or(true, |t| k <= t) && drop.as_deref().map_or(true, |dn| dn != o.name)
    })
}

fn mul(a: i64, b: i64, what: &str) -> R<i64> {
    match a.checked_mul(b) {
        Some(v) => Ok(v),
        None => refuse(format!("integer overflow in {} ({} * {})", what, a, b)),
    }
}

/// The density segment of rank k: [c_den k, min(22k, floor(k^2/d_den))], or None when empty.
pub fn density_segment(k: i64, den: &DensityRegion) -> R<Option<(i64, i64)>> {
    need(den.d_den > 0, || format!("density region: d_den = {} is not positive", den.d_den))?;
    let n1 = mul(den.c_den, k, "the density segment")?;
    let n2 = mul(RATIO_TOP, k, "the density segment")?.min(mul(k, k, "the density segment")? / den.d_den);
    Ok(if n1 <= n2 { Some((n1, n2)) } else { None })
}

/// The segments of rank k (non-empty only), sorted by left end; and the number of empty ones.
pub fn segments(table: &[Owner], k: i64, den: &DensityRegion, drop: Option<&str>) -> R<(Vec<(i64, i64, String)>, usize)> {
    let mut segs = Vec::new();
    let mut empty = 0;
    for o in active(table, k, drop) {
        let n1 = o.lo.ceil_times(k)?;
        let n2 = o.hi.floor_times(k)?;
        if n1 <= n2 {
            segs.push((n1, n2, o.name.clone()));
        } else {
            empty += 1;
        }
    }
    if let Some((n1, n2)) = density_segment(k, den)? {
        segs.push((n1, n2, "density".into()));
    }
    segs.sort();
    Ok((segs, empty))
}

/// L.15: from reach = 2k - 1 the merged segments must reach 22k. Returns Ok(None) when covered,
/// Ok(Some(first uncovered size)) otherwise.
pub fn integer_cover(table: &[Owner], k: i64, den: &DensityRegion, drop: Option<&str>) -> R<(Option<i64>, Vec<(i64, i64, String)>, usize)> {
    let (segs, empty) = segments(table, k, den, drop)?;
    let mut reach = 2 * k - 1;
    for (n1, n2, _) in &segs {
        if *n1 > reach + 1 {
            break; // sorted: no later segment can start lower
        }
        reach = reach.max(*n2);
    }
    let gap = if reach >= RATIO_TOP * k { None } else { Some(reach + 1) };
    Ok((gap, segs, empty))
}

/// The closed real bands of the owners active at rank k (and density's [c_den, min(22, k/d_den)])
/// cover [2, 22]. Returns the first uncovered ratio, if any.
pub fn real_cover(table: &[Owner], k: i64, den: &DensityRegion, drop: Option<&str>) -> R<Option<Rat>> {
    let mut bands: Vec<(Rat, Rat)> = active(table, k, drop).map(|o| (o.lo, o.hi)).collect();
    let dtop = Rat::new(k as i128, den.d_den as i128)?;
    let dhi = if dtop.lt(&Rat::int(RATIO_TOP))? { dtop } else { Rat::int(RATIO_TOP) };
    if Rat::int(den.c_den).le(&dhi)? {
        bands.push((Rat::int(den.c_den), dhi));
    }
    // sort by left end (insertion sort on exact comparisons; at most a dozen bands)
    for i in 1..bands.len() {
        let mut j = i;
        while j > 0 && bands[j].0.lt(&bands[j - 1].0)? {
            bands.swap(j, j - 1);
            j -= 1;
        }
    }
    let mut reach = Rat::int(2);
    for (lo, hi) in &bands {
        if reach.lt(lo)? {
            return Ok(Some(reach));
        }
        if reach.lt(hi)? {
            reach = *hi;
        }
    }
    if reach.lt(&Rat::int(RATIO_TOP))? {
        return Ok(Some(reach));
    }
    Ok(None)
}

/// Every size n in [2k, 22k] lies in some band, tested by lo*k <= n <= hi*k in integers.
/// All products are below 2^40 here (numerators and denominators of the bands are at most
/// 283 and 100, k <= 19801, n <= 22k, d_den = 900, k^2 < 2^29); every product is checked anyway.
/// For speed the band that held the previous size is tried first; the test on it is the same
/// inequality, so the decision for each n is unchanged (some band holds n, or density does).
pub fn direct_sizes(table: &[Owner], k: i64, den: &DensityRegion) -> R<Option<i64>> {
    let small = |x: i128| -> R<i64> {
        need(x.abs() < (1i128 << 31), || format!("direct size check: band constant {} too large", x))?;
        Ok(x as i64)
    };
    let w = "the direct size check";
    // (lp*k, lq, hp*k, hq) for lo = lp/lq, hi = hp/hq
    let mut act: Vec<(i64, i64, i64, i64)> = Vec::new();
    for o in active(table, k, None) {
        let (lp, lq, hp, hq) = (small(o.lo.num())?, small(o.lo.den())?, small(o.hi.num())?, small(o.hi.den())?);
        act.push((mul(lp, k, w)?, lq, mul(hp, k, w)?, hq));
    }
    let ck = mul(den.c_den, k, w)?;
    let kk = mul(k, k, w)?;
    let mut last: Option<usize> = None;
    for n in 2 * k..=RATIO_TOP * k {
        let holds = |i: usize| -> R<bool> {
            let (lpk, lq, hpk, hq) = act[i];
            // lo <= n/k <= hi:  lp*k <= n*lq  and  n*hq <= hp*k
            Ok(lpk <= mul(n, lq, w)? && mul(n, hq, w)? <= hpk)
        };
        let mut ok = match last {
            Some(i) => holds(i)?,
            None => false,
        };
        if !ok {
            for i in 0..act.len() {
                if holds(i)? {
                    ok = true;
                    last = Some(i);
                    break;
                }
            }
        }
        if !ok {
            // density: c >= c_den (n >= c_den k) and n >= d_den c^2 (n d_den <= k^2)
            if n >= ck && mul(n, den.d_den, w)? <= kk {
                ok = true;
            }
        }
        if !ok {
            return Ok(Some(n));
        }
    }
    Ok(None)
}

pub struct CoverStats {
    pub ranks: i64,
    pub halves: i64,
    pub segments: u64,
    pub empty_segments: u64,
    pub max_segments: usize,
    pub measure: CoverMeasure,
}

pub fn run_cover(t: &Tables, den: &DensityRegion, log: &mut Vec<String>) -> R<CoverStats> {
    let mut st = CoverStats { ranks: 0, halves: 0, segments: 0, empty_segments: 0, max_segments: 0, measure: CoverMeasure::default() };
    for k in K_FIRST..=K_LAST {
        st.ranks += 1;
        for (hname, table) in [("forward", &t.fwd), ("reversed", &t.rev)] {
            let (gap, segs, empty) = integer_cover(table, k, den, None)?;
            need(gap.is_none(), || {
                format!("cover NOT certified: rank {} {} half, size {} (ratio {}/{}) is uncovered; segments {:?}", k, hname, gap.unwrap(), gap.unwrap(), k, segs)
            })?;
            let rgap = real_cover(table, k, den, None)?;
            need(rgap.is_none(), || format!("real cover NOT certified: rank {} {} half, ratio {} uncovered", k, hname, rgap.unwrap()))?;
            // the measure check: the union of the segments meets [2k, 22k] in all 20k+1 sizes
            let pairs: Vec<(i64, i64)> = segs.iter().map(|(a, b, _)| (*a, *b)).collect();
            let covered = covered_sizes(&pairs, k)?;
            st.measure.add_rank_half(k, hname == "forward", covered)?;
            st.halves += 1;
            st.segments += segs.len() as u64;
            st.empty_segments += empty as u64;
            st.max_segments = st.max_segments.max(segs.len());
        }
    }
    log.push(format!(
        "  integer cover: {} ranks x 2 halves = {} rank-halves, every size 2k..22k covered (reach >= 22k from 2k-1); {} segments merged, {} empty, at most {} per rank-half",
        st.ranks, st.halves, st.segments, st.empty_segments, st.max_segments
    ));
    log.push(format!("  real cover: at each of the {} rank-halves the closed bands of the active owners cover [2, 22]", st.halves));
    // traces at the ranks the copy traces (L.15)
    for (k, h) in [(129, 0usize), (129, 1), (216, 1), (19801, 0)] {
        let table = if h == 0 { &t.fwd } else { &t.rev };
        let (_, segs, _) = integer_cover(table, k, den, None)?;
        let s: Vec<String> = segs.iter().map(|(a, b, n)| format!("{} [{},{}]", n, a, b)).collect();
        log.push(format!("  trace rank {} {}: {}", k, if h == 0 { "forward" } else { "reversed" }, s.join(", ")));
    }
    Ok(st)
}

/// The direct size test at every rank and half, on `threads` threads. `panic_at` is a test
/// hook only (`--test-worker-panic`, allowed only in unpinned test mode): a worker panics at
/// that rank, to show that a panic ends the run with a refusal.
pub fn run_direct(t: &Tables, den: &DensityRegion, threads: usize, deadline: Instant, panic_at: Option<i64>, log: &mut Vec<String>) -> R<(usize, u64, DirectRecord)> {
    // every rank (exhaustive); rank i to thread i mod threads, so the threads get equal work
    let ranks: Vec<i64> = (K_FIRST..=K_LAST).collect();
    // the record of what was decided: how many times each rank of K_FIRST..=K_LAST was decided
    // in each half (index k - K_FIRST); a rank outside the range is a refusal
    let span = (K_LAST - K_FIRST + 1) as usize;
    let fwd: Vec<AtomicU32> = (0..span).map(|_| AtomicU32::new(0)).collect();
    let rev: Vec<AtomicU32> = (0..span).map(|_| AtomicU32::new(0)).collect();
    let sizes = run_items(&ranks, threads, deadline, "direct size check", |k| {
        if panic_at == Some(k) {
            panic!("planted panic (--test-worker-panic) at rank {}", k);
        }
        need(k >= K_FIRST && k <= K_LAST, || format!("direct size check: rank {} outside {}..{}", k, K_FIRST, K_LAST))?;
        let mut sizes = 0u64;
        for (hname, table) in [("forward", &t.fwd), ("reversed", &t.rev)] {
            let g = direct_sizes(table, k, den)?;
            need(g.is_none(), || format!("direct size check NOT certified: rank {} {} half, size {} in no band", k, hname, g.unwrap()))?;
            sizes += (20 * k + 1) as u64;
            let slot = if hname == "forward" { &fwd } else { &rev };
            slot[(k - K_FIRST) as usize].fetch_add(1, Ordering::SeqCst);
        }
        Ok(sizes)
    })?;
    let rec = DirectRecord {
        first: K_FIRST,
        fwd: fwd.iter().map(|x| x.load(Ordering::SeqCst)).collect(),
        rev: rev.iter().map(|x| x.load(Ordering::SeqCst)).collect(),
        sizes,
    };
    log.push(format!(
        "  direct size check (lo*k <= n <= hi*k in integers, no rounding shared with the merge), every rank: {} ranks x 2 halves, {} rank-half-size triples, 0 uncovered",
        ranks.len(),
        sizes
    ));
    Ok((ranks.len(), sizes, rec))
}

/// What the direct size test decided: for each rank first, first+1, ... the number of times it
/// was decided in each half, and the sizes counted. The closing check (closing.rs) requires
/// every rank of the stated range exactly once in each half.
#[derive(Clone, Debug)]
pub struct DirectRecord {
    pub first: i64,
    pub fwd: Vec<u32>,
    pub rev: Vec<u32>,
    pub sizes: u64,
}

/// What the seams used and reached, as recorded where they were computed, for the closing check.
#[derive(Clone, Debug)]
pub struct SeamRecord {
    /// the ratio each half's prism chain reached from 2 (forward, reversed)
    pub reach: Vec<(String, Rat)>,
    pub chain_from: Rat,
    pub d_den: i64,
    pub c_den: i64,
    pub ratio_top: i64,
    pub k_last: i64,
    pub sparse_rank: i64,
    pub prec: u32,
    pub halves: Vec<String>,
}

/// With one rank-capped owner (zone) removed, the ranks at which the cover fails.
pub fn tightness(t: &Tables, den: &DensityRegion, log: &mut Vec<String>) -> R<Vec<(String, String, String)>> {
    let mut out = Vec::new();
    let zones: Vec<String> = t.rev.iter().filter(|o| o.top.is_some()).map(|o| o.name.clone()).collect();
    for z in zones {
        let mut int_fail: Vec<(i64, &str)> = Vec::new();
        let mut real_fail: Vec<(i64, &str)> = Vec::new();
        for k in K_FIRST..=K_LAST {
            for (hname, table) in [("fwd", &t.fwd), ("rev", &t.rev)] {
                if integer_cover(table, k, den, Some(&z))?.0.is_some() {
                    int_fail.push((k, hname));
                }
                if real_cover(table, k, den, Some(&z))?.is_some() {
                    real_fail.push((k, hname));
                }
            }
        }
        let desc = |v: &Vec<(i64, &str)>| -> String {
            if v.is_empty() {
                return "none".into();
            }
            let mut fr: Vec<i64> = v.iter().filter(|x| x.1 == "fwd").map(|x| x.0).collect();
            let mut rv: Vec<i64> = v.iter().filter(|x| x.1 == "rev").map(|x| x.0).collect();
            fr.dedup();
            rv.dedup();
            let rng = |w: &Vec<i64>| -> String {
                if w.is_empty() {
                    return "none".into();
                }
                let contiguous = w.windows(2).all(|p| p[1] == p[0] + 1);
                if contiguous {
                    format!("{}..{}", w[0], w[w.len() - 1])
                } else {
                    format!("{} ranks in {}..{} (not contiguous)", w.len(), w[0], w[w.len() - 1])
                }
            };
            format!("forward {}; reversed {}", rng(&fr), rng(&rv))
        };
        let (a, b) = (desc(&int_fail), desc(&real_fail));
        log.push(format!("  without {:<12} integer cover fails at: {} | real cover fails at: {}", z, a, b));
        out.push((z, a, b));
    }
    Ok(out)
}

/// The seams (L.9, L.15) and the added constant of L.6, at `prec` bits.
pub fn seams(t: &Tables, den: &DensityRegion, prec: u32, log: &mut Vec<String>) -> R<SeamRecord> {
    let mut reach: Vec<(String, Rat)> = Vec::new();
    let mut halves: Vec<String> = Vec::new();
    let chain_from = Rat::int(2);
    // (a) low-ratio continuation: per table, the prisms (no ceiling) with floor <= 19801,
    //     sorted by (lo, hi, floor), chain from 2 to at least c_den.
    for (hname, table) in [("forward", &t.fwd), ("reversed", &t.rev)] {
        let mut prisms: Vec<&Owner> = table.iter().filter(|o| o.top.is_none() && o.floor <= K_LAST).collect();
        // insertion sort by (lo, hi, floor), lexicographic, exact
        let less = |a: &Owner, b: &Owner| -> R<bool> {
            use std::cmp::Ordering::*;
            Ok(match a.lo.cmp_rat(&b.lo)? {
                Less => true,
                Greater => false,
                Equal => match a.hi.cmp_rat(&b.hi)? {
                    Less => true,
                    Greater => false,
                    Equal => a.floor < b.floor,
                },
            })
        };
        for i in 1..prisms.len() {
            let mut j = i;
            while j > 0 && less(prisms[j], prisms[j - 1])? {
                prisms.swap(j, j - 1);
                j -= 1;
            }
        }
        let mut lo = chain_from;
        let mut chain = Vec::new();
        for p in &prisms {
            if p.lo.le(&lo)? {
                if lo.lt(&p.hi)? {
                    lo = p.hi;
                }
                chain.push(format!("{} [{},{}]", p.name, p.lo, p.hi));
            }
        }
        need(Rat::int(den.c_den).le(&lo)?, || {
            format!("seam NOT certified: the {} prisms reach ratio {} only, below c_den = {}", hname, lo, den.c_den)
        })?;
        log.push(format!("  low-ratio continuation, {} half: prisms with no ceiling and floor <= {} chain from 2 to {} >= c_den = {}: {}", hname, K_LAST, lo, den.c_den, chain.join(", ")));
        reach.push((hname.to_string(), lo));
    }
    // (a') added: the continuation above 19801 (L.9). Every owner active at rank 19801 has no
    //      rank ceiling, and density's real band [c_den, min(22, k/d_den)] grows with k; so the
    //      bands at any k >= 19801 contain those at 19801, which cover [2, 22].
    for (hname, table) in [("forward", &t.fwd), ("reversed", &t.rev)] {
        halves.push(hname.to_string());
        let act: Vec<&Owner> = active(table, K_LAST, None).collect();
        for o in &act {
            need(o.top.is_none(), || format!("continuation NOT certified: {} is active at rank {} with ceiling {:?}", o.name, K_LAST, o.top))?;
        }
        let g = real_cover(table, K_LAST, den, None)?;
        need(g.is_none(), || format!("continuation NOT certified: {} half at rank {}: ratio {} uncovered", hname, K_LAST, g.unwrap()))?;
        log.push(format!(
            "  continuation above {} ({} half, added): the {} owners active at {} have no rank ceiling and with density cover [2, 22]; the band set only grows with k",
            K_LAST,
            hname,
            act.len(),
            K_LAST
        ));
    }
    // (b) the integer seam at ratio 22: d_den * 22 <= 19801 (density owns [8, 22] from rank 19801)
    need(den.d_den * RATIO_TOP <= K_LAST, || format!("seam NOT certified: {} * 22 = {} > {}", den.d_den, den.d_den * RATIO_TOP, K_LAST))?;
    log.push(format!("  seam 1 (rank): d_den * 22 = {} * 22 = {} <= {}", den.d_den, den.d_den * RATIO_TOP, K_LAST));
    // (c) c_den <= 22 (used by the high-ratio seam; the author's join leaves it implicit, L.14)
    need(den.c_den <= RATIO_TOP, || format!("seam NOT certified: c_den = {} > 22", den.c_den))?;
    // c_den >= 11/2: lambda_0 = 4 there, so a remaining node has |t| < 2 <= 4, H-T's |t| <= 4
    need(cap(&Rat::int(den.c_den))? == 4, || format!("c_den = {} is below 11/2", den.c_den))?;
    log.push(format!("  c_den = {} <= 22 (repair: checked directly); lambda_0(c_den) = {} so a remaining node has |t| < 2 <= 4 (H-T's radius)", den.c_den, cap(&Rat::int(den.c_den))?));
    // (d) the analytic seam at ratio 22: d_den * 22^2 * e^-22 < 1/1000, in MPFR intervals
    let e22 = exp_int(RATIO_TOP, prec);
    let thou = Interval::from_ratio(1, 1000, prec);
    let g = den_seam(den.d_den, RATIO_TOP, prec);
    need(g.lt(&thou), || format!("seam NOT certified: 900*22^2*e^-22 = {} is not certainly < 1/1000", g.to_decimal_string(20)))?;
    log.push(format!("  e^22 in {}", e22.to_decimal_string(22)));
    log.push(format!("  seam 2 (ratio 22): {}*22^2*e^-22 in {} < 1/1000", den.d_den, g.to_decimal_string(12)));
    // (e) added (L.6): 128 * 22 * e^-22 < 1/1000, the bound n e^-c <= .001 for F-T
    //     at ranks 65..128, c >= 22 (with c e^-c decreasing for c > 1, a hand fact)
    let sparse_k: i64 = 128;
    let s = sparse_seam(sparse_k, RATIO_TOP, prec);
    need(s.lt(&thou), || format!("constant NOT certified: 128*22*e^-22 = {} not certainly < 1/1000", s.to_decimal_string(20)))?;
    log.push(format!("  added (L.6): 128*22*e^-22 in {} < 1/1000 (the author's join does not compute it)", s.to_decimal_string(12)));
    // (f) for reading: .001 e^22 / 22, the rank at which the sparse test first fails at c = 22 (L.9)
    let kf = sparse_rank(RATIO_TOP, prec);
    need(kf.gt(&Interval::from_i64(162950, prec)) && kf.lt(&Interval::from_i64(162951, prec)), || {
        format!(".001 e^22/22 = {} not in (162950, 162951)", kf.to_decimal_string(20))
    })?;
    log.push(format!("  for reading (L.9): .001*e^22/22 in {}, so the sparse test first fails at c = 22 at rank 162951", kf.to_decimal_string(14)));
    Ok(SeamRecord {
        reach,
        chain_from,
        d_den: den.d_den,
        c_den: den.c_den,
        ratio_top: RATIO_TOP,
        k_last: K_LAST,
        sparse_rank: sparse_k,
        prec,
        halves,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::domain::{PRISMS, ZONES};

    /// The owner tables built from the typed Table L.10.1 and G-T, with optional changes.
    pub fn tables_with(sixhalf_floor: i64, drop_zone: Option<&str>) -> Tables {
        let r = |s: &str| Rat::parse_canonical(s).unwrap();
        let mut fwd = Vec::new();
        let mut rev = Vec::new();
        for (tag, lo, hi, floor, tlo, _, _, _, _) in PRISMS.iter() {
            let fl = if *tag == "sixhalf" { sixhalf_floor } else { *floor };
            let o = Owner { name: format!("prism {}", tag), lo: r(lo), hi: r(hi), floor: fl, top: None };
            fwd.push(o.clone());
            if *tlo != "0" {
                rev.push(o);
            }
        }
        for (tag, lo, hi, first, last, revonly, _, _) in ZONES.iter() {
            if drop_zone == Some(*tag) {
                continue;
            }
            let o = Owner { name: format!("zone {}", tag), lo: r(lo), hi: r(hi), floor: *first, top: Some(*last) };
            rev.push(o.clone());
            if !revonly {
                fwd.push(o);
            }
        }
        Tables { fwd, rev, tilings: Vec::new() }
    }

    fn den() -> DensityRegion {
        DensityRegion { c_den: 8, d_den: 900 }
    }

    #[test]
    fn cover_closes_and_detects_a_gap() {
        let den = den();
        let t = tables_with(142, None);
        for k in [129, 215, 216, 500, 501, 2800, 2801, 19800, 19801] {
            assert!(integer_cover(&t.fwd, k, &den, None).unwrap().0.is_none(), "fwd {}", k);
            assert!(integer_cover(&t.rev, k, &den, None).unwrap().0.is_none(), "rev {}", k);
            assert!(real_cover(&t.rev, k, &den, None).unwrap().is_none());
            assert!(direct_sizes(&t.rev, k, &den).unwrap().is_none());
            assert!(direct_sizes(&t.fwd, k, &den).unwrap().is_none());
        }
        // sixhalf floor raised to 220: at ranks 216..219 the reversed half has a gap on [6, 13/2]
        let bad = tables_with(220, None);
        let (gap, _, _) = integer_cover(&bad.rev, 216, &den, None).unwrap();
        assert_eq!(gap, Some(6 * 216 + 1)); // 1296 is the end of prism six; 1297 is uncovered
        assert!(real_cover(&bad.rev, 216, &den, None).unwrap().is_some());
        assert_eq!(direct_sizes(&bad.rev, 216, &den).unwrap(), Some(1297));
        assert!(integer_cover(&bad.fwd, 216, &den, None).unwrap().0.is_none()); // forward prism covers [6,7]
        assert!(integer_cover(&bad.rev, 220, &den, None).unwrap().0.is_none());
        // density segment at 19801: [158408, 435622]
        let (_, segs, _) = integer_cover(&t.fwd, 19801, &den, None).unwrap();
        assert!(segs.iter().any(|s| s.0 == 158408 && s.1 == 435622 && s.2 == "density"));
    }

    /// Two bands that leave exactly one size uncovered: each of the three views must see it.
    #[test]
    fn a_gap_of_one_size_is_seen_by_every_view() {
        let den = DensityRegion { c_den: 23, d_den: 900 }; // density never active below 22
        let r = |s: &str| Rat::parse_canonical(s).unwrap();
        let k = 200;
        // [2, 10] covers 400..2000; [2001/200, 22] covers 2001..4400: no gap
        let ok = vec![
            Owner { name: "a".into(), lo: r("2"), hi: r("10"), floor: 129, top: None },
            Owner { name: "b".into(), lo: r("2001/200"), hi: r("22"), floor: 129, top: None },
        ];
        assert!(integer_cover(&ok, k, &den, None).unwrap().0.is_none());
        assert!(direct_sizes(&ok, k, &den).unwrap().is_none());
        assert_eq!(covered_sizes(&[(400, 2000), (2001, 4400)], k).unwrap(), 20 * k + 1);
        // [2002/200, 22] = [1001/100, 22] starts at 2002: the size 2001 alone is uncovered
        let bad = vec![ok[0].clone(), Owner { name: "b".into(), lo: r("1001/100"), hi: r("22"), floor: 129, top: None }];
        assert_eq!(integer_cover(&bad, k, &den, None).unwrap().0, Some(2001));
        assert_eq!(direct_sizes(&bad, k, &den).unwrap(), Some(2001));
        assert!(real_cover(&bad, k, &den, None).unwrap().is_some());
        let (segs, _) = segments(&bad, k, &den, None).unwrap();
        let pairs: Vec<(i64, i64)> = segs.iter().map(|(a, b, _)| (*a, *b)).collect();
        assert_eq!(covered_sizes(&pairs, k).unwrap(), 20 * k); // one size short
        // a gap at the very end: [2, 22 - 1/200] leaves 22k uncovered
        let end = vec![Owner { name: "a".into(), lo: r("2"), hi: r("4399/200"), floor: 129, top: None }];
        assert_eq!(integer_cover(&end, k, &den, None).unwrap().0, Some(4400));
        assert_eq!(direct_sizes(&end, k, &den).unwrap(), Some(4400));
        // a gap at the very start: [2 + 1/200, 22] leaves 2k uncovered
        let start = vec![Owner { name: "a".into(), lo: r("401/200"), hi: r("22"), floor: 129, top: None }];
        assert_eq!(integer_cover(&start, k, &den, None).unwrap().0, Some(400));
        assert_eq!(direct_sizes(&start, k, &den).unwrap(), Some(400));
    }

    /// The density owner needs both of its conditions, n >= c_den k and n d_den <= k^2.
    #[test]
    fn density_needs_both_conditions() {
        let r = |s: &str| Rat::parse_canonical(s).unwrap();
        let low = vec![Owner { name: "low".into(), lo: r("2"), hi: r("8"), floor: 1, top: None }];
        let den = DensityRegion { c_den: 8, d_den: 900 };
        // at k = 19800 density covers [8k, 22k] (k^2/900 = 435600 = 22k)
        assert!(integer_cover(&low, 19800, &den, None).unwrap().0.is_none());
        assert!(direct_sizes(&low, 19800, &den).unwrap().is_none());
        // at k = 19799, k^2/900 = 435556.0... < 22k = 435578: sizes 435557.. are uncovered
        assert_eq!(integer_cover(&low, 19799, &den, None).unwrap().0, Some(435557));
        assert_eq!(direct_sizes(&low, 19799, &den).unwrap(), Some(435557));
        assert_eq!(density_segment(19799, &den).unwrap(), Some((158392, 435556)));
        // below 7200 the density segment is empty (8k > k^2/900)
        assert_eq!(density_segment(7199, &den).unwrap(), None);
        assert_eq!(density_segment(7200, &den).unwrap(), Some((57600, 57600)));
        // a gap below c_den: [2, 7] and density from 8: the sizes 7k+1 .. 8k-1 are uncovered
        let seven = vec![Owner { name: "low".into(), lo: r("2"), hi: r("7"), floor: 1, top: None }];
        assert_eq!(integer_cover(&seven, 19800, &den, None).unwrap().0, Some(7 * 19800 + 1));
        assert_eq!(direct_sizes(&seven, 19800, &den).unwrap(), Some(7 * 19800 + 1));
        assert!(real_cover(&seven, 19800, &den, None).unwrap().is_some());
    }

    /// Without any one zone the cover fails exactly on the ranks the copy states (L.15).
    #[test]
    fn tightness_matches_the_copy() {
        let den = den();
        let t = tables_with(142, None);
        let mut log = Vec::new();
        let out = tightness(&t, &den, &mut log).unwrap();
        let want = [
            ("zone six", "forward none; reversed 129..196"),
            ("zone seven", "forward 129..388; reversed 129..388"),
            ("zone nine", "forward 129..1635; reversed 129..1635"),
            ("zone high", "forward 129..19799; reversed 129..19799"),
        ];
        assert_eq!(out.len(), 4);
        for ((z, a, b), (wz, wa)) in out.iter().zip(want.iter()) {
            assert_eq!(z, wz);
            assert_eq!(a, wa);
            assert_eq!(b, wa);
        }
    }

    #[test]
    fn every_rank_half_of_the_typed_tables_is_covered() {
        let den = den();
        let t = tables_with(142, None);
        let mut log = Vec::new();
        let st = run_cover(&t, &den, &mut log).unwrap();
        assert_eq!(st.halves, 39346);
        assert_eq!(st.measure.halves, 39346);
        assert_eq!(st.measure.sizes, 7841697146);
        // without zone high the cover must refuse
        let bad = tables_with(142, Some("high"));
        assert!(run_cover(&bad, &den, &mut log).is_err());
    }

    #[test]
    fn the_seams_hold_and_would_fail_with_a_wrong_region() {
        let t = tables_with(142, None);
        let mut log = Vec::new();
        seams(&t, &den(), 128, &mut log).unwrap();
        // d_den = 901: 901 * 22 = 19822 > 19801
        assert!(seams(&t, &DensityRegion { c_den: 8, d_den: 901 }, 128, &mut log).is_err());
        // c_den = 11: the prisms reach 10 only
        assert!(seams(&t, &DensityRegion { c_den: 11, d_den: 900 }, 128, &mut log).is_err());
    }
}
