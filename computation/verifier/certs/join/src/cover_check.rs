//! The cover check: in exact arithmetic, inside the run and before the closing line, that
//! every cover the join relies on is complete. A failure refuses the run.
//!
//! Parts 1 and 3 are redundant consistency checks: on any input that reaches them, the tiling
//! test of transcripts.rs (each cell starts where the previous ended, the last ends at the band's
//! end) and the pair loop of machine.rs already imply them. They cannot fail on their own.
//!
//! 1. The prism tilings. The ratio cells of each prism, sorted by left end, lie inside the
//!    band, are pairwise interior-disjoint (each ends at or before the next one starts), and
//!    their widths sum exactly to the band's width. Disjoint closed cells inside [lo, hi] whose
//!    widths sum to hi - lo cover [lo, hi].
//! 2. The integer cover. At every rank-half the number of sizes of [2k, 22k] that lie in the
//!    union of the segments is counted by a sweep, and must be 20k+1 (all of them). The sweep
//!    is a different loop from the reach merge, but it runs on the merge's own segments, so it
//!    checks the merge, not the segments' ceilings and floors (the direct size test of cover.rs
//!    is the check that shares no rounding with them). Every rank 129..19801 must be seen exactly once in each
//!    half, and the sizes summed over the rank-halves must equal the closed form
//!    sum over k of 2(20k+1).
//! 3. The machine strips. The required pairs 3<=k<=128, 2k<=n<22k number 165,060 by the
//!    closed form 20 * (3 + ... + 128); each must be a row of exactly one file, or assumed.

use crate::cover::{K_FIRST, K_LAST, RATIO_TOP};
use crate::exact::{need, refuse, Rat, R};
use crate::transcripts::Tiling;

/// Check one prism tiling. Returns the line for the transcript.
pub fn tiling(t: &Tiling) -> R<String> {
    need(!t.cells.is_empty(), || format!("cover check: {} has no ratio cell", t.name))?;
    need(t.lo.lt(&t.hi)?, || format!("cover check: {} has an empty band [{}, {}]", t.name, t.lo, t.hi))?;
    let mut v = t.cells.clone();
    // sort by left end (insertion sort, exact comparisons)
    for i in 1..v.len() {
        let mut j = i;
        while j > 0 && v[j].0.lt(&v[j - 1].0)? {
            v.swap(j, j - 1);
            j -= 1;
        }
    }
    for (a, b) in &v {
        need(t.lo.le(a)? && a.lt(b)? && b.le(&t.hi)?, || format!("cover check: {} has the cell [{}, {}] outside its band [{}, {}] or empty", t.name, a, b, t.lo, t.hi))?;
    }
    for w in v.windows(2) {
        need(w[0].1.le(&w[1].0)?, || format!("cover check: {} has overlapping cells [{}, {}] and [{}, {}]", t.name, w[0].0, w[0].1, w[1].0, w[1].1))?;
    }
    let mut total = Rat::int(0);
    for (a, b) in &v {
        total = total.add(&b.sub(a)?)?;
    }
    let width = t.hi.sub(&t.lo)?;
    need(total == width, || format!("cover check: the cells of {} have total width {}, the band [{}, {}] has width {}", t.name, total, t.lo, t.hi, width))?;
    Ok(format!(
        "  {:<44} {} cells inside [{}, {}], pairwise interior-disjoint, widths sum to {} = {} - {} (exact)",
        t.name,
        v.len(),
        t.lo,
        t.hi,
        total,
        t.hi,
        t.lo
    ))
}

/// The number of sizes of [2k, 22k] that lie in the union of the closed integer segments,
/// by a sweep over the segments sorted by left end.
pub fn covered_sizes(segs: &[(i64, i64)], k: i64) -> R<i64> {
    let (a, b) = (2 * k, RATIO_TOP * k);
    let mut v: Vec<(i64, i64)> = segs.iter().filter_map(|&(x, y)| {
        let (x, y) = (x.max(a), y.min(b));
        if x <= y {
            Some((x, y))
        } else {
            None
        }
    }).collect();
    v.sort();
    let mut count = 0i64;
    let mut end = a - 1; // every size <= end that is >= a has been counted
    for (x, y) in v {
        let start = x.max(end + 1);
        if start <= y {
            count += y - start + 1;
            end = y;
        }
    }
    Ok(count)
}

/// The tally of the measure check of the integer cover.
#[derive(Default, Clone, Debug)]
pub struct CoverMeasure {
    pub halves: i64,
    pub sizes: u64,
    next_fwd: Option<i64>,
    next_rev: Option<i64>,
}

impl CoverMeasure {
    /// Record one rank-half: the ranks must come in order K_FIRST, K_FIRST+1, ... in each half,
    /// and the covered count must be all 20k+1 sizes.
    pub fn add_rank_half(&mut self, k: i64, forward: bool, covered: i64) -> R<()> {
        let next = if forward { &mut self.next_fwd } else { &mut self.next_rev };
        let want = next.unwrap_or(K_FIRST);
        need(k == want, || format!("cover check: rank {} seen where rank {} was due ({} half)", k, want, if forward { "forward" } else { "reversed" }))?;
        *next = Some(k + 1);
        let all = 20 * k + 1;
        need(covered == all, || {
            format!("cover check: rank {} {} half: the segments cover {} of the {} sizes of [{}, {}]", k, if forward { "forward" } else { "reversed" }, covered, all, 2 * k, 22 * k)
        })?;
        self.halves += 1;
        self.sizes += all as u64;
        Ok(())
    }

    /// Every rank seen once in each half, and the closed-form total.
    pub fn finish(&self) -> R<String> {
        let ranks = K_LAST - K_FIRST + 1;
        need(self.next_fwd == Some(K_LAST + 1) && self.next_rev == Some(K_LAST + 1), || {
            format!("cover check: the ranks were not all seen (next forward {:?}, next reversed {:?})", self.next_fwd, self.next_rev)
        })?;
        need(self.halves == 2 * ranks, || format!("cover check: {} rank-halves, expected {}", self.halves, 2 * ranks))?;
        // sum over k = K_FIRST..K_LAST of 2 (20k + 1) = 40 * (sum of k) + 2 * ranks
        let sum_k = (K_FIRST + K_LAST) * ranks / 2;
        let closed = (40 * sum_k + 2 * ranks) as u64;
        need(self.sizes == closed, || format!("cover check: {} sizes counted, the closed form gives {}", self.sizes, closed))?;
        Ok(format!(
            "  integer cover: {} rank-halves (every rank {}..{} once in each half); at each the union of the segments meets [2k, 22k] in all 20k+1 sizes (a sweep over the merge's segments; the direct size test is the independent check); {} sizes in all = 40 * ({}+...+{}) + 2 * {} (closed form)",
            self.halves, K_FIRST, K_LAST, self.sizes, K_FIRST, K_LAST, ranks
        ))
    }
}

/// The machine strips: `from` holds the required pairs found in each file, `assumed` the
/// missing ones; the files are pairwise disjoint (checked in machine.rs).
pub fn machine_partition(required: usize, from: [usize; 4], assumed: usize) -> R<String> {
    // 20 * (3 + ... + 128) = 20 * (128 * 129 / 2 - 3)
    let closed: usize = 20 * (128 * 129 / 2 - 3);
    let sum = from.iter().sum::<usize>() + assumed;
    if required != closed || sum != closed {
        return refuse(format!(
            "cover check: required pairs 3<=k<=128, 2k<=n<22k: counted {}, rows {} + assumed {} = {}, closed form {}",
            required,
            from.iter().sum::<usize>(),
            assumed,
            sum,
            closed
        ));
    }
    Ok(format!(
        "  machine strips: the required pairs 3<=k<=128, 2k<=n<22k number {} = 20*(3+...+128); each is a row of exactly one file ({} + {} + {} + {}) or assumed ({}); the four files are pairwise disjoint",
        closed, from[0], from[1], from[2], from[3], assumed
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn r(s: &str) -> Rat {
        Rat::parse_canonical(s).unwrap()
    }

    fn til(cells: &[(&str, &str)]) -> Tiling {
        Tiling { name: "prism t".into(), lo: r("2"), hi: r("4"), cells: cells.iter().map(|(a, b)| (r(a), r(b))).collect() }
    }

    #[test]
    fn tilings() {
        assert!(tiling(&til(&[("2", "3"), ("3", "4")])).is_ok());
        assert!(tiling(&til(&[("3", "4"), ("2", "3")])).is_ok()); // order does not matter
        assert!(tiling(&til(&[("2", "7/2"), ("3", "4")])).is_err()); // overlap
        assert!(tiling(&til(&[("2", "3"), ("7/2", "4")])).is_err()); // gap
        assert!(tiling(&til(&[("2", "3"), ("3", "9/2")])).is_err()); // outside the band
        assert!(tiling(&til(&[("2", "3"), ("3", "3"), ("3", "4")])).is_err()); // empty cell
        assert!(tiling(&til(&[])).is_err());
        assert!(tiling(&til(&[("2", "4"), ("2", "4")])).is_err()); // a repeated cell
        // an overlap and a gap of the same width: the total is right, only the overlap test sees it
        assert!(tiling(&til(&[("2", "3"), ("5/2", "7/2")])).is_err());
        assert!(tiling(&til(&[("2", "5/2"), ("9/4", "13/4"), ("13/4", "15/4")])).is_err());
    }

    #[test]
    fn covered_sizes_counts_the_union() {
        assert_eq!(covered_sizes(&[(258, 516), (516, 709), (710, 2838)], 129).unwrap(), 20 * 129 + 1);
        assert_eq!(covered_sizes(&[(258, 516), (518, 2838)], 129).unwrap(), 20 * 129); // 517 missing
        assert_eq!(covered_sizes(&[(100, 3000)], 129).unwrap(), 20 * 129 + 1); // clipped to [258, 2838]
        assert_eq!(covered_sizes(&[(258, 2837)], 129).unwrap(), 20 * 129); // 2838 missing
        assert_eq!(covered_sizes(&[(259, 2838)], 129).unwrap(), 20 * 129); // 258 missing
        assert_eq!(covered_sizes(&[(258, 1000), (300, 400), (900, 2838)], 129).unwrap(), 20 * 129 + 1);
        assert_eq!(covered_sizes(&[], 129).unwrap(), 0);
    }

    #[test]
    fn the_measure_tally() {
        let mut m = CoverMeasure::default();
        assert!(m.add_rank_half(K_FIRST + 1, true, 20 * (K_FIRST + 1) + 1).is_err()); // out of order
        let mut m2 = CoverMeasure::default();
        assert!(m2.add_rank_half(K_FIRST, true, 20 * K_FIRST).is_err()); // one size short
        for k in K_FIRST..=K_LAST {
            m.add_rank_half(k, true, 20 * k + 1).unwrap();
            if k < K_LAST {
                m.add_rank_half(k, false, 20 * k + 1).unwrap();
            }
        }
        assert!(m.finish().is_err()); // the last reversed rank is missing
        m.add_rank_half(K_LAST, false, 20 * K_LAST + 1).unwrap();
        assert!(m.finish().is_ok());
        assert_eq!(m.sizes, 7841697146);
    }

    #[test]
    fn the_machine_partition() {
        assert!(machine_partition(165060, [240, 41300, 67936, 55584], 0).is_ok());
        assert!(machine_partition(165060, [240, 41300, 67936, 45783], 9801).is_ok());
        assert!(machine_partition(165060, [240, 41300, 67936, 55583], 0).is_err());
        assert!(machine_partition(165059, [240, 41300, 67936, 55583], 0).is_err());
    }
}
