//! The closing checks, run after every section and before a CLOSED line can be printed.
//!
//! Each check compares what the run RECORDED (the owner tables it read and verified, the ranks
//! the cover and the direct size test decided, the ranges of the pair loops of the machine
//! files, the constants the seams used) with the one statement of the domain in `domain.rs`.
//! A difference is a refusal. They add no arithmetic to the acceptance of anything: they only
//! refuse when what was run is not the whole of what the domain text will say.
//!
//! `domain_text` formats the RESULT line's domain text from `domain.rs` and from the records
//! these checks verified, never from separately typed numbers.

use crate::cover::{DirectRecord, SeamRecord};
use crate::cover_check::CoverMeasure;
use crate::domain::*;
use crate::exact::{need, Rat, R};
use crate::machine::MachineOutcome;
use crate::transcripts::{DensityRegion, Owner, Tables};
use std::collections::BTreeSet;

/// The two owner tables as the statement gives them: the forward table holds every prism and
/// the zones that are not reverse-only; the reversed table the prisms with t_lo != 0 and every
/// zone (L.14 item 4). The order is the order of `domains` in transcripts.rs.
pub fn stated_tables() -> R<(Vec<Owner>, Vec<Owner>)> {
    let r = |s: &str| -> R<Rat> {
        match Rat::parse_canonical(s) {
            Some(x) => Ok(x),
            None => crate::exact::refuse(format!("domain.rs: {:?} is not a canonical fraction", s)),
        }
    };
    let (mut fwd, mut rev) = (Vec::new(), Vec::new());
    for (tag, lo, hi, floor, tlo, _, _, _, _) in PRISMS.iter() {
        let o = Owner { name: format!("prism {}", tag), lo: r(lo)?, hi: r(hi)?, floor: *floor, top: None };
        fwd.push(o.clone());
        if *tlo != "0" {
            rev.push(o);
        }
    }
    for (tag, lo, hi, first, last, revonly, _, _) in ZONES.iter() {
        let o = Owner { name: format!("zone {}", tag), lo: r(lo)?, hi: r(hi)?, floor: *first, top: Some(*last) };
        rev.push(o.clone());
        if !revonly {
            fwd.push(o);
        }
    }
    Ok((fwd, rev))
}

fn same(a: &Owner, b: &Owner) -> bool {
    a.name == b.name && a.lo == b.lo && a.hi == b.hi && a.floor == b.floor && a.top == b.top
}

fn show(o: &Owner) -> String {
    format!("{} [{},{}] floor {} top {:?}", o.name, o.lo, o.hi, o.floor, o.top)
}

/// The tables the cover ran on are the stated ones, owner for owner, in each half; and every
/// prism of the statement was tiled, on its stated band.
pub fn owners_are_the_statement(t: &Tables) -> R<()> {
    let (fwd, rev) = stated_tables()?;
    for (half, got, want) in [("forward", &t.fwd, &fwd), ("reversed", &t.rev, &rev)] {
        need(got.len() == want.len(), || format!("closing check: the {} table has {} owners, the statement {}", half, got.len(), want.len()))?;
        for (g, w) in got.iter().zip(want.iter()) {
            need(same(g, w), || format!("closing check: the {} table holds {}, the statement {}", half, show(g), show(w)))?;
        }
    }
    need(t.tilings.len() == PRISMS.len(), || format!("closing check: {} prism tilings, the statement has {} prisms", t.tilings.len(), PRISMS.len()))?;
    for (til, (tag, lo, hi, ..)) in t.tilings.iter().zip(PRISMS.iter()) {
        let ok = til.name == format!("prism {}", tag) && Some(til.lo) == Rat::parse_canonical(lo) && Some(til.hi) == Rat::parse_canonical(hi);
        need(ok, || format!("closing check: the tiling {} [{}, {}] is not the stated prism {} [{}, {}]", til.name, til.lo, til.hi, tag, lo, hi))?;
    }
    Ok(())
}

/// The density region the cover and the seams used is the stated one.
pub fn density_is_the_statement(den: &DensityRegion) -> R<()> {
    need(den.c_den == C_DEN && den.d_den == D_DEN, || {
        format!("closing check: the density region used is c>={}, n>={} c^2, the statement says c>={}, n>={} c^2", den.c_den, den.d_den, C_DEN, D_DEN)
    })
}

/// The low ranks parsed are exactly the stated ones.
pub fn low_ranks_are_the_statement(ranks: &BTreeSet<i64>) -> R<()> {
    let want: BTreeSet<i64> = (LOW_K_FIRST..=LOW_K_LAST).collect();
    need(*ranks == want, || format!("closing check: {} low ranks parsed, the statement names {}..{}", ranks.len(), LOW_K_FIRST, LOW_K_LAST))
}

/// The measure count of the cover saw every stated rank-half and all its sizes.
pub fn measure_is_the_statement(m: &CoverMeasure) -> R<i64> {
    need(m.halves == cover_halves(), || format!("closing check: the measure count saw {} rank-halves, the statement has {}", m.halves, cover_halves()))?;
    need(m.sizes == cover_triples(), || format!("closing check: the measure count gives {} sizes, the statement {}", m.sizes, cover_triples()))?;
    Ok(m.halves)
}

/// Every stated rank was decided by the direct size test exactly once in each half, and the
/// sizes it counted are all the stated ones. Returns the number of rank-halves decided.
pub fn direct_is_the_statement(rec: &DirectRecord) -> R<i64> {
    let span = (K_LAST - K_FIRST + 1) as usize;
    need(rec.first == K_FIRST && rec.fwd.len() == span && rec.rev.len() == span, || {
        format!("closing check: the direct size test recorded ranks {}.. ({} and {} entries), the statement {}..{}", rec.first, rec.fwd.len(), rec.rev.len(), K_FIRST, K_LAST)
    })?;
    for (half, v) in [("forward", &rec.fwd), ("reversed", &rec.rev)] {
        if let Some(i) = v.iter().position(|&c| c != 1) {
            return crate::exact::refuse(format!(
                "closing check: the direct size test decided rank {} {} times in the {} half (once is required)",
                rec.first + i as i64,
                v[i],
                half
            ));
        }
    }
    need(rec.sizes == cover_triples(), || format!("closing check: the direct size test counted {} sizes, the statement has {}", rec.sizes, cover_triples()))?;
    Ok(2 * span as i64)
}

/// The pair loops of the machine files ran over the stated ranges, and each file accepted the
/// stated exception and no other.
pub fn machine_is_the_statement(mo: &MachineOutcome) -> R<()> {
    let want: Vec<(i64, i64, i64, i64)> = (REQ_K_FIRST..=REQ_K_LAST).map(|k| (k, REQ_LO * k, REQ_HI * k - 1, (REQ_HI - REQ_LO) * k)).collect();
    need(mo.required_ranges == want, || {
        format!("closing check: the required pairs examined are not the stated {}<=k<={}, {}k<=n<{}k", REQ_K_FIRST, REQ_K_LAST, REQ_LO, REQ_HI)
    })?;
    need(mo.required == required_pairs(), || format!("closing check: {} required pairs counted, the statement has {}", mo.required, required_pairs()))?;
    let p = &FILES[PARTIAL_FILE];
    let want4: Vec<(i64, i64, i64, i64)> = (p.k0..=p.k1).map(|k| (k, p.lo * k, p.hi * k - 1, (p.hi - p.lo) * k)).collect();
    need(mo.strip_ranges == want4, || format!("closing check: the strip searched for missing pairs is not {}'s stated strip", p.name))?;
    for (i, f) in FILES.iter().enumerate() {
        let want = if f.exception { Some(EXCEPTION) } else { None };
        need(mo.exceptions[i] == want, || format!("closing check: {} accepted the exception {:?}, the statement {:?}", f.name, mo.exceptions[i], want))?;
    }
    Ok(())
}

/// The seams were computed with the stated constants, and each half's prism chain reached c_den.
pub fn seams_are_the_statement(s: &SeamRecord, prec: u32) -> R<()> {
    let ok = s.d_den == D_DEN && s.c_den == C_DEN && s.ratio_top == RATIO_TOP && s.k_last == K_LAST && s.sparse_rank == SPARSE_SEAM_RANK && s.prec == prec;
    need(ok, || {
        format!(
            "closing check: the seams used d_den {} c_den {} ratio {} rank {} sparse rank {} at {} bits, the statement {} {} {} {} {} at {} bits",
            s.d_den, s.c_den, s.ratio_top, s.k_last, s.sparse_rank, s.prec, D_DEN, C_DEN, RATIO_TOP, K_LAST, SPARSE_SEAM_RANK, prec
        )
    })?;
    need(s.chain_from == Rat::int(PRISM_CHAIN_FROM), || format!("closing check: the prism chain started at {}, the statement {}", s.chain_from, PRISM_CHAIN_FROM))?;
    let halves: Vec<&str> = s.halves.iter().map(|x| x.as_str()).collect();
    let chained: Vec<&str> = s.reach.iter().map(|x| x.0.as_str()).collect();
    need(halves == HALVES && chained == HALVES, || format!("closing check: the seams ran on the halves {:?} and {:?}, the statement {:?}", halves, chained, HALVES))?;
    for (h, r) in &s.reach {
        need(Rat::int(C_DEN).le(r)?, || format!("closing check: the {} prism chain reached {} < c_den = {}", h, r, C_DEN))?;
    }
    Ok(())
}

/// What the domain text is formatted from, besides `domain.rs`: numbers the run verified.
pub struct Verified {
    pub pinned: bool,
    pub transcripts: usize,
    pub csvs: usize,
    pub pins_file: &'static str,
    pub scalar_gates: usize,
    pub low_gates: usize,
    pub owners: String,
    pub certified_rows: usize,
    pub assumed: usize,
    pub halves: i64,
    pub sizes: u64,
    pub reach: Vec<(String, Rat)>,
    pub prec: u32,
}

/// The strips of FILES in words: consecutive files with the same n-range share one "with".
fn strips_in_words() -> String {
    let mut groups: Vec<(Vec<String>, String)> = Vec::new();
    for f in FILES.iter() {
        let ks = format!("{}<=k<={}", f.k0, f.k1);
        let ns = format!("{}k<=n<{}k", f.lo, f.hi);
        match groups.last_mut() {
            Some(g) if g.1 == ns => g.0.push(ks),
            _ => groups.push((vec![ks], ns)),
        }
    }
    let parts: Vec<String> = groups.iter().map(|(ks, ns)| format!("{} with {}", ks.join(" and "), ns)).collect();
    match parts.len() {
        0 => String::new(),
        1 => parts[0].clone(),
        n => format!("{} and {}", parts[..n - 1].join(", "), parts[n - 1]),
    }
}

/// The domain text of the RESULT line, from the statement and the verified records.
pub fn domain_text(v: &Verified) -> String {
    let inventory = if v.pinned {
        format!(
            "inventory: the {} transcripts and the {} CSV files of the export, each with the SHA-256 pinned in {} (the CSV files also as listed in SHA256SUMS)",
            v.transcripts, v.csvs, v.pins_file
        )
    } else {
        format!(
            "inventory: the {} transcripts and the {} CSV files of the export, digests NOT compared with the pins (unpinned test mode; the CSV files compared with SHA256SUMS only)",
            v.transcripts, v.csvs
        )
    };
    let reach = if v.reach.len() == HALVES.len() && v.reach.iter().all(|(_, r)| *r == v.reach[0].1) {
        format!("to {} >= {} in {}", v.reach[0].1, C_DEN, if HALVES.len() == 2 { "both halves".to_string() } else { format!("the {} halves", HALVES.len()) })
    } else {
        format!("to {}, each >= {}", v.reach.iter().map(|(h, r)| format!("{} ({} half)", r, h)).collect::<Vec<_>>().join(" and "), C_DEN)
    };
    let halves = if HALVES.len() == 2 { "both halves".to_string() } else { HALVES.join(" and ") };
    format!(
        "{inv}; gates parsed: {g} scalar, prism and zone ball gates and {nl} low-rank ball gates (ranks {lk0} to {lk1}, ratio c>={lr}), each decided exactly on the printed ball; owners: {own}; density c>={cd} and n>={dd}c^2; machine rows: strips {strips}, {pairs} pairs with one row each (certified 1, grid_bad 0, margin > 0) plus the exception (k,n)=({ek},{en}), {miss} assumed pairs; integer cover: every rank {k0} to {k1}, {halves}, every size {rl}k<=n<={rt}k ({nh} rank-halves, {sizes} sizes); seams: {dd}*{rt} <= {k1} and {dd}*{rt}^2*e^-{rt} < {b0}/{b1} at {prec} bits, the prisms chain from ratio {cf} {reach}, every owner active at rank {k1} has no rank ceiling; L.6: {sk}*{rt}*e^-{rt} < {b0}/{b1} at {prec} bits",
        inv = inventory,
        g = v.scalar_gates,
        nl = v.low_gates,
        lk0 = LOW_K_FIRST,
        lk1 = LOW_K_LAST,
        lr = LOW_RATIO,
        own = v.owners,
        cd = C_DEN,
        dd = D_DEN,
        strips = strips_in_words(),
        pairs = v.certified_rows,
        ek = EXCEPTION.0,
        en = EXCEPTION.1,
        miss = v.assumed,
        k0 = K_FIRST,
        k1 = K_LAST,
        halves = halves,
        rl = RATIO_LO,
        rt = RATIO_TOP,
        nh = v.halves,
        sizes = v.sizes,
        b0 = SEAM_BOUND.0,
        b1 = SEAM_BOUND.1,
        prec = v.prec,
        cf = PRISM_CHAIN_FROM,
        reach = reach,
        sk = SPARSE_SEAM_RANK,
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_strips_in_words() {
        assert_eq!(strips_in_words(), "2<=k<=5 and 6<=k<=64 with 2k<=n<64k, 65<=k<=128 with 2k<=n<13k and 65<=k<=128 with 13k<=n<22k");
    }

    fn rec(fwd: Vec<u32>, rev: Vec<u32>) -> DirectRecord {
        DirectRecord { first: K_FIRST, fwd, rev, sizes: cover_triples() }
    }

    /// A faulty cover that a count alone would miss: ranks a and b skipped, c and d decided twice,
    /// with a + b = c + d, so that the sums agree. The record refuses it.
    #[test]
    fn a_skipped_and_a_repeated_rank_are_refused() {
        let span = (K_LAST - K_FIRST + 1) as usize;
        let ones = vec![1u32; span];
        assert_eq!(direct_is_the_statement(&rec(ones.clone(), ones.clone())).unwrap(), cover_halves());
        let mut skip = ones.clone();
        skip[10] = 0; // rank 139 skipped
        skip[20] = 0; // rank 149 skipped
        skip[5] = 2; // rank 134 twice
        skip[25] = 2; // rank 154 twice: 139 + 149 = 134 + 154
        let e = direct_is_the_statement(&rec(skip, ones.clone())).unwrap_err();
        assert!(e.0.contains("rank 134 2 times in the forward half"), "{}", e.0);
        let mut one = ones.clone();
        one[span - 1] = 0; // rank 19801 never decided in the reversed half
        let e = direct_is_the_statement(&rec(ones.clone(), one)).unwrap_err();
        assert!(e.0.contains("rank 19801 0 times in the reversed half"), "{}", e.0);
        // a record that stops one rank short of the statement
        assert!(direct_is_the_statement(&rec(ones[..span - 1].to_vec(), ones[..span - 1].to_vec())).is_err());
        // the right ranks but a wrong count of sizes
        let mut r = rec(ones.clone(), ones);
        r.sizes -= 1;
        assert!(direct_is_the_statement(&r).is_err());
    }

    #[test]
    fn the_stated_tables_hold_every_owner_once() {
        let (f, r) = stated_tables().unwrap();
        assert_eq!(f.len(), 13); // ten prisms, zones seven, nine, high
        assert_eq!(r.len(), 13); // nine two-sided prisms, four zones
        assert!(f.iter().all(|o| o.name != "zone six"));
        assert!(r.iter().all(|o| o.name != "prism forward"));
    }

    #[test]
    fn a_wrong_density_region_or_low_range_is_refused() {
        assert!(density_is_the_statement(&DensityRegion { c_den: 8, d_den: 900 }).is_ok());
        assert!(density_is_the_statement(&DensityRegion { c_den: 8, d_den: 901 }).is_err());
        let all: BTreeSet<i64> = (3..=64).collect();
        assert!(low_ranks_are_the_statement(&all).is_ok());
        let short: BTreeSet<i64> = (3..=63).collect();
        assert!(low_ranks_are_the_statement(&short).is_err());
    }
}
