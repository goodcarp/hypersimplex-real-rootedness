//! The statement of the domain of the certificate join-6, in one place.
//!
//! Every constant that says WHAT the certificate covers is stated here once: the rank range and
//! the ratio range of the integer cover, the owners' bands, floors, rank ceilings and halves
//! (Table L.10.1 and G-T), the density region, the low-rank files and their ranks, the strips of
//! the four machine files, the required pairs, the exception, and the constants of the seams.
//! The program uses these constants directly where it can (the cover's rank loop, the owner
//! tables, the strips of the files, the low-rank files). Where a formula carries its own literal
//! (the sizes 2k..22k of the merge, the measure and the direct test; the density region of
//! transcripts.rs; the loops over the required pairs in machine.rs), the formula is left as it
//! is and the closing checks of `closing.rs` require that what the run recorded equals what is
//! stated here. The RESULT line's domain text is formatted from these constants and from the
//! records that the closing checks verified (`closing::domain_text`).
//!
//! tests/domain_pins.rs pins every constant of this file against values typed from the reading
//! copy (Part L) and from lean/Hypersimplex/Ownership.lean, lines 248 to 289, not from this file.

// ---------------------------------------------------------------------------------------------
// the integer cover (L.15)
// ---------------------------------------------------------------------------------------------

/// The ranks of the integer cover: every k with K_FIRST <= k <= K_LAST.
pub const K_FIRST: i64 = 129;
pub const K_LAST: i64 = 19801;
/// The sizes of the integer cover at rank k: every n with RATIO_LO*k <= n <= RATIO_TOP*k.
pub const RATIO_LO: i64 = 2;
pub const RATIO_TOP: i64 = 22;
/// The cover is run on both halves (the forward table and the reversed table).
pub const HALVES: [&str; 2] = ["forward", "reversed"];

// ---------------------------------------------------------------------------------------------
// the density region (H-T; L.9): c >= C_DEN and n >= D_DEN c^2
// ---------------------------------------------------------------------------------------------

pub const C_DEN: i64 = 8;
pub const D_DEN: i64 = 900;

// ---------------------------------------------------------------------------------------------
// the owners of the cover (Table L.10.1; G-T and L.8)
// ---------------------------------------------------------------------------------------------

/// Table L.10.1, typed: (tag, band lo, band hi, rank floor, t_lo, t_hi, leaves, margin, depth).
/// A prism with t_lo = 0 is on the forward half only; the others are on both halves.
pub const PRISMS: [(&str, &str, &str, i64, &str, &str, i64, &str, i64); 10] = [
    ("low", "2", "4", 129, "-283/100", "283/100", 47, "0.00039966", 4),
    ("mid", "4", "11/2", 129, "-56/25", "56/25", 205, "0.0096138", 10),
    ("six", "11/2", "6", 129, "-2", "2", 255, "0.0012838", 13),
    ("sixhalf", "6", "13/2", 142, "-2", "2", 1331, "0.000334722", 23),
    ("seven", "13/2", "7", 197, "-2", "2", 1228, "0.000157264", 23),
    ("sevenhalf", "7", "15/2", 276, "-2", "2", 1096, "0.0000849642", 23),
    ("eight", "15/2", "8", 389, "-2", "2", 1004, "0.0000403667", 23),
    ("nine", "8", "9", 788, "-2", "2", 949, "0.0000625503", 23),
    ("ten", "9", "10", 1636, "-2", "2", 851, "0.000108766", 23),
    ("forward", "6", "7", 129, "0", "2", 375, "0.00094309", 10),
];

/// The four signed rectangles: margin and leaf count as typed in the author's join (L.14
/// "line 18"); band, rank interval and orientation as G-T and L.8 state them (typed here).
/// (tag, lo, hi, first rank, last rank, reverse only, leaves, margin)
pub const ZONES: [(&str, &str, &str, i64, i64, bool, i64, &str); 4] = [
    ("six", "6", "7", 129, 215, true, 183, "0.00834"),
    ("seven", "7", "8", 129, 500, false, 524, "0.01095"),
    ("nine", "8", "10", 129, 2800, false, 1305, "0.06037"),
    ("high", "10", "22", 129, 19800, false, 12514, "0.78348"),
];

// ---------------------------------------------------------------------------------------------
// the low-rank transcripts (L.5, L.14 item 2): ranks LOW_K_FIRST..=LOW_K_LAST at c >= LOW_RATIO
// ---------------------------------------------------------------------------------------------

pub const LOW_K_FIRST: i64 = 3;
pub const LOW_K_LAST: i64 = 64;
pub const LOW_RATIO: i64 = 22;
/// The three files and the ranks each one holds.
pub const LOW_FILES: [(&str, i64, i64); 3] = [("low-3-23", 3, 23), ("low-24-45", 24, 45), ("low-46-64", 46, 64)];

// ---------------------------------------------------------------------------------------------
// the machine files (L.12, L.13, the export data/machine/)
// ---------------------------------------------------------------------------------------------

pub struct FileSpec {
    pub name: &'static str,
    pub k0: i64,
    pub k1: i64,
    pub lo: i64,  // n >= lo*k
    pub hi: i64,  // n < hi*k
    pub exact: bool, // the file must hold the whole strip (else a subset)
    pub exception: bool, // the row (k,n) = (2,4) is allowed (and required) here
}

pub const FILES: [FileSpec; 4] = [
    FileSpec { name: "ranks_2_5_below_64k.csv", k0: 2, k1: 5, lo: 2, hi: 64, exact: true, exception: true },
    FileSpec { name: "ranks_6_64_below_64k.csv", k0: 6, k1: 64, lo: 2, hi: 64, exact: true, exception: false },
    FileSpec { name: "ranks_65_128_below_13k.csv", k0: 65, k1: 128, lo: 2, hi: 13, exact: true, exception: false },
    FileSpec { name: "ranks_65_128_13k_to_22k.csv", k0: 65, k1: 128, lo: 13, hi: 22, exact: false, exception: false },
];

/// The pairs every one of which must be a certified row (or, only with --allow-assumed, an
/// assumed pair of A_as): REQ_K_FIRST <= k <= REQ_K_LAST, REQ_LO*k <= n < REQ_HI*k
/// (Ownership.lean: machineLow and machineMid).
pub const REQ_K_FIRST: i64 = 3;
pub const REQ_K_LAST: i64 = 128;
pub const REQ_LO: i64 = 2;
pub const REQ_HI: i64 = 22;
/// The index in FILES of the strip whose missing pairs are the assumed pairs (L.13).
pub const PARTIAL_FILE: usize = 3;
/// The one marked exception (k,n), a row with certified 0 (L.4).
pub const EXCEPTION: (i64, i64) = (2, 4);
/// The number of assumed pairs the certificate join-6 allows.
pub const ASSUMED_ALLOWED: usize = 0;

// ---------------------------------------------------------------------------------------------
// the seams (L.9) and the constant of L.6
// ---------------------------------------------------------------------------------------------

/// Seam 1: D_DEN * RATIO_TOP <= K_LAST. Seam 2: D_DEN * RATIO_TOP^2 * e^-RATIO_TOP < SEAM_BOUND.
/// L.6: SPARSE_SEAM_RANK * RATIO_TOP * e^-RATIO_TOP < SEAM_BOUND. SEAM_BOUND = 1/1000.
pub const SEAM_BOUND: (i64, i64) = (1, 1000);
pub const SPARSE_SEAM_RANK: i64 = 128;
/// The prisms (no rank ceiling, floor <= K_LAST) chain from ratio PRISM_CHAIN_FROM up to at
/// least C_DEN, in each half.
pub const PRISM_CHAIN_FROM: i64 = 2;

// Not stated here: the thresholds of the ball gates (transcripts.rs), which are the copy's
// inequalities on the printed balls, not the domain; and A_as (machine.rs), which join-6 does
// not use (ASSUMED_ALLOWED = 0).

/// Sum over k = K_FIRST..=K_LAST of the sizes RATIO_LO*k..=RATIO_TOP*k, times the two halves:
/// the number of rank-half-size triples the cover must decide.
pub fn cover_triples() -> u64 {
    let mut s: u64 = 0;
    for k in K_FIRST..=K_LAST {
        s += (((RATIO_TOP - RATIO_LO) * k + 1) as u64) * (HALVES.len() as u64);
    }
    s
}

/// The number of rank-halves of the cover.
pub fn cover_halves() -> i64 {
    (K_LAST - K_FIRST + 1) * HALVES.len() as i64
}

/// The number of required pairs REQ_K_FIRST..=REQ_K_LAST, REQ_LO*k <= n < REQ_HI*k.
pub fn required_pairs() -> usize {
    (REQ_K_FIRST..=REQ_K_LAST).map(|k| ((REQ_HI - REQ_LO) * k) as usize).sum()
}
