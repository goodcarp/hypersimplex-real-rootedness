//! The statement of the domain of every certificate of this unit, in one
//! place.
//!
//! Every number of the RESULT domain text is formatted from the constants
//! below, and the closing checks of driver.rs compare what the run used, as
//! it recorded it, with them: the ranks run, the J_k of every rank, the count
//! indices, the size n of every budget, the U_min and eta of every
//! orientation (also through the floor Z_min that the cell evaluation
//! actually computed), the prefactor exponents, both thresholds and the
//! interval of X_r covered. The formulas of cell.rs and count.rs keep their
//! own literals (moving them would mean editing the arithmetic); the closing
//! checks are what ties those literals to this statement.
//!
//! Sources: part K of the reading copy (K-T, K.5, K.11, K.15, K.25 items 1 and
//! 2, and the table of programs, which names the three transcripts and their
//! ranks) and the owner `low` of Ownership.lean (3 <= k <= 64, n >= 22k).

/// The unit name of the RESULT line.
pub const UNIT: &str = "lowrank";

/// The ranks of the owner `low`: 3 <= k <= 64.
pub const RANK_MIN: i64 = 3;
pub const RANK_MAX: i64 = 64;

/// The floor of the size: n >= C_MIN k (every ratio c = n/k >= 22). The
/// budgets are evaluated at n = C_MIN k; the floor 22 k r of Z uses it too.
pub const C_MIN: i64 = 22;

/// J_k of K.5, as bands (first rank, last rank, J_k).
pub const JK_BANDS: [(i64, i64, i64); 3] = [(3, 4, 0), (5, 9, 1), (10, 64, 2)];

/// U_min = J_k + FORWARD_U_MIN_OVER_JK on the forward half (K.5).
pub const FORWARD_U_MIN_OVER_JK: i64 = 1;
/// eta_or on the forward half (K.14).
pub const FORWARD_ETA: i64 = 1;
/// U_min on the reversed half (K.5).
pub const REVERSE_U_MIN: i64 = 1;
/// eta_or on the reversed half, the least allowed value (K.15).
pub const REVERSE_ETA: i64 = 21;

/// The gate of every count budget, 99/100 (K.11 step 5).
pub const COUNT_GATE: (i64, i64) = (99, 100);
/// The gate of every accepted cell, 999/1000 (K.25 item 2).
pub const SUM_GATE: (i64, i64) = (999, 1000);

/// The closed interval of X_r that each cover must be, [0, 1].
pub const X_LO: u128 = 0;
pub const X_HI: u128 = 1;

/// The copy's depth limit of the bisection (K.25 item 2).
pub const DEFAULT_MAX_DEPTH: u32 = 22;

/// The halves (orientations) every rank must close: forward and reversed.
pub const HALVES: [bool; 2] = [false, true];

/// One certificate: its name and its ranks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Cert {
    pub name: &'static str,
    pub k_lo: i64,
    pub k_hi: i64,
}

/// The three certificates of the unit (part K, table of programs).
pub const CERTS: [Cert; 3] = [
    Cert { name: "low-3-23", k_lo: 3, k_hi: 23 },
    Cert { name: "low-24-45", k_lo: 24, k_hi: 45 },
    Cert { name: "low-46-64", k_lo: 46, k_hi: 64 },
];

/// The certificate of this name.
pub fn cert(name: &str) -> Option<Cert> {
    CERTS.iter().copied().find(|c| c.name == name)
}

/// True iff the certificates, in order, cover RANK_MIN..=RANK_MAX, each rank
/// exactly once.
pub fn certs_cover_every_rank() -> bool {
    let mut next = RANK_MIN;
    for c in CERTS.iter() {
        if c.k_lo != next || c.k_hi < c.k_lo {
            return false;
        }
        next = c.k_hi + 1;
    }
    next == RANK_MAX + 1
}

/// True iff the J_k bands, in order, cover RANK_MIN..=RANK_MAX, each rank once.
pub fn bands_cover_every_rank() -> bool {
    let mut next = RANK_MIN;
    for (lo, hi, _) in JK_BANDS.iter() {
        if *lo != next || hi < lo {
            return false;
        }
        next = hi + 1;
    }
    next == RANK_MAX + 1
}

/// The stated J_k of rank k (None outside RANK_MIN..=RANK_MAX).
pub fn jk(k: i64) -> Option<i64> {
    JK_BANDS.iter().find(|(lo, hi, _)| *lo <= k && k <= *hi).map(|b| b.2)
}

/// The stated (U_min, eta) of rank k and a half (None outside the ranks).
pub fn u_min_eta(k: i64, rev: bool) -> Option<(i64, i64)> {
    let j = jk(k)?;
    Some(if rev { (REVERSE_U_MIN, REVERSE_ETA) } else { (j + FORWARD_U_MIN_OVER_JK, FORWARD_ETA) })
}

/// The statement's domain in words, for the ranks a..=b, every number taken
/// from the constants above. The clause on every n >= 22k is the copy's hand
/// argument and says that the program does not check it.
pub fn domain_text(a: i64, b: i64, max_depth: u32) -> String {
    let mut bands = Vec::new();
    for (lo, hi, j) in JK_BANDS {
        let l = lo.max(a);
        let h = hi.min(b);
        if l <= h {
            bands.push(if l == h { format!("J_k = {} at k = {}", j, l) } else { format!("J_k = {} at k = {} to {}", j, l, h) });
        }
    }
    let c = C_MIN;
    format!(
        "every rank k = {a} to {b}; every n >= {c}k (every ratio c = n/k >= {c}), which this program does not check: it evaluates the budgets at n = {c}k only and the cells on a region of (r, Z), and the copy's K.8 to K.10 (monotonicity in n) and K.12 (the floors of Z) carry them to every n >= {c}k; both orientations; count budgets bud_(k,i) below {cn}/{cd} at the first forward nodes j = i = 1 to J_k ({bands}), evaluated at n = {c}k; section sums Sum_0 + Sum_+ below {sn}/{sd} on every cell of the cover of the closed interval {xl} <= X_r <= {xh}, X_r = r^(1/(k-1)), by closed dyadic cells of depth at most {md}, with Z >= max({c}k r, k U_min (1 - r)), U_min = J_k + {fu} and eta = {fe} forward, U_min = {ru} and eta = {re} reversed",
        a = a,
        b = b,
        c = c,
        cn = COUNT_GATE.0,
        cd = COUNT_GATE.1,
        bands = bands.join(", "),
        sn = SUM_GATE.0,
        sd = SUM_GATE.1,
        xl = X_LO,
        xh = X_HI,
        md = max_depth,
        fu = FORWARD_U_MIN_OVER_JK,
        fe = FORWARD_ETA,
        ru = REVERSE_U_MIN,
        re = REVERSE_ETA
    )
}
