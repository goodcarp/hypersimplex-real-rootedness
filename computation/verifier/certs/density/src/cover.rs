//! The cover checks of density-5, in exact rational arithmetic (i128), run
//! inside the certificate before its closing line. The certificate's domain
//! is one corner, so there is no cell cover; but density-5 covers two ranges
//! by pieces, and both are checked here from the pieces the run actually
//! used (not from constants):
//!
//!   bands  the range [U, Y] = [2, 6] of |y|/c is covered by the bands of the
//!          'intermediate high' loop (H.21). Check: every band [lo, hi] has
//!          lo < hi and lies in [U, Y]; the bands are pairwise
//!          interior-disjoint; their lengths sum to Y - U. (A finite union of
//!          closed intervals inside [U, Y] whose total length is Y - U and
//!          whose interiors are disjoint is all of [U, Y].) Also: G was
//!          evaluated at each band's lower end and the radius at its upper
//!          end, the adverse ends of H.21.
//!   waves  the index range h >= start of each wave sum (H.16) is covered by
//!          the terms summed one by one and the geometric tail. Check: the
//!          summed indices are exactly start, start+1, ..., T-1, each once,
//!          in order, and the tail starts at T, with T >= 3 (the tail uses the
//!          72-rule, valid for h >= 3).
//!
//! A failed check is a refusal.

use std::cmp::Ordering;

/// A rational p/q with q > 0, as the band loop built it.
pub type Q = (i64, i64);

/// One band of the 'intermediate high' loop: its ends and the points at which
/// G and the radius were evaluated.
#[derive(Clone, Debug)]
pub struct BandRecord {
    pub i: i64,
    pub lo: Q,
    pub hi: Q,
    pub g_at: Q,
    pub rho_at: Q,
}

/// One wave sum: the indices summed term by term and the first index of the
/// geometric tail.
#[derive(Clone, Debug)]
pub struct WaveRecord {
    pub name: String,
    pub start: i64,
    pub summed: Vec<i64>,
    pub tail_from: i64,
}

fn valid(a: Q) -> bool {
    a.1 > 0
}

fn cmp(a: Q, b: Q) -> Ordering {
    ((a.0 as i128) * (b.1 as i128)).cmp(&((b.0 as i128) * (a.1 as i128)))
}

fn gcd(a: i128, b: i128) -> i128 {
    let (mut a, mut b) = (a.abs(), b.abs());
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

/// An exact rational in i128, reduced, denominator > 0.
#[derive(Clone, Copy, Debug, PartialEq)]
struct R(i128, i128);

impl R {
    fn new(p: i128, q: i128) -> R {
        let g = gcd(p, q).max(1);
        let s = if q < 0 { -1 } else { 1 };
        R(s * p / g, s * q / g)
    }
    fn from(a: Q) -> R {
        R::new(a.0 as i128, a.1 as i128)
    }
    fn add(self, o: R) -> R {
        R::new(self.0 * o.1 + o.0 * self.1, self.1 * o.1)
    }
    fn sub(self, o: R) -> R {
        R::new(self.0 * o.1 - o.0 * self.1, self.1 * o.1)
    }
}

/// p/q in lowest terms ("5/2", "3").
pub fn qtext(a: Q) -> String {
    let r = R::from(a);
    if r.1 == 1 {
        format!("{}", r.0)
    } else {
        format!("{}/{}", r.0, r.1)
    }
}

/// Check the bands against [u, y]. Returns the transcript line, or the reason.
pub fn check_bands(bands: &[BandRecord], u: Q, y: Q) -> Result<String, String> {
    if bands.is_empty() {
        return Err("no band was evaluated".to_string());
    }
    if !valid(u) || !valid(y) || cmp(u, y) != Ordering::Less {
        return Err(format!("the range [{}, {}] is empty or malformed", qtext(u), qtext(y)));
    }
    for b in bands {
        if !valid(b.lo) || !valid(b.hi) || !valid(b.g_at) || !valid(b.rho_at) {
            return Err(format!("band {}: a denominator is not positive", b.i));
        }
        if cmp(b.lo, b.hi) != Ordering::Less {
            return Err(format!("band {}: [{}, {}] is empty", b.i, qtext(b.lo), qtext(b.hi)));
        }
        if cmp(b.lo, u) == Ordering::Less || cmp(b.hi, y) == Ordering::Greater {
            return Err(format!("band {}: [{}, {}] is not inside [{}, {}]", b.i, qtext(b.lo), qtext(b.hi), qtext(u), qtext(y)));
        }
        if cmp(b.g_at, b.lo) != Ordering::Equal {
            return Err(format!("band {}: G evaluated at {}, not at the lower end {}", b.i, qtext(b.g_at), qtext(b.lo)));
        }
        if cmp(b.rho_at, b.hi) != Ordering::Equal {
            return Err(format!("band {}: radius evaluated at {}, not at the upper end {}", b.i, qtext(b.rho_at), qtext(b.hi)));
        }
    }
    for (k, a) in bands.iter().enumerate() {
        for b in bands.iter().skip(k + 1) {
            // interiors (a.lo, a.hi) and (b.lo, b.hi) are disjoint iff
            // max(lo) >= min(hi).
            let max_lo = if cmp(a.lo, b.lo) == Ordering::Less { b.lo } else { a.lo };
            let min_hi = if cmp(a.hi, b.hi) == Ordering::Less { a.hi } else { b.hi };
            if cmp(max_lo, min_hi) == Ordering::Less {
                return Err(format!(
                    "bands {} [{}, {}] and {} [{}, {}] overlap",
                    a.i, qtext(a.lo), qtext(a.hi), b.i, qtext(b.lo), qtext(b.hi)
                ));
            }
        }
    }
    let mut total = R(0, 1);
    for b in bands {
        total = total.add(R::from(b.hi).sub(R::from(b.lo)));
    }
    let want = R::from(y).sub(R::from(u));
    if total != want {
        return Err(format!(
            "the band lengths sum to {}/{}, not Y - U = {}/{}",
            total.0, total.1, want.0, want.1
        ));
    }
    let list: Vec<String> = bands.iter().map(|b| format!("[{}, {}]", qtext(b.lo), qtext(b.hi))).collect();
    Ok(format!(
        "cover check (exact rational arithmetic): the {} bands {} lie in [U, Y] = [{}, {}], are pairwise \
         interior-disjoint, and their lengths sum to {} = Y - U, so they cover [U, Y]; G at each lower end, \
         the radius at each upper end: PASSED",
        bands.len(),
        list.join(", "),
        qtext(u),
        qtext(y),
        if want.1 == 1 { format!("{}", want.0) } else { format!("{}/{}", want.0, want.1) }
    ))
}

/// Check the index cover of every wave sum. Returns the transcript line.
pub fn check_waves(waves: &[WaveRecord]) -> Result<String, String> {
    if waves.is_empty() {
        return Err("no wave sum was recorded".to_string());
    }
    let mut parts = Vec::new();
    for w in waves {
        if w.start < 0 {
            return Err(format!("{}: start index {} is negative", w.name, w.start));
        }
        if w.tail_from < 3 {
            return Err(format!("{}: the geometric tail starts at h = {} < 3, where the 72-rule does not hold", w.name, w.tail_from));
        }
        if w.tail_from < w.start {
            return Err(format!("{}: the tail starts at h = {}, below the start index {}", w.name, w.tail_from, w.start));
        }
        let want: Vec<i64> = (w.start..w.tail_from).collect();
        if w.summed != want {
            return Err(format!(
                "{}: the terms summed are h = {:?}, not h = {}..{} each once",
                w.name,
                w.summed,
                w.start,
                w.tail_from - 1
            ));
        }
        parts.push(format!(
            "{}: h = {}..{} term by term, h >= {} by the geometric tail",
            w.name,
            w.start,
            w.tail_from - 1,
            w.tail_from
        ));
    }
    Ok(format!(
        "wave index cover (exact integers): {}; each index h >= start exactly once: PASSED",
        parts.join("; ")
    ))
}
