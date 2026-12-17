//! The cover check, in exact rational arithmetic (i128 numerator and
//! denominator; the release profile keeps overflow checks on, so an
//! overflow is a panic, which the run reports as a refusal, never a wrap).
//!
//! A cover is a list of closed boxes with three rational coordinates and an
//! orientation (0 forward, 1 reversed; the radial check uses 0 only). The
//! domain is a box D = [lo1,hi1] x [lo2,hi2] x [lo3,hi3], taken once for each
//! required orientation. Two independent checks are made, and both must
//! pass:
//!
//! 1. `check_boxes` (measure and disjointness): every box lies in D and has
//!    lo <= hi in each coordinate; the boxes of one orientation are pairwise
//!    interior-disjoint (two closed boxes overlap in their interiors iff in
//!    every coordinate lo_a < hi_b and lo_b < hi_a; every pair whose first
//!    coordinates overlap so is compared, by a sweep); and the sum of the
//!    measures equals the measure of D times the number of orientations.
//!    Interior-disjoint closed boxes inside D whose measures add up to that
//!    of D leave no point of D uncovered: the uncovered part would be a
//!    nonempty relatively open subset of D, of positive measure.
//!
//! 2. `check_tree` (the complete-tree check, which is what the statement
//!    needs, because the third coordinate w-hat = w/W is normalised by a W
//!    that depends on the first two): the distinct first-coordinate intervals
//!    tile [lo1,hi1]; for each orientation and each of them, the distinct
//!    second-coordinate intervals of its boxes tile [lo2,hi2]; and for each
//!    (orientation, first, second) group the third-coordinate intervals tile
//!    [lo3,hi3]. "Tile" means: sorted by lower end, the first starts at lo,
//!    each next one starts where the previous one ends, each has positive
//!    width, and the last ends at hi. So every point of every fibre is
//!    covered and no two boxes of a group share interior points.

use std::cmp::Ordering;
use std::collections::BTreeMap;

/// A rational n/d with d > 0, in lowest terms.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Q {
    pub n: i128,
    pub d: i128,
}

fn gcd(mut a: i128, mut b: i128) -> i128 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

impl Q {
    pub fn new(n: i128, d: i128) -> Q {
        assert!(d != 0, "zero denominator");
        let (n, d) = if d < 0 { (-n, -d) } else { (n, d) };
        let g = gcd(n, d).max(1);
        Q { n: n / g, d: d / g }
    }
    pub fn int(n: i128) -> Q {
        Q { n, d: 1 }
    }
    pub fn add(self, o: Q) -> Q {
        Q::new(self.n * o.d + o.n * self.d, self.d * o.d)
    }
    pub fn sub(self, o: Q) -> Q {
        Q::new(self.n * o.d - o.n * self.d, self.d * o.d)
    }
    pub fn mul(self, o: Q) -> Q {
        Q::new(self.n * o.n, self.d * o.d)
    }
    pub fn cmp_q(self, o: Q) -> Ordering {
        (self.n * o.d).cmp(&(o.n * self.d))
    }
    pub fn lt(self, o: Q) -> bool {
        self.cmp_q(o) == Ordering::Less
    }
    pub fn le(self, o: Q) -> bool {
        self.cmp_q(o) != Ordering::Greater
    }
}

impl std::fmt::Display for Q {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if self.d == 1 {
            write!(f, "{}", self.n)
        } else {
            write!(f, "{}/{}", self.n, self.d)
        }
    }
}

/// A closed box with an orientation.
#[derive(Clone, Copy, Debug)]
pub struct QBox {
    pub orient: u8,
    pub lo: [Q; 3],
    pub hi: [Q; 3],
}

/// The domain: one box, taken once for each orientation in `orients`.
#[derive(Clone, Debug)]
pub struct Domain {
    pub lo: [Q; 3],
    pub hi: [Q; 3],
    pub orients: Vec<u8>,
}

impl Domain {
    pub fn measure(&self) -> Q {
        let mut m = Q::int(self.orients.len() as i128);
        for c in 0..3 {
            m = m.mul(self.hi[c].sub(self.lo[c]));
        }
        m
    }
}

/// What `check_boxes` established.
#[derive(Clone, Debug)]
pub struct BoxReport {
    pub boxes: usize,
    pub measure_sum: Q,
    pub domain_measure: Q,
    pub pairs_compared: u64,
}

fn box_measure(b: &QBox) -> Q {
    let mut m = Q::int(1);
    for c in 0..3 {
        m = m.mul(b.hi[c].sub(b.lo[c]));
    }
    m
}

fn interiors_overlap(a: &QBox, b: &QBox) -> bool {
    (0..3).all(|c| a.lo[c].lt(b.hi[c]) && b.lo[c].lt(a.hi[c]))
}

fn show(b: &QBox) -> String {
    format!(
        "orientation {} [{},{}] x [{},{}] x [{},{}]",
        b.orient, b.lo[0], b.hi[0], b.lo[1], b.hi[1], b.lo[2], b.hi[2]
    )
}

/// Check 1: inside the domain, pairwise interior-disjoint, measures sum to
/// the domain's.
pub fn check_boxes(dom: &Domain, boxes: &[QBox]) -> Result<BoxReport, String> {
    if boxes.is_empty() {
        return Err("no accepted cell".into());
    }
    let mut sum = Q::int(0);
    for b in boxes {
        if !dom.orients.contains(&b.orient) {
            return Err(format!("cell with an orientation outside the domain: {}", show(b)));
        }
        for c in 0..3 {
            if !(dom.lo[c].le(b.lo[c]) && b.lo[c].le(b.hi[c]) && b.hi[c].le(dom.hi[c])) {
                return Err(format!("cell not inside the domain: {}", show(b)));
            }
        }
        sum = sum.add(box_measure(b));
    }
    // pairwise interior-disjointness: sweep in the first coordinate
    let mut idx: Vec<usize> = (0..boxes.len()).collect();
    idx.sort_by(|&a, &b| {
        boxes[a].orient.cmp(&boxes[b].orient).then(boxes[a].lo[0].cmp_q(boxes[b].lo[0]))
    });
    let mut active: Vec<usize> = vec![];
    let mut pairs = 0u64;
    let mut cur_orient: Option<u8> = None;
    for &k in &idx {
        let b = &boxes[k];
        if cur_orient != Some(b.orient) {
            active.clear();
            cur_orient = Some(b.orient);
        }
        // keep only boxes whose first-coordinate interior can still meet b's
        active.retain(|&a| b.lo[0].lt(boxes[a].hi[0]));
        for &a in &active {
            pairs += 1;
            if interiors_overlap(&boxes[a], b) {
                return Err(format!(
                    "two accepted cells overlap in their interiors: {} and {}",
                    show(&boxes[a]),
                    show(b)
                ));
            }
        }
        active.push(k);
    }
    let dm = dom.measure();
    if sum.cmp_q(dm) != Ordering::Equal {
        return Err(format!("the measures of the accepted cells sum to {}, the domain's measure is {}", sum, dm));
    }
    Ok(BoxReport { boxes: boxes.len(), measure_sum: sum, domain_measure: dm, pairs_compared: pairs })
}

/// What `check_tree` established.
#[derive(Clone, Debug)]
pub struct TreeReport {
    pub first: usize,  // first-coordinate cells
    pub pairs: usize,  // (orientation, first) pairs
    pub groups: usize, // (orientation, first, second) groups
    pub second_per_first: Vec<usize>,
}

fn tiles(mut iv: Vec<(Q, Q)>, lo: Q, hi: Q) -> Result<(), String> {
    iv.sort_by(|a, b| a.0.cmp_q(b.0).then(a.1.cmp_q(b.1)));
    let mut at = lo;
    for (a, b) in &iv {
        if a.cmp_q(at) != Ordering::Equal {
            return Err(if a.lt(at) {
                format!("[{},{}] overlaps the cell ending at {}", a, b, at)
            } else {
                format!("gap from {} to {}", at, a)
            });
        }
        if !at.lt(*b) {
            return Err(format!("cell [{},{}] has no positive width", a, b));
        }
        at = *b;
    }
    if at.cmp_q(hi) != Ordering::Equal {
        return Err(format!("cells end at {}, not at {}", at, hi));
    }
    Ok(())
}

/// Check 2: the complete-tree check described at the head of this module.
pub fn check_tree(dom: &Domain, boxes: &[QBox]) -> Result<TreeReport, String> {
    let key = |q: Q| (q.n, q.d);
    // distinct first-coordinate intervals
    let mut firsts: BTreeMap<((i128, i128), (i128, i128)), (Q, Q)> = BTreeMap::new();
    for b in boxes {
        firsts.insert((key(b.lo[0]), key(b.hi[0])), (b.lo[0], b.hi[0]));
    }
    tiles(firsts.values().cloned().collect(), dom.lo[0], dom.hi[0])
        .map_err(|e| format!("first coordinate: {}", e))?;
    // per (orientation, first): distinct second-coordinate intervals
    type K2 = (u8, (i128, i128), (i128, i128));
    let mut seconds: BTreeMap<K2, BTreeMap<((i128, i128), (i128, i128)), (Q, Q)>> = BTreeMap::new();
    type K3 = (u8, (i128, i128), (i128, i128), (i128, i128), (i128, i128));
    let mut thirds: BTreeMap<K3, Vec<(Q, Q)>> = BTreeMap::new();
    for b in boxes {
        seconds
            .entry((b.orient, key(b.lo[0]), key(b.hi[0])))
            .or_default()
            .insert((key(b.lo[1]), key(b.hi[1])), (b.lo[1], b.hi[1]));
        thirds
            .entry((b.orient, key(b.lo[0]), key(b.hi[0]), key(b.lo[1]), key(b.hi[1])))
            .or_default()
            .push((b.lo[2], b.hi[2]));
    }
    // every required orientation is present for every first-coordinate cell
    for &(a, b) in firsts.values() {
        for &o in &dom.orients {
            if !seconds.contains_key(&(o, key(a), key(b))) {
                return Err(format!("orientation {} has no cell over [{},{}]", o, a, b));
            }
        }
    }
    let mut second_per_first = vec![];
    for ((o, a, b), m) in &seconds {
        if !dom.orients.contains(o) {
            return Err(format!("orientation {} is not in the domain", o));
        }
        tiles(m.values().cloned().collect(), dom.lo[1], dom.hi[1]).map_err(|e| {
            format!("second coordinate over orientation {} first [{}/{},{}/{}]: {}", o, a.0, a.1, b.0, b.1, e)
        })?;
        second_per_first.push(m.len());
    }
    for ((o, a, b, c, d), v) in &thirds {
        tiles(v.clone(), dom.lo[2], dom.hi[2]).map_err(|e| {
            format!(
                "third coordinate in the group orientation {} first [{}/{},{}/{}] second [{}/{},{}/{}]: {}",
                o, a.0, a.1, b.0, b.1, c.0, c.1, d.0, d.1, e
            )
        })?;
    }
    Ok(TreeReport { first: firsts.len(), pairs: seconds.len(), groups: thirds.len(), second_per_first })
}
