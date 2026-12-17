//! The exact check of a finished cover. It runs
//! inside every prism run, after the last cell and before the summary line,
//! in exact rational arithmetic (src/q.rs), and a run whose check fails is
//! refused. It does not trust the cover's bookkeeping: it is given the list
//! of accepted leaves and the list of refused (split) cells as the main
//! thread recorded them, and the prism's domain, and checks:
//!
//! 1. every leaf is a nondegenerate box inside the domain
//!    [c_lo, c_hi] x [0, 1] x [t_lo, t_hi];
//! 2. the leaves have pairwise disjoint interiors;
//! 3. the volumes of the leaves add up to the volume of the domain.
//!
//! 1 to 3 give that the union of the closed leaves is the closed domain: a
//! point of the domain outside that closed union would have a neighbourhood
//! of positive volume in the domain missed by every leaf, and the leaves'
//! interiors, being disjoint, would then have total volume less than the
//! domain's. And, as a second, independent check of the same fact:
//!
//! 4. the tree is complete: the roots are the eighths of the ratio band
//!    (I.1 item 2), no cell was evaluated twice, every refused cell has
//!    exactly its two halves by the split rule of I.1 item 4 among the
//!    evaluated cells, one level deeper, and every evaluated cell is a root
//!    or such a half.
//!
//! The halves of item 4 are computed here, not taken from the cover's own
//! split code, so that a defect in the split is seen.

use crate::q::Q;
use crate::statement::R_RANGE;

/// The r-range [0, 1] of every cover (src/statement.rs).
fn r_lo() -> Q {
    Q::int(R_RANGE.0)
}
fn r_hi() -> Q {
    Q::int(R_RANGE.1)
}
use std::collections::HashMap;

/// A closed box in the cover's coordinates (c, r, t), r = sqrt(k_fl / k),
/// with its depth in the tree.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Cell {
    pub clo: Q,
    pub chi: Q,
    pub r1: Q,
    pub r2: Q,
    pub t1: Q,
    pub t2: Q,
}

impl Cell {
    pub fn volume(&self) -> Q {
        self.chi.sub(self.clo).mul(self.r2.sub(self.r1)).mul(self.t2.sub(self.t1))
    }
}

/// The domain of a prism: [cl, ch] x [0, 1] x [tlo, thi].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Domain {
    pub cl: Q,
    pub ch: Q,
    pub tlo: Q,
    pub thi: Q,
}

/// What a passed check found. `domain` is the domain the leaves were
/// checked against, `leaves` the number of leaves of the checked list and
/// `max_depth` the largest depth among them: the RESULT line takes its
/// cells and depth from here.
#[derive(Clone, Debug)]
pub struct Report {
    pub domain: Domain,
    pub leaves: usize,
    pub max_depth: u32,
    pub roots: usize,
    pub refused: usize,
    pub evaluated: usize,
    pub volume: Q,
}

impl Report {
    pub fn line(&self, d: &Domain) -> String {
        format!(
            "cover check (exact rationals): {} leaves lie in the domain [{},{}] x [0,1] x [{},{}], have pairwise disjoint interiors, and their volumes add up to {}, the volume of the domain; tree check: {} roots, {} refused cells each replaced by its two halves, {} cells evaluated, none twice: OK",
            self.leaves, d.cl, d.ch, d.tlo, d.thi, self.volume, self.roots, self.refused, self.evaluated
        )
    }
}

/// The roots of I.1 item 2: [max(cl, i/8), min(ch, (i+1)/8)] for
/// i = floor(8 cl) .. floor(8 ch), empty ones skipped.
pub fn roots(d: &Domain) -> Vec<Cell> {
    let mut v = Vec::new();
    let i0 = Q::int(8).mul(d.cl).floor();
    let i1 = Q::int(8).mul(d.ch).floor();
    for i in i0..=i1 {
        let c0 = d.cl.max(Q::new(i, 8));
        let c1 = d.ch.min(Q::new(i + 1, 8));
        if c0 < c1 {
            v.push(Cell { clo: c0, chi: c1, r1: r_lo(), r2: r_hi(), t1: d.tlo, t2: d.thi });
        }
    }
    v
}

/// The two closed halves of a cell by the rule of I.1 item 4: the first
/// coordinate attaining the largest of 5 (c_hi - c_lo), r2 - r1,
/// (t2 - t1)/4, halved at its exact midpoint.
pub fn halves(b: &Cell) -> (Cell, Cell) {
    let wc = Q::int(5).mul(b.chi.sub(b.clo));
    let wr = b.r2.sub(b.r1);
    let wt = b.t2.sub(b.t1).mul(Q::new(1, 4));
    let (mut x, mut y) = (*b, *b);
    if wc >= wr && wc >= wt {
        let m = b.clo.add(b.chi).mul(Q::new(1, 2));
        x.chi = m;
        y.clo = m;
    } else if wr >= wt {
        let m = b.r1.add(b.r2).mul(Q::new(1, 2));
        x.r2 = m;
        y.r1 = m;
    } else {
        let m = b.t1.add(b.t2).mul(Q::new(1, 2));
        x.t2 = m;
        y.t1 = m;
    }
    (x, y)
}

fn inside(b: &Cell, d: &Domain) -> bool {
    d.cl <= b.clo
        && b.clo < b.chi
        && b.chi <= d.ch
        && r_lo() <= b.r1
        && b.r1 < b.r2
        && b.r2 <= r_hi()
        && d.tlo <= b.t1
        && b.t1 < b.t2
        && b.t2 <= d.thi
}

/// Check 1: every leaf is a nondegenerate box inside the domain.
pub fn check_inside(d: &Domain, leaves: &[(Cell, u32)]) -> Result<(), String> {
    for (b, _) in leaves {
        if !inside(b, d) {
            return Err(format!(
                "leaf [{},{}] x [{},{}] x [{},{}] is degenerate or not inside the domain",
                b.clo, b.chi, b.r1, b.r2, b.t1, b.t2
            ));
        }
    }
    Ok(())
}

/// Check 3: the volumes of the leaves add up to the volume of the domain.
/// Returns that volume.
pub fn check_volume(d: &Domain, leaves: &[(Cell, u32)]) -> Result<Q, String> {
    let dom = d.ch.sub(d.cl).mul(r_hi().sub(r_lo())).mul(d.thi.sub(d.tlo));
    let mut vol = Q::int(0);
    for (b, _) in leaves {
        vol = vol.add(b.volume());
    }
    if vol != dom {
        return Err(format!(
            "the leaves' volumes add up to {}, not to the volume {} of the domain (ratio {})",
            vol,
            dom,
            Q::new(vol.n * dom.d, vol.d * dom.n)
        ));
    }
    Ok(vol)
}

/// Check 2: the leaves have pairwise disjoint interiors.
pub fn check_disjoint(leaves: &[(Cell, u32)]) -> Result<(), String> {
    // sort by c_lo; a leaf can overlap only the later leaves whose c_lo is
    // below its c_hi.
    let mut s: Vec<Cell> = leaves.iter().map(|(b, _)| *b).collect();
    s.sort_by(|a, b| a.clo.cmp(&b.clo));
    for i in 0..s.len() {
        let a = &s[i];
        for b in &s[i + 1..] {
            if b.clo >= a.chi {
                break;
            }
            let r = a.r1.max(b.r1) < a.r2.min(b.r2);
            let t = a.t1.max(b.t1) < a.t2.min(b.t2);
            if r && t {
                return Err(format!(
                    "the interiors of [{},{}] x [{},{}] x [{},{}] and [{},{}] x [{},{}] x [{},{}] meet",
                    a.clo, a.chi, a.r1, a.r2, a.t1, a.t2, b.clo, b.chi, b.r1, b.r2, b.t1, b.t2
                ));
            }
        }
    }
    Ok(())
}

/// Check 4: the tree. Returns (number of roots, number of cells evaluated).
pub fn check_tree(d: &Domain, leaves: &[(Cell, u32)], refused: &[(Cell, u32)]) -> Result<(usize, usize), String> {
    let rs = roots(d);
    if rs.first().map(|r| r.clo) != Some(d.cl)
        || rs.last().map(|r| r.chi) != Some(d.ch)
        || rs.windows(2).any(|w| w[0].chi != w[1].clo)
    {
        return Err("the eighths do not tile the ratio band".to_string());
    }
    let mut seen: HashMap<Cell, (u32, bool)> = HashMap::new();
    for (b, dep) in leaves {
        if seen.insert(*b, (*dep, true)).is_some() {
            return Err(format!("cell [{},{}] x [{},{}] x [{},{}] evaluated twice", b.clo, b.chi, b.r1, b.r2, b.t1, b.t2));
        }
    }
    for (b, dep) in refused {
        if seen.insert(*b, (*dep, false)).is_some() {
            return Err(format!("cell [{},{}] x [{},{}] x [{},{}] evaluated twice", b.clo, b.chi, b.r1, b.r2, b.t1, b.t2));
        }
    }
    let mut expected: HashMap<Cell, u32> = HashMap::new();
    for r in &rs {
        expected.insert(*r, 0);
    }
    for (b, dep) in refused {
        let (x, y) = halves(b);
        expected.insert(x, dep + 1);
        expected.insert(y, dep + 1);
    }
    for (b, dep) in &expected {
        match seen.get(b) {
            None => {
                return Err(format!(
                    "cell [{},{}] x [{},{}] x [{},{}] (a root or a half of a refused cell) was never evaluated",
                    b.clo, b.chi, b.r1, b.r2, b.t1, b.t2
                ))
            }
            Some((d2, _)) if d2 != dep => {
                return Err(format!(
                    "cell [{},{}] x [{},{}] x [{},{}] has depth {} where the tree gives {}",
                    b.clo, b.chi, b.r1, b.r2, b.t1, b.t2, d2, dep
                ))
            }
            _ => {}
        }
    }
    for b in seen.keys() {
        if !expected.contains_key(b) {
            return Err(format!(
                "cell [{},{}] x [{},{}] x [{},{}] is neither a root nor a half of a refused cell",
                b.clo, b.chi, b.r1, b.r2, b.t1, b.t2
            ));
        }
    }
    Ok((rs.len(), seen.len()))
}

/// Checks 1 to 4 above, in the order 1, 3, 2, 4. `leaves` and `refused`
/// carry each cell's depth.
pub fn check_cover(d: &Domain, leaves: &[(Cell, u32)], refused: &[(Cell, u32)]) -> Result<Report, String> {
    if !(d.cl < d.ch && d.tlo < d.thi) {
        return Err(format!("empty domain [{},{}] x [0,1] x [{},{}]", d.cl, d.ch, d.tlo, d.thi));
    }
    if leaves.is_empty() {
        return Err("no leaf".to_string());
    }
    check_inside(d, leaves)?;
    let vol = check_volume(d, leaves)?;
    check_disjoint(leaves)?;
    let (nroots, evaluated) = check_tree(d, leaves, refused)?;
    let max_depth = leaves.iter().map(|(_, dep)| *dep).max().unwrap_or(0);
    Ok(Report { domain: *d, leaves: leaves.len(), max_depth, roots: nroots, refused: refused.len(), evaluated, volume: vol })
}
