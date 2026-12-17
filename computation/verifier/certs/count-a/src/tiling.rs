//! The cover checks, in exact rational arithmetic, run inside every
//! certificate before its closing line: the accepted cells of a cover must
//! lie in the stated domain, have pairwise disjoint interiors, and their
//! measures must add up to the measure of the domain.
//!
//! Why this proves that the closed domain is covered (2-D): the union U of
//! finitely many closed rectangles is closed. If the rectangles lie in the
//! closed domain D, have disjoint interiors and their areas add up to the
//! area of D, then U has full measure in D, so D \ U is an open subset of D
//! of measure zero, hence empty relative to the interior, and U = D because
//! D is the closure of its interior. In particular the edge iota = 0 (the
//! limit v = infinity) is covered. 1-D slabs: the same with lengths; a
//! singleton cell {c} must be accepted as exactly that singleton.
//!
//! The domains come from `spec.rs`, not from the start cells, so a start
//! cell that is missing, or a cell lost during the bisection, is caught.

use crate::q::Q;
use crate::rect::Rect;
use crate::secant::Sec;
use crate::spec::{Domain2, SecSpec};
use std::collections::BTreeMap;

/// 2-D: rectangles (all of orientation `rev`) tiling `dom`.
pub fn check_rects(dom: &Domain2, rev: bool, cells: &[Rect]) -> Result<String, String> {
    if cells.is_empty() {
        return Err("no accepted cell".into());
    }
    for r in cells {
        if r.rev != rev {
            return Err(format!("cell {} has the wrong orientation", r.desc()));
        }
        if !(r.cl < r.ch && r.il < r.ih) {
            return Err(format!("cell {} has empty interior", r.desc()));
        }
        if !(dom.cl <= r.cl && r.ch <= dom.ch && dom.il <= r.il && r.ih <= dom.ih) {
            return Err(format!("cell {} is not inside the domain", r.desc()));
        }
    }
    // sweep in c; at equal c, removals before insertions (cells that only
    // touch along a line c = const are interior-disjoint)
    let mut ev: Vec<(Q, u8, usize)> = Vec::with_capacity(2 * cells.len());
    for (k, r) in cells.iter().enumerate() {
        ev.push((r.cl, 1, k));
        ev.push((r.ch, 0, k));
    }
    ev.sort_by(|a, b| a.0.cmp(&b.0).then(a.1.cmp(&b.1)).then(a.2.cmp(&b.2)));
    // the active iota intervals, keyed by (iota_lo, index); pairwise
    // interior-disjoint while no overlap has been found, so it is enough to
    // test the active interval with the largest iota_lo below the new iota_hi
    let mut active: BTreeMap<(Q, usize), Q> = BTreeMap::new();
    for &(_, typ, k) in &ev {
        let r = &cells[k];
        if typ == 0 {
            active.remove(&(r.il, k));
        } else {
            if let Some((&(plo, pk), &phi)) = active.range(..(r.ih, 0)).next_back() {
                if plo < r.ih && phi > r.il {
                    return Err(format!("cells {} and {} overlap in their interiors", cells[pk].desc(), r.desc()));
                }
            }
            active.insert((r.il, k), r.ih);
        }
    }
    let mut area = Q::int(0);
    for r in cells {
        area = area + (r.ch - r.cl) * (r.ih - r.il);
    }
    let full = (dom.ch - dom.cl) * (dom.ih - dom.il);
    if area != full {
        return Err(format!("the areas of the {} cells add up to {}, the domain's area is {}", cells.len(), area, full));
    }
    Ok(format!(
        "{} cells, all in [{},{}] x [{},{}], interiors pairwise disjoint, areas add up to {} = the area of the domain",
        cells.len(),
        dom.cl,
        dom.ch,
        dom.il,
        dom.ih,
        area
    ))
}

/// 1-D: closed intervals tiling [lo, hi] (lo < hi), or exactly the singleton
/// {lo} when lo = hi.
pub fn check_intervals(lo: Q, hi: Q, cells: &[(Q, Q)]) -> Result<String, String> {
    if lo == hi {
        if cells.len() == 1 && cells[0] == (lo, hi) {
            return Ok(format!("the singleton {{{}}}", lo));
        }
        return Err(format!("the singleton {{{}}} is not covered by exactly itself ({} cells)", lo, cells.len()));
    }
    if cells.is_empty() {
        return Err(format!("no accepted cell in [{}, {}]", lo, hi));
    }
    let mut v: Vec<(Q, Q)> = cells.to_vec();
    v.sort();
    let mut reach = lo;
    let mut total = Q::int(0);
    for &(a, b) in &v {
        if !(lo <= a && a < b && b <= hi) {
            return Err(format!("cell [{}, {}] is empty or not inside [{}, {}]", a, b, lo, hi));
        }
        if a < reach {
            return Err(format!("cell [{}, {}] overlaps an earlier cell (reach {})", a, b, reach));
        }
        reach = b;
        total = total + (b - a);
    }
    if total != hi - lo {
        return Err(format!("the lengths of the {} cells add up to {}, the length of [{}, {}] is {}", v.len(), total, lo, hi, hi - lo));
    }
    Ok(format!("{} cells tiling [{}, {}]", v.len(), lo, hi))
}

/// The secant covers of one orientation: every accepted slab must carry the
/// spec's (lambda0, prefactor, first_two) and orientation and belong to one
/// spec cell (by m) and one j_act of the spec; then each (cell, j_act) is
/// checked by `check_intervals`.
pub fn check_secants(spec: &SecSpec, rev: bool, cells: &[Sec]) -> Result<String, String> {
    let mut groups: BTreeMap<(i64, i64), Vec<(Q, Q)>> = BTreeMap::new();
    for s in cells {
        if s.rev != rev || s.lam0 != spec.lam0 || s.pref != spec.pref || s.first_two != spec.first_two {
            return Err(format!("cell {} does not carry the cover's parameters", s.desc()));
        }
        if !spec.js.contains(&s.j) || !spec.cells.iter().any(|c| c.m == s.m) {
            return Err(format!("cell {} has an (m, j_act) outside the statement", s.desc()));
        }
        groups.entry((s.m, s.j)).or_default().push((s.cl, s.ch));
    }
    let mut n = 0usize;
    for c in &spec.cells {
        if spec.cells.iter().filter(|d| d.m == c.m).count() != 1 {
            return Err(format!("two cells of the statement share m = {}", c.m));
        }
        for &j in &spec.js {
            let empty = Vec::new();
            let g = groups.get(&(c.m, j)).unwrap_or(&empty);
            check_intervals(c.cl, c.ch, g).map_err(|e| format!("m = {}, j_act = {}: {}", c.m, j, e))?;
            n += g.len();
        }
    }
    if n != cells.len() {
        return Err(format!("{} cells checked of {}", n, cells.len()));
    }
    Ok(format!(
        "{} cells; for each of the {} cells of the statement and each j_act = {:?} the accepted slabs tile the cell (singletons: exactly the singleton)",
        n,
        spec.cells.len(),
        spec.js
    ))
}
