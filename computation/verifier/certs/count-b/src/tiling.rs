//! THE COVER CHECK, in exact rational arithmetic, run inside every
//! certificate after its cover closes and before its closing line.
//!
//! Two-dimensional covers (variance, gradient): the accepted cells, closed
//! rectangles [c0, c1] x [i0, i1] with exact rational ends, must
//!   1. each lie inside the statement's domain and have positive area;
//!   2. be pairwise interior-disjoint (every pair whose c-interiors meet is
//!      compared; the other pairs are disjoint already);
//!   3. have areas that sum exactly to the area of the domain.
//! Together these prove that the union of the accepted cells is the domain:
//! the union is closed, lies in the domain, and by 2 and 3 has the domain's
//! area, so it cannot miss a point of the domain (it would then miss a
//! relatively open set of positive area).
//!
//! One-dimensional covers (secant slabs): for each start cell [a, b] with
//! a < b the accepted slabs must lie inside [a, b], have positive length, be
//! pairwise interior-disjoint and have lengths summing to b - a; a start
//! singleton {a} must be accepted as itself and nothing else.
//!
//! The domain is passed in from the statement (`spec.rs`), never read off
//! the cover's own start cells.

use crate::q::Q;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Box2 {
    pub c0: Q,
    pub c1: Q,
    pub i0: Q,
    pub i1: Q,
}

impl Box2 {
    pub fn area(&self) -> Q {
        self.c1.sub(self.c0).mul(self.i1.sub(self.i0))
    }
}

fn show(b: &Box2) -> String {
    format!("[{}, {}] x [{}, {}]", b.c0, b.c1, b.i0, b.i1)
}

/// The two-dimensional check. Ok: a one-line report.
pub fn check_boxes(cells: &[Box2], dom: &Box2) -> Result<String, String> {
    if !(dom.c0 < dom.c1 && dom.i0 < dom.i1) {
        return Err(format!("the domain {} has no area", show(dom)));
    }
    if cells.is_empty() {
        return Err("no accepted cell".into());
    }
    for b in cells {
        if !(b.c0 < b.c1 && b.i0 < b.i1) {
            return Err(format!("the cell {} has no area", show(b)));
        }
        if !(dom.c0 <= b.c0 && b.c1 <= dom.c1 && dom.i0 <= b.i0 && b.i1 <= dom.i1) {
            return Err(format!("the cell {} is not inside the domain {}", show(b), show(dom)));
        }
    }
    let mut idx: Vec<usize> = (0..cells.len()).collect();
    idx.sort_by(|&a, &b| cells[a].c0.cmp(&cells[b].c0));
    let mut active: Vec<usize> = Vec::new();
    let mut compared: u64 = 0;
    for &k in &idx {
        let b = cells[k];
        // Sorted by c0: an earlier cell a has a.c0 <= b.c0, so the
        // c-interiors meet iff b.c0 < a.c1.
        active.retain(|&a| b.c0 < cells[a].c1);
        for &a in &active {
            compared += 1;
            let x = cells[a];
            if x.i0 < b.i1 && b.i0 < x.i1 {
                return Err(format!("the cells {} and {} overlap in their interiors", show(&x), show(&b)));
            }
        }
        active.push(k);
    }
    let mut total = Q::int(0);
    for b in cells {
        total = total.add(b.area());
    }
    if total != dom.area() {
        return Err(format!(
            "the areas of the {} cells sum to {}, not to the area {} of the domain {}",
            cells.len(),
            total,
            dom.area(),
            show(dom)
        ));
    }
    Ok(format!(
        "{} cells, each inside {}, pairwise interior-disjoint ({} pairs with meeting c-ranges compared), areas sum to {} = the area of the domain",
        cells.len(),
        show(dom),
        compared,
        total
    ))
}

/// The one-dimensional check for one start cell [a, b] (a <= b).
pub fn check_slabs(slabs: &[(Q, Q)], dom: (Q, Q)) -> Result<String, String> {
    let (a, b) = dom;
    if b < a {
        return Err(format!("the start cell [{}, {}] is empty", a, b));
    }
    if a == b {
        if slabs.len() == 1 && slabs[0] == (a, b) {
            return Ok(format!("{{{}}} accepted as itself", a));
        }
        return Err(format!("the singleton {{{}}} is not accepted as itself ({} slabs)", a, slabs.len()));
    }
    if slabs.is_empty() {
        return Err(format!("no accepted slab in [{}, {}]", a, b));
    }
    let mut s: Vec<(Q, Q)> = slabs.to_vec();
    for (x, y) in &s {
        if !(x < y) {
            return Err(format!("the slab [{}, {}] has no length", x, y));
        }
        if !(a <= *x && *y <= b) {
            return Err(format!("the slab [{}, {}] is not inside [{}, {}]", x, y, a, b));
        }
    }
    s.sort();
    for w in s.windows(2) {
        // sorted by the left end: consecutive disjointness gives pairwise
        if w[1].0 < w[0].1 {
            return Err(format!("the slabs [{}, {}] and [{}, {}] overlap", w[0].0, w[0].1, w[1].0, w[1].1));
        }
    }
    let mut total = Q::int(0);
    for (x, y) in &s {
        total = total.add(y.sub(*x));
    }
    if total != b.sub(a) {
        return Err(format!("the slab lengths in [{}, {}] sum to {}, not to {}", a, b, total, b.sub(a)));
    }
    Ok(format!("[{}, {}]: {} slabs, lengths sum to {}", a, b, s.len(), total))
}
