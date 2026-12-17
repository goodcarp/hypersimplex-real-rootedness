//! D.11: the gradient certificate |Delta| < eps_row on rectangles in
//! (c, iota), iota in [0, 1/7] (every real v >= 7 and the limit v = inf), both
//! orientations; and the analytic bounds on [11, 22] in slabs of width 1/32.

use crate::cover::{refuse, Leaf, Refusal, Step};
use crate::num::{iv, Margin, Num};
use crate::q::Q;
use crate::rect::{Rect, RectEnc};
use ivl::Interval;

/// Enclosure of Delta = v(v+c)(phi'(v) - phi0'(v)) on the whole rectangle,
/// by identity (1) with the root of R bracketed by two 13-step bisections
/// (D.11 items 1 to 7). A residual R(32) that is not certainly negative is a
/// hard failure (D.11 item 4).
pub fn bound(num: &mut Num, r: &Rect) -> Result<Interval, Refusal> {
    let e = RectEnc::new(num, r);
    let zero = num.i(0);
    let r32 = e.resid(num, Q::int(32));
    if !r32.lt(&zero) {
        return Err(refuse(r.desc(), "R(32) < 0 (gradient bracket start)", format!("R(32) = {}", iv(&r32, 20))));
    }
    // first bisection: the lower end moves only on a certified positive sign
    let (mut lo, mut hi) = (Q::int(0), Q::int(32));
    for _ in 0..13 {
        let mid = (lo + hi).half();
        if e.resid(num, mid).gt(&zero) {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    let th_lo = lo;
    // second bisection, started at th_lo: the upper end moves only on a
    // certified negative sign
    let (mut lo, mut hi) = (th_lo, Q::int(32));
    for _ in 0..13 {
        let mid = (lo + hi).half();
        if e.resid(num, mid).lt(&zero) {
            hi = mid;
        } else {
            lo = mid;
        }
    }
    let th_hi = hi;
    let th = num.q(th_lo).hull(&num.q(th_hi));
    let lqr = num.lq_qrange(r.cl * r.il, r.ch * r.ih);
    let one = num.i(1);
    let inv1b = &one / &(&one + &(&e.b * &e.io));
    let tmr = num.tm_range(&(&th * &e.tau));
    let term3 = &(&th * &(&e.brho - &tmr)) * &inv1b.sqr();
    let bracket = &(&(&e.c * &lqr) - &(&e.b * &inv1b)) + &term3;
    Ok(&(&one + &(&e.c * &e.io)) * &bracket)
}

pub enum GradRule {
    /// gradient6.cover: depth limit, split in c if (dc)/8 > 7 (d iota)
    Low { max_depth: u32 },
    /// variance6.cover with span 1/7: split in c if (dc)/3 > 7 (d iota),
    /// else require d iota > 2^-16 and split in iota
    Rows,
}

pub fn grad_step(num: &mut Num, r: Rect, eps: Q, rule: &GradRule) -> Result<Step<Rect>, Refusal> {
    let d = bound(num, &r)?;
    let epsi = num.q(eps);
    let a = d.abs();
    if a.lt(&epsi) {
        let m = &epsi - &a;
        return Ok(Step::Accept(Leaf {
            margin: Margin::of(&m),
            value_s: iv(&d, 12),
            depth: r.depth,
            desc: r.desc(),
        }));
    }
    let dc = r.ch - r.cl;
    let di = r.ih - r.il;
    match rule {
        GradRule::Low { max_depth } => {
            if r.depth >= *max_depth {
                return Err(refuse(
                    r.desc(),
                    format!("|Delta| < {}", eps),
                    format!("not accepted at the depth limit {}; Delta = {}", max_depth, iv(&d, 20)),
                ));
            }
            if dc / Q::int(8) > Q::int(7) * di {
                Ok(Step::Split(r.halve_c()))
            } else {
                Ok(Step::Split(r.halve_i()))
            }
        }
        GradRule::Rows => {
            if dc / Q::int(3) > Q::int(7) * di {
                Ok(Step::Split(r.halve_c()))
            } else {
                if !(di > Q::ratio(1, 65536)) {
                    return Err(refuse(
                        r.desc(),
                        format!("|Delta| < {}", eps),
                        format!("iota width limit 2^-16 reached; Delta = {}", iv(&d, 20)),
                    ));
                }
                Ok(Step::Split(r.halve_i()))
            }
        }
    }
}

/// The analytic bound of D.11 on the closed slab c in [cl, ch] (evaluated on
/// the whole slab interval, so it encloses the range of the closed form):
/// forward c^2/(2((1+(c-2)/7)^8 - 1)), reversed c(c-1)/(e^(c-2) - 1).
pub fn slab_value(num: &Num, cl: Q, ch: Q, rev: bool) -> Interval {
    let one = num.i(1);
    let two = num.i(2);
    let c = num.q(cl).hull(&num.q(ch));
    if rev {
        &(&c * &(&c - &one)) / &(&c - &two).expm1()
    } else {
        let base = &one + &(&(&c - &two) / &num.i(7));
        &c.sqr() / &(&two * &(&base.powi(8) - &one))
    }
}

/// Result of the analytic slabs: every slab (exact ends, for the cover
/// check), its certified margin and description (in the order of `slabs`,
/// pushed together with it), the least certified margin and where.
pub struct SlabsResult {
    pub slabs: Vec<(Q, Q)>,
    pub margins: Vec<(Margin, String)>,
    pub least: Margin,
    pub least_value: String,
    pub least_desc: String,
}

/// The analytic bounds on [lo, hi] in slabs of width w (D.11: [11, 22],
/// w = 1/32), each < eps.
pub fn analytic_slabs(num: &Num, lo: Q, hi: Q, w: Q, eps: Q, rev: bool) -> Result<SlabsResult, Refusal> {
    let epsi = num.q(eps);
    let mut best: Option<(Margin, String, String)> = None;
    let mut slabs = Vec::new();
    let mut margins = Vec::new();
    let mut a = lo;
    while a < hi {
        let b = a + w;
        let val = slab_value(num, a, b, rev);
        // printed as k/den with den = 1/w when w is a unit fraction (e.g. 352/32)
        let ends = if w.num() == 1 {
            let den = w.den();
            format!("[{}/{}, {}/{}]", (a * Q::new(den, 1)).num(), den, (b * Q::new(den, 1)).num(), den)
        } else {
            format!("[{}, {}]", a, b)
        };
        let desc = format!("slab {} {}", ends, if rev { "reversed" } else { "forward" });
        if !val.lt(&epsi) {
            return Err(refuse(desc, format!("analytic |Delta| bound < {}", eps), iv(&val, 20)));
        }
        let m = Margin::of(&(&epsi - &val));
        if best.as_ref().map_or(true, |b| crate::num::precedes(&m, &desc, &b.0, &b.2)) {
            best = Some((m.clone(), iv(&val, 12), desc.clone()));
        }
        slabs.push((a, b));
        margins.push((m, desc));
        a = b;
    }
    let (least, least_value, least_desc) = match best {
        Some(b) => b,
        None => return Err(refuse(format!("[{}, {}]", lo, hi), "analytic slabs", "no slab")),
    };
    Ok(SlabsResult { slabs, margins, least, least_value, least_desc })
}
