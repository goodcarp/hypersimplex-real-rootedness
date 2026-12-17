//! E.3: the certified variance floor Var/V > v_* on rectangles in (c, iota),
//! iota = 1/v in [0, 1] (every real v >= 1 and the limit v = inf), both
//! orientations.

use crate::cover::{refuse, Leaf, Refusal, Step};
use crate::num::{iv, Margin, Num};
use crate::q::Q;
use crate::rect::{Rect, RectEnc};
use ivl::Interval;

/// Lower bound for Var/V on the whole rectangle, or None (refusal of the
/// rectangle) when no trial value of th was certified as a lower bracket.
/// Steps 1 to 5 of the E.3 MACHINE paragraph.
pub fn ratio(num: &mut Num, r: &Rect) -> Option<Interval> {
    let e = RectEnc::new(num, r);
    let zero = num.i(0);
    let (mut lo, mut hi) = (Q::int(0), Q::int(32));
    for _ in 0..13 {
        let mid = (lo + hi).half();
        if e.resid(num, mid).gt(&zero) {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    if lo.is_zero() {
        return None;
    }
    let one = num.i(1);
    let two = num.i(2);
    // relative deficit bound c^2 (1+B iota)(1 - 2/c + (B-1) iota) / ((1+c iota) expm1(th_lo))
    let f1 = &one + &(&e.b * &e.io);
    let f2 = &(&one - &(&two * &e.inv_c)) + &(&(&e.b - &one) * &e.io);
    let den = &(&one + &(&e.c * &e.io)) * &num.q(lo).expm1();
    let deficit = &(&(&e.c.sqr() * &f1) * &f2) / &den;
    Some(&one - &deficit)
}

pub fn var_step(num: &mut Num, r: Rect, floor: Q) -> Result<Step<Rect>, Refusal> {
    let fl = num.q(floor);
    let v = ratio(num, &r);
    if let Some(v) = &v {
        if v.gt(&fl) {
            let m: Interval = v - &fl;
            return Ok(Step::Accept(Leaf {
                margin: Margin::of(&m),
                value_s: iv(v, 12),
                depth: r.depth,
                desc: r.desc(),
            }));
        }
    }
    let dc = r.ch - r.cl;
    let di = r.ih - r.il;
    if dc / Q::int(3) > di {
        Ok(Step::Split(r.halve_c()))
    } else {
        if !(di > Q::ratio(1, 65536)) {
            let shown = match &v {
                Some(v) => iv(v, 20),
                None => "refused (no certified lower bracket of the tilt)".into(),
            };
            return Err(refuse(r.desc(), format!("Var/V > {}", floor), format!("iota width limit 2^-16 reached; value {}", shown)));
        }
        Ok(Step::Split(r.halve_i()))
    }
}
