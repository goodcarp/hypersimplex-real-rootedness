//! The rectangle machinery shared by the gradient certificate (D.11) and the
//! variance floors (E.3): on a closed rectangle [c_lo, c_hi] x [i_lo, i_hi]
//! in (c, iota = 1/v), one orientation, the enclosures of c, iota, B, B rho,
//! tau = iota/(1 + B iota), and the saddle residual
//!     R(th) = tm(th) - rho + tau (B rho - tm(th tau))     (D.9, D-I)
//! at an exact rational trial point th, valid at every point of the rectangle.

use crate::num::Num;
use crate::q::Q;
use ivl::Interval;

#[derive(Clone, Copy, Debug)]
pub struct Rect {
    pub cl: Q,
    pub ch: Q,
    pub il: Q,
    pub ih: Q,
    pub rev: bool,
    pub depth: u32,
}

impl crate::cover::CellDesc for Rect {
    fn desc(&self) -> String {
        Rect::desc(self)
    }
    fn depth(&self) -> u32 {
        self.depth
    }
}

impl Rect {
    pub fn desc(&self) -> String {
        format!(
            "[c {} .. {}] x [iota {} .. {}] {} depth {}",
            self.cl,
            self.ch,
            self.il,
            self.ih,
            if self.rev { "reversed" } else { "forward" },
            self.depth
        )
    }
    pub fn halve_c(&self) -> Vec<Rect> {
        let mid = (self.cl + self.ch).half();
        vec![
            Rect { ch: mid, depth: self.depth + 1, ..*self },
            Rect { cl: mid, depth: self.depth + 1, ..*self },
        ]
    }
    pub fn halve_i(&self) -> Vec<Rect> {
        let mid = (self.il + self.ih).half();
        vec![
            Rect { ih: mid, depth: self.depth + 1, ..*self },
            Rect { il: mid, depth: self.depth + 1, ..*self },
        ]
    }
}

pub struct RectEnc {
    pub c: Interval,
    pub io: Interval,
    pub b: Interval,
    pub brho: Interval,
    pub inv_c: Interval,
    pub tau: Interval,
}

impl RectEnc {
    pub fn new(num: &Num, r: &Rect) -> RectEnc {
        let one = num.i(1);
        let c = num.q(r.cl).hull(&num.q(r.ch));
        let io = num.q(r.il).hull(&num.q(r.ih));
        let inv_c = &one / &c;
        let (b, brho) = if r.rev { (&c - &one, &one - &inv_c) } else { (one.clone(), inv_c.clone()) };
        // tau increases in iota and decreases in B: its range on the
        // rectangle is between tau at (i_lo, B_max) and at (i_hi, B_min),
        // both exact rationals.
        let (bmin, bmax) = if r.rev { (r.cl - Q::int(1), r.ch - Q::int(1)) } else { (Q::int(1), Q::int(1)) };
        let t_lo = r.il / (Q::int(1) + bmax * r.il);
        let t_hi = r.ih / (Q::int(1) + bmin * r.ih);
        let tau = num.q(t_lo).hull(&num.q(t_hi));
        RectEnc { c, io, b, brho, inv_c, tau }
    }

    /// The saddle residual at the exact rational th, on the whole rectangle.
    pub fn resid(&self, num: &mut Num, th: Q) -> Interval {
        let tmt = num.tm_q(th);
        let tht = &num.q(th) * &self.tau;
        let inner = &self.brho - &num.tm_range(&tht);
        &(&tmt - &self.inv_c) + &(&self.tau * &inner)
    }
}
