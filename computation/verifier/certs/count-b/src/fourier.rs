//! E.6: the Fourier lower bound `low` on the mass at the mean (in units
//! 1/sqrt(z_sum)) and the ratio prefactor 0.425/(low sqrt(v_*)), one
//! evaluation per row at (n_fl, z_fl).

use crate::q::Q;
use ivl::Interval;

pub struct Row {
    pub name: &'static str,
    pub vstar: Q,
    pub n_fl: i64,
    pub z_fl: Q,
    /// s_max in hundredths (260 or 300)
    pub smax_h: i64,
    pub floor: Q,
    pub pstar: Q,
    pub sk: SkUpper,
}

/// (sk/sqrt n)_upper.
pub enum SkUpper {
    /// sqrt(9 + 1/(beta_lo (1 + beta_lo))) / (v_* sqrt(n_fl))   (E.5, E.6)
    Beta(Q),
    /// sqrt((9/22 + 1)/129) / v_*                               (E.8, row six)
    RowSix,
}

pub struct Out {
    pub sk_up: Interval,
    pub ph_max: Interval,
    pub half_pi: Interval,
    pub rect_over_pi: Interval,
    pub tail_over_pi: Interval,
    pub far: Interval,
    pub decrease_test: Interval, // z_fl (n_fl - 1) d_* - n_fl > 0
    pub low: Interval,
    pub prefactor: Interval,
    pub max_s2_over_2n: Q,
    pub rectangles: i64,
}

/// Every requirement of the MACHINE paragraph of E.6; Err names the failed one.
pub fn evaluate(row: &Row, prec: u32) -> Result<Out, String> {
    let n = row.n_fl;
    let one = Interval::one(prec);
    let pi = Interval::pi(prec);
    let half_pi = &pi / &Interval::from_i64(2, prec);
    let vstar = row.vstar.iv(prec);
    let sk_up = match &row.sk {
        SkUpper::Beta(b) => {
            let inner = Q::int(9).add(Q::int(1).div(b.mul(Q::int(1).add(*b))));
            &inner.iv(prec).sqrt() / &(&vstar * &Interval::from_i64(n, prec).sqrt())
        }
        SkUpper::RowSix => &Q::r(9, 22).add(Q::int(1)).div(Q::int(129)).iv(prec).sqrt() / &vstar,
    };
    let a_ch = Q::r(23, 24).powi(2);
    let half = Interval::from_ratio(1, 2, prec);
    let s1 = half.sin();
    let dstar = &Interval::from_i64(4, prec) * &s1.sqr();
    let mut rect = Interval::zero(prec);
    let mut ph_max = Interval::zero(prec);
    let mut max_s2 = Q::int(0);
    let nq = Q::int(n);
    for i in 1..=row.smax_h {
        let s = Q::r(i, 100);
        let s2n = s.mul(s).div(nq.mul(Q::int(2)));
        if !(s2n < Q::int(1)) {
            return Err(format!("{}: s^2/(2 n_fl) < 1 fails at s = {}", row.name, s));
        }
        max_s2 = s2n;
        let t = Q::int(1).sub(s2n); // 1 - s^2/(2 n_fl), exact
        let ph = &sk_up * &s.powi(3).div(Q::int(6).mul(t)).iv(prec);
        if !ph.lt(&half_pi) {
            return Err(format!("{}: ph(s) < pi/2 not certified at s = {}", row.name, s));
        }
        let g = &t.iv(prec).powi(n) * &ph.cos();
        rect = &rect + &g;
        ph_max = ph;
    }
    let rect = &rect / &Interval::from_i64(100, prec);
    let smax = Q::r(row.smax_h, 100);
    // tail = (1 + a s^2/n)^(1 - n/2) n / (2 a s (n/2 - 1))
    let base = Q::int(1).add(a_ch.mul(smax).mul(smax).div(nq)).iv(prec);
    let expo = Q::r(2 - n, 2).iv(prec);
    let fac = nq.div(Q::int(2).mul(a_ch).mul(smax).mul(Q::r(n - 2, 2))).iv(prec);
    let tail = &base.powr(&expo) * &fac;
    let zf = row.z_fl.iv(prec);
    let nn = Interval::from_i64(n, prec);
    let decrease_test = &(&(&zf * &Interval::from_i64(n - 1, prec)) * &dstar) - &nn;
    if !decrease_test.gt(&Interval::zero(prec)) {
        return Err(format!("{}: z_fl (n_fl - 1) d_* > n_fl not certified", row.name));
    }
    let fbase = &one + &(&(&dstar * &zf) / &nn);
    let far = &zf.sqrt() * &fbase.powr(&Q::r(-n, 2).iv(prec));
    let rect_over_pi = &rect / &pi;
    let tail_over_pi = &tail / &pi;
    let low = &(&rect_over_pi - &tail_over_pi) - &far;
    if !low.gt(&row.floor.iv(prec)) {
        return Err(format!("{}: low > {} not certified: low = {}", row.name, row.floor, low.to_decimal_string(20)));
    }
    let prefactor = &Q::r(425, 1000).iv(prec) / &(&low * &vstar.sqrt());
    if !prefactor.lt(&row.pstar.iv(prec)) {
        return Err(format!("{}: prefactor < {} not certified", row.name, row.pstar));
    }
    Ok(Out {
        sk_up,
        ph_max,
        half_pi,
        rect_over_pi,
        tail_over_pi,
        far,
        decrease_test,
        low,
        prefactor,
        max_s2_over_2n: max_s2,
        rectangles: row.smax_h,
    })
}
