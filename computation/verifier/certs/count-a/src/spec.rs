//! The statements of the two certificates, in one place: every band, row,
//! start cell, floor and threshold, the orientations and the E.11 corner, as
//! exact rationals, as the reading copy states them (Part E: E.1, E.2, E.3,
//! E.6, E.10, E.11, E.13, E.14; Part D: D.11). The certificates are run from
//! these values, the cover checks use the domains written here, the closing
//! (`closing::close`) requires exactly the parts listed by `parts()`, and the
//! RESULT line's domain text is formatted from these values by
//! `domain_text()`. `tests/spec.rs` and `tests/statement.rs` pin every value
//! against the copy's numbers.
//!
//! Three constants of the text are also written inside formulas, where
//! moving them would mean editing the arithmetic: the corner u = 8, k = 65 of
//! E.10/E.11 (`single::e11_values`), the rank 65 of the secants
//! (`secant::pieces`, `k0 = 65` and `max(65, ...)`) and the bound 0.425 in
//! the E.6 prefactor (`single::e6_values`). `E11_CORNER`, `SEC_K0` and
//! `E6_PM_BOUND` state them here for the text; the formulas are pinned by the 60-digit reference
//! tests of `tests/functions.rs`.

use crate::closing::{e11_key, e1_key, e6_key, rect_key, sec_key, slab_key, PartKey};
use crate::q::Q;
use crate::single::{E11Params, RowE6};

/// The orientations of every cover and of the analytic slabs: forward
/// (B = 1, `false`) and reversed (B = c - 1, `true`), in this order.
pub const ORIENTATIONS: [bool; 2] = [false, true];

/// The corner (u, k) of the single E.10/E.11 evaluations (text only; the
/// formulas of `single::e11_values` are written at this corner).
pub const E11_CORNER: (i64, i64) = (8, 65);

/// The rank 65 of the secants: k0 = 65 at the first two indices and the
/// floor of k0 = max(65, ...) at j_act >= 3 (text only; written in
/// `secant::pieces`).
pub const SEC_K0: i64 = 65;

/// The point-mass bound 0.425 = 17/40 in the E.6 prefactor
/// 0.425/(low sqrt(v*)) (text only; written in `single::e6_values`).
pub const E6_PM_BOUND: (i64, i64) = (17, 40);

/// A closed rectangle [c_lo, c_hi] x [iota_lo, iota_hi].
#[derive(Clone, Copy, Debug)]
pub struct Domain2 {
    pub cl: Q,
    pub ch: Q,
    pub il: Q,
    pub ih: Q,
}

/// One secant cell (a closed slab, or a singleton when cl = ch) with its m.
#[derive(Clone, Copy, Debug)]
pub struct SecCell {
    pub cl: Q,
    pub ch: Q,
    pub m: i64,
}

#[derive(Clone, Debug)]
pub struct SecSpec {
    pub cells: Vec<SecCell>,
    pub js: Vec<i64>,
    pub lam0: i64,     // 0 for the first two indices (k0 = 65)
    pub pref: Q,
    pub first_two: bool,
    pub thr: Q,
    pub max_depth: u32, // depth limit of the first-two covers (17)
}

#[derive(Clone, Debug)]
pub struct LowSpec {
    pub n_e1: i64,
    pub z_e1: Q,
    pub pm_thr: Q,
    pub pref1_thr: Q,
    pub e11: E11Params,
    pub e11_thr: Q,
    pub grad_domain: Domain2,
    pub grad_starts: Vec<(Q, Q)>,
    pub grad_eps: Q,
    pub grad_depth: u32,
    pub secants: SecSpec,
    pub first_two: SecSpec,
}

#[derive(Clone, Debug)]
pub struct HighSpec {
    pub e6: RowE6,
    pub e11: E11Params,
    pub e11_thr: Q,
    pub var_domain: Domain2,
    pub var_starts: Vec<(Q, Q)>,
    pub var_floor: Q,
    pub grad_domain: Domain2,
    pub grad_starts: Vec<(Q, Q)>,
    pub grad_eps: Q,
    pub slab_lo: Q,
    pub slab_hi: Q,
    pub slab_w: Q,
    pub slab_eps: Q,
    pub secants: SecSpec,
}

fn q(n: i64, d: i64) -> Q {
    Q::ratio(n, d)
}

impl LowSpec {
    pub fn reading_copy() -> LowSpec {
        let mut ft_cells = vec![SecCell { cl: Q::int(2), ch: Q::int(2), m: 2 }];
        for m in 3..=22 {
            ft_cells.push(SecCell { cl: Q::int(m - 1), ch: Q::int(m), m });
        }
        LowSpec {
            n_e1: 132,
            z_e1: q(65, 3),
            pm_thr: q(17, 40),
            pref1_thr: q(61, 20),
            e11: E11Params { c0: Q::int(2), lam0: 8, eps: q(19, 100), pstar: q(61, 20), loose: true },
            e11_thr: q(853, 1000),
            grad_domain: Domain2 { cl: Q::int(2), ch: Q::int(4), il: Q::int(0), ih: q(1, 7) },
            grad_starts: vec![(q(4, 2), q(5, 2)), (q(5, 2), q(6, 2)), (q(6, 2), q(7, 2)), (q(7, 2), q(8, 2))],
            grad_eps: q(19, 100),
            grad_depth: 18,
            secants: SecSpec {
                cells: vec![
                    SecCell { cl: Q::int(2), ch: Q::int(2), m: 2 },
                    SecCell { cl: Q::int(2), ch: Q::int(3), m: 3 },
                    SecCell { cl: Q::int(3), ch: Q::int(4), m: 4 },
                ],
                js: (3..=7).collect(),
                lam0: 8,
                pref: q(61, 20),
                first_two: false,
                thr: q(99, 100),
                max_depth: 0,
            },
            first_two: SecSpec {
                cells: ft_cells,
                js: vec![1, 2],
                lam0: 0,
                pref: Q::int(11),
                first_two: true,
                thr: q(99, 100),
                max_depth: 17,
            },
        }
    }

    /// The parts the closing requires, each with the constants it must have
    /// been run and checked with, in the order they run.
    pub fn parts(&self) -> Vec<PartKey> {
        let mut v = vec![
            PartKey::single("e1", e1_key(self.n_e1, self.z_e1, self.pm_thr, self.pref1_thr)),
            PartKey::single("e11", e11_key(&self.e11, self.e11_thr)),
        ];
        for &rev in &ORIENTATIONS {
            v.push(PartKey::cover("gradient", rev, rect_key(&self.grad_domain, self.grad_eps)));
        }
        for &rev in &ORIENTATIONS {
            v.push(PartKey::cover("secants", rev, sec_key(&self.secants)));
        }
        for &rev in &ORIENTATIONS {
            v.push(PartKey::cover("first-two", rev, sec_key(&self.first_two)));
        }
        v
    }

    /// The statement agrees with itself: the secant cells tile one band,
    /// which is the gradient band (the headline names them as one band); the
    /// first-two cells tile their band.
    pub fn consistency(&self) -> Result<(), String> {
        let g = &self.grad_domain;
        let sb = band(&self.secants.cells)?;
        if sb != (g.cl, g.ch) {
            return Err(format!("the row-one secant band [{},{}] is not the D.11 band [{},{}]", sb.0, sb.1, g.cl, g.ch));
        }
        band(&self.first_two.cells)?;
        Ok(())
    }

    pub fn domain_text(&self) -> String {
        let e = &self.e11;
        let g = &self.grad_domain;
        let (sl, sh) = band(&self.secants.cells).unwrap_or((g.cl, g.ch));
        let (fl, fh) = band(&self.first_two.cells).unwrap_or((g.cl, g.ch));
        let (cu, ck) = E11_CORNER;
        format!(
            "ratio bands c in [{},{}] (D.11 and the row-one secants) and c in [{},{}] (first two indices), {}. \
E.1/E.2 at n = {}, z = {}: (n-1) d* z > n; core + far < {}; (core + far) sqrt(6 pi e (1 + 1/780)) < {}. \
E.10/E.11 row one at the corner u = {}, k = {}, c0 = {}, lambda0 = {}, eps = {}, {} trig, p* = {}: sine argument pi (1/(c0 lambda0) + 1/{}) < 1; U_c > 0; V_c > 0; r+ < 1; r- < 1; 7 V_c - 1/(2 lambda0) > 0; lambda0 V_c - 1/8 - 1/(8 + c0) > 0; budget (E.11.1) < {}. \
D.11: |Delta| < {} on c in [{},{}] x iota = 1/v in [{},{}] ({}). \
E.13 row one (lambda0 = {}, p* = {}): (E.12.2) < {} with U_sec > 0, V_sec > 0 and k0 Z_sec > 1, k0 = max({}, lambda0 u_min (1 + u_min/c_max)), for j_act = {} on {}. \
E.13(c)/E.14 first two indices: (E.12.2) variant < {} with k0 = {}, prefactor {}, U_sec > 0, V_sec > 0 at j_act = 2, k0 Z_sec > 1, for j_act = {} on {}.",
            sl.exact_str(),
            sh.exact_str(),
            fl.exact_str(),
            fh.exact_str(),
            orientations_text(&ORIENTATIONS),
            self.n_e1,
            self.z_e1.exact_str(),
            self.pm_thr.exact_str(),
            self.pref1_thr.exact_str(),
            cu,
            ck,
            e.c0.exact_str(),
            e.lam0,
            e.eps.exact_str(),
            if e.loose { "looser" } else { "sharp" },
            e.pstar.exact_str(),
            ck,
            self.e11_thr.exact_str(),
            self.grad_eps.exact_str(),
            g.cl.exact_str(),
            g.ch.exact_str(),
            g.il.exact_str(),
            g.ih.exact_str(),
            v_text(g),
            self.secants.lam0,
            self.secants.pref.exact_str(),
            self.secants.thr.exact_str(),
            SEC_K0,
            js_text(&self.secants.js),
            cells_text(&self.secants.cells),
            self.first_two.thr.exact_str(),
            SEC_K0,
            self.first_two.pref.exact_str(),
            js_text(&self.first_two.js),
            cells_text(&self.first_two.cells),
        )
    }
}

impl HighSpec {
    pub fn reading_copy() -> HighSpec {
        HighSpec {
            e6: RowE6 {
                nfl: 1161,
                zfl: Q::int(86),
                vstar: q(2, 3),
                beta_lo: q(1, 22),
                smax_hundredths: 300,
                low_floor: q(39, 100),
                pstar: q(7, 5),
            },
            e11: E11Params { c0: q(11, 2), lam0: 4, eps: q(23, 200), pstar: q(7, 5), loose: false },
            e11_thr: q(866, 1000),
            var_domain: Domain2 { cl: Q::int(9), ch: Q::int(22), il: Q::int(0), ih: Q::int(1) },
            var_starts: (10..=22).map(|m| (Q::int(m - 1), Q::int(m))).collect(),
            var_floor: q(2, 3),
            grad_domain: Domain2 { cl: Q::int(9), ch: Q::int(11), il: Q::int(0), ih: q(1, 7) },
            grad_starts: vec![(Q::int(9), Q::int(10)), (Q::int(10), Q::int(11))],
            grad_eps: q(23, 200),
            slab_lo: Q::int(11),
            slab_hi: Q::int(22),
            slab_w: q(1, 32),
            slab_eps: q(23, 200),
            secants: SecSpec {
                cells: (10..=22).map(|m| SecCell { cl: Q::int(m - 1), ch: Q::int(m), m }).collect(),
                js: (3..=7).collect(),
                lam0: 4,
                pref: q(7, 5),
                first_two: false,
                thr: q(99, 100),
                max_depth: 0,
            },
        }
    }

    /// The parts the closing requires, in the order they run.
    pub fn parts(&self) -> Vec<PartKey> {
        let mut v = vec![PartKey::single("e6", e6_key(&self.e6)), PartKey::single("e11", e11_key(&self.e11, self.e11_thr))];
        for &rev in &ORIENTATIONS {
            v.push(PartKey::cover("variance", rev, rect_key(&self.var_domain, self.var_floor)));
        }
        for &rev in &ORIENTATIONS {
            v.push(PartKey::cover("gradient", rev, rect_key(&self.grad_domain, self.grad_eps)));
        }
        for &rev in &ORIENTATIONS {
            v.push(PartKey::cover("slabs", rev, slab_key(self.slab_lo, self.slab_hi, self.slab_w, self.slab_eps)));
        }
        for &rev in &ORIENTATIONS {
            v.push(PartKey::cover("secants", rev, sec_key(&self.secants)));
        }
        v
    }

    /// The statement agrees with itself: the variance band, the secant band
    /// and the D.11 band (rectangles, then slabs) are one band, the one the
    /// headline names; the slab width divides the slab band.
    pub fn consistency(&self) -> Result<(), String> {
        let v = &self.var_domain;
        let g = &self.grad_domain;
        let sb = band(&self.secants.cells)?;
        if sb != (v.cl, v.ch) {
            return Err(format!("the row-five secant band [{},{}] is not the E.3 band [{},{}]", sb.0, sb.1, v.cl, v.ch));
        }
        if !(g.cl == v.cl && g.ch == self.slab_lo && self.slab_lo < self.slab_hi && self.slab_hi == v.ch) {
            return Err(format!(
                "the D.11 band [{},{}] and slabs [{},{}] do not make up the E.3 band [{},{}]",
                g.cl, g.ch, self.slab_lo, self.slab_hi, v.cl, v.ch
            ));
        }
        let n = (self.slab_hi - self.slab_lo) / self.slab_w;
        if !(self.slab_w > Q::int(0) && n.den() == 1) {
            return Err(format!("the slab width {} does not divide [{},{}]", self.slab_w, self.slab_lo, self.slab_hi));
        }
        Ok(())
    }

    pub fn domain_text(&self) -> String {
        let r = &self.e6;
        let e = &self.e11;
        let v = &self.var_domain;
        let g = &self.grad_domain;
        let nslabs = (self.slab_hi - self.slab_lo) / self.slab_w;
        let (cu, ck) = E11_CORNER;
        format!(
            "ratio band c in [{},{}], {}; row 9..22 and row five. \
E.6 row 9..22 at n_fl = {}, z_fl = {}, v* = {}, beta_lo = {}, s_max = {} ({} rectangles of width 1/100): s^2/(2 n_fl) < 1 and ph(s) < pi/2 at s = i/100 for i = 1..{}; z_fl (n_fl - 1) d* > n_fl; low > {}; {}/(low sqrt(v*)) < {}. \
E.10/E.11 larger({}, {}) at the corner u = {}, k = {}, c0 = {}, lambda0 = {}, eps = {}, {} trig, p* = {}: sine argument pi (1/(c0 lambda0) + 1/{}) < 1; U_c > 0; V_c > 0; r+ < 1; r- < 1; 7 V_c - 1/(2 lambda0) > 0; lambda0 V_c - 1/8 - 1/(8 + c0) > 0; budget (E.11.1) < {}. \
E.3: Var/V > {} on c in [{},{}] x iota = 1/v in [{},{}] ({}). \
D.11: |Delta| < {} on c in [{},{}] x iota = 1/v in [{},{}] ({}), and the analytic bounds c^2/(2((1+(c-2)/7)^8-1)) (forward) and c(c-1)/(e^(c-2)-1) (reversed) < {} on c in [{},{}] ({} closed slabs of width {}). \
E.13 row five (lambda0 = {}, p* = {}): (E.12.2) < {} with U_sec > 0, V_sec > 0 and k0 Z_sec > 1, k0 = max({}, lambda0 u_min (1 + u_min/c_max)), for j_act = {} on {}.",
            v.cl.exact_str(),
            v.ch.exact_str(),
            orientations_text(&ORIENTATIONS),
            r.nfl,
            r.zfl.exact_str(),
            r.vstar.exact_str(),
            r.beta_lo.exact_str(),
            Q::ratio(r.smax_hundredths, 100).exact_str(),
            r.smax_hundredths,
            r.smax_hundredths,
            r.low_floor.exact_str(),
            Q::ratio(E6_PM_BOUND.0, E6_PM_BOUND.1).exact_str(),
            r.pstar.exact_str(),
            e.c0.exact_str(),
            e.eps.exact_str(),
            cu,
            ck,
            e.c0.exact_str(),
            e.lam0,
            e.eps.exact_str(),
            if e.loose { "looser" } else { "sharp" },
            e.pstar.exact_str(),
            ck,
            self.e11_thr.exact_str(),
            self.var_floor.exact_str(),
            v.cl.exact_str(),
            v.ch.exact_str(),
            v.il.exact_str(),
            v.ih.exact_str(),
            v_text(v),
            self.grad_eps.exact_str(),
            g.cl.exact_str(),
            g.ch.exact_str(),
            g.il.exact_str(),
            g.ih.exact_str(),
            v_text(g),
            self.slab_eps.exact_str(),
            self.slab_lo.exact_str(),
            self.slab_hi.exact_str(),
            nslabs,
            self.slab_w.exact_str(),
            self.secants.lam0,
            self.secants.pref.exact_str(),
            self.secants.thr.exact_str(),
            SEC_K0,
            js_text(&self.secants.js),
            cells_text(&self.secants.cells),
        )
    }
}

/// The band [lo, hi] of a list of secant cells: the slabs (cl < ch) must
/// tile it and every singleton must lie in it.
pub fn band(cells: &[SecCell]) -> Result<(Q, Q), String> {
    if cells.is_empty() {
        return Err("a secant statement without cells".into());
    }
    let lo = cells.iter().map(|c| c.cl).min().unwrap();
    let hi = cells.iter().map(|c| c.ch).max().unwrap();
    let slabs: Vec<(Q, Q)> = cells.iter().filter(|c| c.cl < c.ch).map(|c| (c.cl, c.ch)).collect();
    if lo < hi {
        crate::tiling::check_intervals(lo, hi, &slabs).map_err(|e| format!("the secant cells do not tile [{},{}]: {}", lo, hi, e))?;
    }
    if let Some(c) = cells.iter().find(|c| c.cl > c.ch) {
        return Err(format!("a secant cell [{},{}] is empty", c.cl, c.ch));
    }
    Ok((lo, hi))
}

/// "both orientations (B = 1 and B = c - 1)", or the one orientation.
pub fn orientations_text(o: &[bool]) -> String {
    match o {
        [false, true] => "both orientations (B = 1 and B = c - 1)".into(),
        [false] => "the forward orientation only (B = 1)".into(),
        [true] => "the reversed orientation only (B = c - 1)".into(),
        _ => format!("the orientations {:?}", o),
    }
}

/// The values of v = 1/iota on [il, ih]: "every real v >= 7 and v = infinity".
pub fn v_text(d: &Domain2) -> String {
    if d.il.is_zero() {
        format!("every real v >= {} and v = infinity", (Q::int(1) / d.ih).exact_str())
    } else {
        format!("every real v in [{},{}]", (Q::int(1) / d.ih).exact_str(), (Q::int(1) / d.il).exact_str())
    }
}

/// "3..7" for a run of consecutive integers, else "1, 2, 5".
fn js_text(js: &[i64]) -> String {
    if js.len() >= 2 && js.windows(2).all(|w| w[1] == w[0] + 1) {
        format!("{}..{}", js[0], js[js.len() - 1])
    } else {
        js.iter().map(|j| j.to_string()).collect::<Vec<_>>().join(", ")
    }
}

/// "{2} (m = 2), [2,3] (m = 3), ..." with runs [m-1,m] (m = a..b) collapsed.
fn cells_text(cells: &[SecCell]) -> String {
    let mut parts: Vec<String> = Vec::new();
    let mut i = 0;
    while i < cells.len() {
        let c = cells[i];
        if c.cl == c.ch {
            parts.push(format!("{{{}}} (m = {})", c.cl.exact_str(), c.m));
            i += 1;
            continue;
        }
        // a run of unit slabs [m-1, m] with consecutive m
        let unit = |x: &SecCell| x.ch == Q::int(x.m) && x.cl == Q::int(x.m - 1);
        let mut k = i;
        while k + 1 < cells.len() && unit(&cells[k]) && unit(&cells[k + 1]) && cells[k + 1].m == cells[k].m + 1 {
            k += 1;
        }
        if k > i + 1 {
            parts.push(format!("[m-1,m] (m = {}..{})", cells[i].m, cells[k].m));
            i = k + 1;
        } else {
            parts.push(format!("[{},{}] (m = {})", c.cl.exact_str(), c.ch.exact_str(), c.m));
            i += 1;
        }
    }
    parts.join(", ")
}
