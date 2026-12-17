//! The domain of every certificate, stated once.
//!
//! Every constant that says WHAT a certificate covers (ratio bands, rank
//! floor and ceilings, halves, the radial thresholds, the omega range, the
//! refusal width) is written here and nowhere else as a statement. The
//! binary builds the runs from it, the exact cover check of every run is made
//! against the boxes built here (not against the list of what happened to
//! run), and the domain text of every RESULT line is formatted from it.
//!
//! Some of these numbers also appear inside formulas of other modules, where
//! moving them would mean editing the arithmetic: 129 in cos(4 pi/129) and
//! W_zone(129, c_b) of the radial cell bound (radial.rs), 129 as the first
//! rank of the slabs (cover.rs), 11/25 and 3/10 in r_rad of the high charge
//! (prove.rs `rrad_rule`), and the eighths and 128ths of the cells. Those
//! formulas are left as they are; instead, before a CLOSED line, the binary
//! checks that the values the run used equal the ones stated here
//! (`check_rrad_rule`, `check_radial_constants` and the slab check in
//! main.rs).
//!
//! Sources: the reading copy, Part G, Table of G-T (cases (a) to (d)), the
//! machine table rows `zone6.py radial` and `zone6.py 6 7 215 reverse`,
//! `7 8 500`, `8 10 2800`, `10 22 19800`, and the MACHINE paragraphs of G.17
//! and G.19; Ownership.lean, the zone owners (`zoneSix` .. `zoneHigh`).

use crate::check::{Domain, Q};
use crate::cover::Spec;
use crate::num::{wzone, Ctx, Iv, Rat};
use crate::prove::rrad_rule;

/// The rank floor of every zone certificate (G.19, `129 <= k`) and the rank
/// of the radial check (G.17: W_zone(129, c_b) and cos(4 pi/129)).
pub const RANK_FLOOR: i64 = 129;

/// The c-cells are closed eighths [i/8, (i+1)/8] (G.17, G.19).
pub const C_DEN: i64 = 8;

/// The refusal depth of the w-hat bisection: a refused slab of width
/// 2^-DEPTH_LIMIT stops the run (G.19: 1/256). The default of --depth.
pub const DEPTH_LIMIT: u32 = 8;

/// One band of the radial check.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RadialBand {
    pub clo: i64,
    pub chi: i64,
    pub r_rad: Rat,
}

/// The radial base certificate (G.17).
#[derive(Clone, Copy, Debug)]
pub struct RadialDomain {
    pub bands: [RadialBand; 2],
    /// The rank in W_zone(rank, c_b) and cos(4 pi/rank).
    pub rank: i64,
    /// omega in [omega_lo, omega_hi] in closed cells of width 1/omega_den.
    pub omega_lo: Rat,
    pub omega_hi: Rat,
    pub omega_den: i64,
    /// A failing w-cell whose width is not certainly above this stops the run.
    pub min_width: Rat,
}

pub const RADIAL: RadialDomain = RadialDomain {
    bands: [RadialBand { clo: 6, chi: 9, r_rad: (11, 25) }, RadialBand { clo: 9, chi: 22, r_rad: (3, 10) }],
    rank: RANK_FLOOR,
    omega_lo: (1, 4),
    omega_hi: (1, 1),
    omega_den: 128,
    min_width: (1, 10000),
};

/// One signed zone certificate (G.19).
#[derive(Clone, Copy, Debug)]
pub struct ZoneDomain {
    pub name: &'static str,
    pub clo: i64,
    pub chi: i64,
    pub kmin: i64,
    pub kmax: i64,
    pub rev_only: bool,
    /// The copy's figure for the least margin (printed for comparison only).
    pub figure: &'static str,
    /// The author's transcript line, as the copy prints it (printed only).
    pub author_line: &'static str,
}

pub const ZONES: [ZoneDomain; 4] = [
    ZoneDomain {
        name: "six",
        clo: 6,
        chi: 7,
        kmin: RANK_FLOOR,
        kmax: 215,
        rev_only: true,
        figure: ".00834",
        author_line: "signed boxes 6 7 129 215 reverse only True leaves 183 minimum [0.008349351580 +/- 5.30e-14]",
    },
    ZoneDomain {
        name: "seven",
        clo: 7,
        chi: 8,
        kmin: RANK_FLOOR,
        kmax: 500,
        rev_only: false,
        figure: ".01095",
        author_line: "signed boxes 7 8 129 500 reverse only False leaves 524 minimum [0.01095392515 +/- 2.06e-12]",
    },
    ZoneDomain {
        name: "nine",
        clo: 8,
        chi: 10,
        kmin: RANK_FLOOR,
        kmax: 2800,
        rev_only: false,
        figure: ".06037",
        author_line: "signed boxes 8 10 129 2800 reverse only False leaves 1305 minimum [0.06037470522 +/- 9.29e-13]",
    },
    ZoneDomain {
        name: "high",
        clo: 10,
        chi: 22,
        kmin: RANK_FLOOR,
        kmax: 19800,
        rev_only: false,
        figure: ".78348",
        author_line: "signed boxes 10 22 129 19800 reverse only False leaves 12514 minimum [0.7834830580 +/- 2.45e-11]",
    },
];

/// The certificates of `zones all`, in order.
pub const CERTS: [&str; 5] = ["radial", "six", "seven", "nine", "high"];

pub fn zone(name: &str) -> Option<&'static ZoneDomain> {
    ZONES.iter().find(|z| z.name == name)
}

fn q(r: Rat) -> Q {
    Q::new(r.0 as i128, r.1 as i128)
}

fn rat_text(r: Rat) -> String {
    q(r).to_string()
}

impl ZoneDomain {
    pub fn spec(&self) -> Spec {
        Spec { clo: self.clo, chi: self.chi, kmax: self.kmax, rev_only: self.rev_only }
    }
    /// The c-cell indices i of the whole domain: c in [i/8, (i+1)/8].
    pub fn cells(&self) -> Vec<i64> {
        ((C_DEN * self.clo)..(C_DEN * self.chi)).collect()
    }
    /// The orientations of the domain (0 forward, 1 reversed).
    pub fn orients(&self) -> Vec<u8> {
        if self.rev_only {
            vec![1]
        } else {
            vec![0, 1]
        }
    }
    pub fn halves_text(&self) -> &'static str {
        if self.rev_only {
            "reversed half only"
        } else {
            "both halves (forward and reversed)"
        }
    }
    /// The whole domain in the coordinates (c, k, w-hat), for the cover check.
    pub fn check_box(&self) -> Domain {
        Domain {
            lo: [Q::int(self.clo as i128), Q::int(self.kmin as i128), Q::int(0)],
            hi: [Q::int(self.chi as i128), Q::int(self.kmax as i128), Q::int(1)],
            orients: self.orients(),
        }
    }
    /// The domain of the c-cells i_lo .. i_hi - 1 only (a partial run).
    pub fn part_box(&self, i_lo: i64, i_hi: i64) -> Domain {
        Domain {
            lo: [Q::new(i_lo as i128, C_DEN as i128), Q::int(self.kmin as i128), Q::int(0)],
            hi: [Q::new(i_hi as i128, C_DEN as i128), Q::int(self.kmax as i128), Q::int(1)],
            orients: self.orients(),
        }
    }
    /// The domain text of the RESULT line.
    pub fn text(&self) -> String {
        format!(
            "ratio c=n/k in [{},{}]; ranks {}<=k<={}; {}; w-hat=w/W_zone(k0,c1) in [0,1]; the lower bound (G.1.1) for M_s \
             is >= least on every slab of the cover; least = the smallest certified lower endpoint over the accepted slabs; \
             the high charge uses r_rad={} for c0<{} and r_rad={} otherwise, which the certificate radial certifies, not this one; \
             not checked by this program (copy G.19 with A-W, and G.3): that every node with curvature lambda=n/(u(u+c))<=4 \
             has w-hat in [0,1], and that the bound gives condition (G) at the node",
            self.clo,
            self.chi,
            self.kmin,
            self.kmax,
            self.halves_text(),
            rat_text(RADIAL.bands[0].r_rad),
            RADIAL.bands[0].chi,
            rat_text(RADIAL.bands[1].r_rad),
        )
    }
}

impl RadialBand {
    /// The band in the coordinates (c, omega, w-hat = w/W_zone(rank, c_b)).
    pub fn check_box(&self) -> Domain {
        Domain {
            lo: [Q::int(self.clo as i128), q(RADIAL.omega_lo), Q::int(0)],
            hi: [Q::int(self.chi as i128), q(RADIAL.omega_hi), Q::int(1)],
            orients: vec![0],
        }
    }
}

/// The domain text of the radial RESULT line. `least_band` is the band
/// whose margin is the printed least.
pub fn radial_text(least_band: &RadialBand) -> String {
    let b = &RADIAL.bands;
    format!(
        "ratio c in [{},{}] with r_rad={} and c in [{},{}] with r_rad={}; omega in [{},{}]; w in [0, W_zone({},c_b)] = \
         [0, 2 asinh sqrt(c_b/{})] on each eighth [c_a,c_b] of c; the right side of (G.17.1), with cos(4 pi/{}), is below \
         the r_rad of its band on every cell; least = the smaller of the two band margins, each r_rad minus the greatest \
         upper endpoint of the bound over that band; here the margin of the band [{},{}]; not checked by this program \
         (copy G.17): that this covers b_rad at every rank k>={}",
        b[0].clo,
        b[0].chi,
        rat_text(b[0].r_rad),
        b[1].clo,
        b[1].chi,
        rat_text(b[1].r_rad),
        rat_text(RADIAL.omega_lo),
        rat_text(RADIAL.omega_hi),
        RADIAL.rank,
        RADIAL.rank,
        RADIAL.rank,
        least_band.clo,
        least_band.chi,
        RADIAL.rank,
    )
}

/// The r_rad that prove.rs uses in the high charge (`rrad_rule` of the lower
/// end c0 of the c-cell) must be, at every c-cell of every band, the r_rad
/// that the radial certificate certifies on that band; and the bands must
/// cover, without gap, every c-cell of every zone.
pub fn check_rrad_rule() -> Result<(), String> {
    let b = &RADIAL.bands;
    if b[0].chi != b[1].clo {
        return Err(format!("the radial bands [{},{}] and [{},{}] do not meet", b[0].clo, b[0].chi, b[1].clo, b[1].chi));
    }
    for band in b {
        for i in (C_DEN * band.clo)..(C_DEN * band.chi) {
            let used = rrad_rule((i, C_DEN));
            if q(used).cmp_q(q(band.r_rad)) != std::cmp::Ordering::Equal {
                return Err(format!(
                    "r_rad of the high charge at c0 = {}/{} is {}/{}, but the radial band [{},{}] certifies {}",
                    i,
                    C_DEN,
                    used.0,
                    used.1,
                    band.clo,
                    band.chi,
                    rat_text(band.r_rad)
                ));
            }
        }
    }
    for z in &ZONES {
        if z.clo < b[0].clo || z.chi > b[1].chi {
            return Err(format!("the zone {} reaches outside the radial bands", z.name));
        }
    }
    Ok(())
}

/// Two intervals with equal endpoints (both defined).
pub fn same(a: &Iv, b: &Iv) -> bool {
    match (a.endpoints(), b.endpoints()) {
        (Some((al, ah)), Some((bl, bh))) => {
            al.cmp_f(bl) == Some(std::cmp::Ordering::Equal) && ah.cmp_f(bh) == Some(std::cmp::Ordering::Equal)
        }
        _ => false,
    }
}

/// The constants the radial check used, as it recorded them, against the
/// stated rank: cos(4 pi/rank) and W_zone(rank, c_b) at each c-cell, each
/// recomputed here from RADIAL.rank by the same operations and compared
/// endpoint for endpoint.
pub fn check_radial_constants(cos_t: &Iv, w_tops: &[(i64, Iv)], band: &RadialBand, cx: Ctx) -> Result<(), String> {
    let pi = cx.pi();
    let want_cos = (&(&cx.i(4) * &pi) / &cx.i(RADIAL.rank)).cos();
    if !same(cos_t, &want_cos) {
        return Err(format!("the radial check used a cosine other than cos(4 pi/{})", RADIAL.rank));
    }
    let want_cells: Vec<i64> = ((C_DEN * band.clo)..(C_DEN * band.chi)).collect();
    let got_cells: Vec<i64> = w_tops.iter().map(|(i, _)| *i).collect();
    if got_cells != want_cells {
        return Err(format!(
            "the radial band [{},{}] ran the c-cells {:?}, not every eighth of the band",
            band.clo, band.chi, got_cells
        ));
    }
    for (ic, w) in w_tops {
        if !same(w, &wzone((ic + 1, C_DEN), RADIAL.rank, cx)) {
            return Err(format!("the radial check used a w-range other than [0, W_zone({},{}/{})]", RADIAL.rank, ic + 1, C_DEN));
        }
    }
    Ok(())
}
