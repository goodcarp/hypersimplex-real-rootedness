//! The statement this program checks: every domain constant of sparse-5,
//! written once, here.
//!
//! The cover check (`cover.rs`), the closing checks (`closing.rs`) and the
//! RESULT line's domain text take their numbers from here. The meshes
//! (`small.rs`, `large.rs`), the slab rule (`slabs.rs`) and the gates
//! (`gates.rs`) keep their own copies of these numbers inside their formulas
//! (moving them would mean editing the arithmetic). The closing checks compare
//! the constants the meshes and gates used with the ones stated here, and the
//! cover check checks the cover against what is stated here, so a constant
//! changed in one place only makes the run refuse.
//!
//! Every number is pinned again, from the reading copy (Part F) and from
//! `lean/Hypersimplex/Ownership.lean`, by tests/domain.rs.

use ivl::Interval;

/// A rational constant num/den of the statement. Its interval is
/// `Interval::from_ratio(num, den)` (the outward enclosure). It is printed as
/// an integer when den = 1, as a decimal when den is a power of ten (".45",
/// "12.01"), and as "num/den" otherwise ("1/4").
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rat {
    pub num: i64,
    pub den: i64,
}

impl Rat {
    pub const fn new(num: i64, den: i64) -> Rat {
        Rat { num, den }
    }

    pub fn iv(&self, prec: u32) -> Interval {
        Interval::from_ratio(self.num, self.den, prec)
    }

    /// The number as the copy writes it.
    pub fn text(&self) -> String {
        if self.den == 1 {
            return self.num.to_string();
        }
        let mut d = self.den;
        let mut digits = 0usize;
        while d % 10 == 0 {
            d /= 10;
            digits += 1;
        }
        if d == 1 && self.num >= 0 {
            let s = format!("{:0>width$}", self.num, width = digits + 1);
            let (int, frac) = s.split_at(s.len() - digits);
            let frac = frac.trim_end_matches('0');
            let int = if int == "0" { "" } else { int };
            if frac.is_empty() {
                return int.to_string();
            }
            return format!("{}.{}", int, frac);
        }
        let g = gcd(self.num, self.den);
        format!("{}/{}", self.num / g, self.den / g)
    }
}

fn gcd(a: i64, b: i64) -> i64 {
    let (mut a, mut b) = (a.abs(), b.abs());
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a.max(1)
}

/// "num/den" reduced, or the integer when it divides.
pub fn frac_text(num: i64, den: i64) -> String {
    let g = gcd(num, den);
    if den / g == 1 {
        (num / g).to_string()
    } else {
        format!("{}/{}", num / g, den / g)
    }
}

/// A ratio c given in hundredths, as the copy writes it: "22", "10^6", "22.66".
pub fn c_text(hundredths: u64) -> String {
    if hundredths % 100 != 0 {
        return format!("{}.{:02}", hundredths / 100, hundredths % 100);
    }
    let c = hundredths / 100;
    let mut e = 0u32;
    let mut x = c;
    while x >= 10 && x % 10 == 0 {
        x /= 10;
        e += 1;
    }
    if x == 1 && e >= 3 {
        format!("10^{}", e)
    } else {
        c.to_string()
    }
}

// ---------------------------------------------------------------- ratios c

/// The ratio range of both meshes, in hundredths: c in [22, 10^6] (F.12, F.16).
pub const C_LO_HUNDREDTHS: u64 = 2_200;
pub const C_HI_HUNDREDTHS: u64 = 100_000_000;

/// The slab rule of F.12: c1 = min(10^6, ceil(103 c0)/100), starting at c0 = 22.
pub const SLAB_RULE_PERCENT: u64 = 103;

// ---------------------------------------------------------------- ranks k

/// Least rank of the statement (both meshes): k >= 65.
pub const K_MIN: u128 = 65;

/// Rank slabs of the small sections (F.12): k_hi = min(ceil(11 k_lo/10),
/// ceil(100 c1^3) + 1), while k_lo <= 100 c1^3.
pub const RANK_GROWTH_NUM: u128 = 11;
pub const RANK_GROWTH_DEN: u128 = 10;
pub const K_MAX_COEF: u128 = 100;
pub const RANK_CAP_PLUS: u128 = 1;

/// The hypothesis on n used by the rank-loop stop: n e^{-c} <= .001.
pub const HYP_NUM: i64 = 1;
pub const HYP_DEN: i64 = 1000;
pub const HYP: Rat = Rat::new(HYP_NUM, HYP_DEN);

// ---------------------------------------------------------------- w

/// The ceiling on w of the meshes: w <= min(8, w_max(c, k)),
/// w_max(c, k) = 2 asinh(sqrt(3 c / k)) (F.1, lambda-bar = 12).
pub const W_CAP: i64 = 8;
pub const W_MAX_COEF: i64 = 3;

// ---------------------------------------------------------------- small sections (F.12)

/// delta_cell = n_up exp(16/(15 k_lo) - w_lo - C_cos c0 bern(16 w_hi/15)) < .45.
pub const SMALL_BOUND: Rat = Rat::new(45, 100);
pub const C_COS: Rat = Rat::new(998, 1000);
pub const SMALL_SCALE: Rat = Rat::new(16, 15);

// ---------------------------------------------------------------- large sections (F.16)

/// The omega-cells [i/128, (i+1)/128], i = 8..127, covering [1/16, 1].
pub const OMEGA_DEN: i64 = 128;
pub const OMEGA_I_FIRST: i64 = 8;
pub const OMEGA_I_LAST: i64 = 127;
/// The gap floors: .995 for i < 64 (omega <= 1/2), .998 for i >= 64.
pub const GAP_SPLIT_I: i64 = 64;
pub const GAP_FLOOR_LOW: Rat = Rat::new(995, 1000);
pub const GAP_FLOOR_HIGH: Rat = Rat::new(998, 1000);
/// base_cell < 1/4.
pub const LARGE_BOUND: Rat = Rat::new(1, 4);

// ---------------------------------------------------------------- gates (F.22)

/// The budget B_ang(12.01) + (1 + B_ang(21)) expm1(.45) + 1/18 < .775658.
pub const BUDGET_OMEGA_K: Rat = Rat::new(1201, 100);
pub const BUDGET_OMEGA_L: Rat = Rat::new(21, 1);
pub const BUDGET_DELTA: Rat = SMALL_BOUND;
pub const BUDGET_TAIL: Rat = Rat::new(1, 18);
pub const BUDGET_BOUND: Rat = Rat::new(775_658, 1_000_000);

/// The nineteen fixed-number inequalities of F.22, by the line of the
/// author's program each one comes from (the copy's table in F.22), and the
/// identity of line 57.
pub const GATE_LINES: [&str; 19] = [
    "43", "43", "44", "44", "45-47", "45-47", "48", "49", "49", "50", "51", "52", "53", "53", "54", "55", "55", "56", "56",
];
pub const IDENTITY_LINE: &str = "57";

/// The certificate's name, as in the author's transcript `sparse-5.txt`.
pub const CERTIFICATE: &str = "sparse-5";
pub const UNIT: &str = "sparse";

/// omega_lo of the first cell and omega_hi of the last, as text ("1/16", "1").
pub fn omega_range_text() -> (String, String) {
    (frac_text(OMEGA_I_FIRST, OMEGA_DEN), frac_text(OMEGA_I_LAST + 1, OMEGA_DEN))
}
