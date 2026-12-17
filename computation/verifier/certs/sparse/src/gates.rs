//! The constant gates of F.22 (the copy's table, lines 43 to 57 of the
//! author's program): nineteen fixed-number inequalities and one exact
//! rational identity. Each inequality is certified with the layer's definite
//! comparisons (`lt`, `gt`), so it holds for every point of both enclosures.

use crate::num::{b_ang, bern, euler, ratio, Q};
use ivl::Interval;

pub struct Gate {
    pub line: &'static str,
    pub label: &'static str,
    pub statement: String,
    pub value: Interval,
    pub relation: &'static str, // "<" or ">"
    pub threshold: Interval,
    pub threshold_text: &'static str,
    pub ok: bool,
}

impl Gate {
    fn new(
        line: &'static str,
        label: &'static str,
        statement: &str,
        value: Interval,
        relation: &'static str,
        threshold: Interval,
        threshold_text: &'static str,
    ) -> Gate {
        let ok = match relation {
            "<" => value.lt(&threshold),
            ">" => value.gt(&threshold),
            _ => false,
        };
        Gate { line, label, statement: statement.to_string(), value, relation, threshold, threshold_text, ok }
    }

    /// Signed margin enclosure: threshold - value for "<", value - threshold for ">".
    pub fn margin(&self) -> Interval {
        if self.relation == "<" {
            &self.threshold - &self.value
        } else {
            &self.value - &self.threshold
        }
    }
}

pub struct GateReport {
    pub gates: Vec<Gate>,
    pub identity_ok: bool,
    pub identity_text: String,
    pub budget: Interval,
    pub large: Interval,
    pub b12: Interval,
    pub b21: Interval,
}

pub fn run(prec: u32) -> GateReport {
    let p = prec;
    let one = Interval::one(p);
    let two = Interval::from_i64(2, p);
    let pi = Interval::pi(p);
    let e = euler(p);
    let mut g: Vec<Gate> = Vec::new();

    // line 43: cosine floors
    g.push(Gate::new("43", "cosine floors", "cos(pi/61)", (&pi / &Interval::from_i64(61, p)).cos(), ">", ratio(998, 1000, p), ".998"));
    g.push(Gate::new("43", "cosine floors", "cos(pi/33)", (&pi / &Interval::from_i64(33, p)).cos(), ">", ratio(995, 1000, p), ".995"));

    // line 44: doubled modulus
    g.push(Gate::new(
        "44",
        "doubled modulus",
        "2 cos(2 pi/65)",
        &two * &(&(&two * &pi) / &Interval::from_i64(65, p)).cos(),
        ">",
        one.clone(),
        "1",
    ));
    g.push(Gate::new("44", "doubled modulus", "cos(pi/65)", (&pi / &Interval::from_i64(65, p)).cos(), ">", ratio(998, 1000, p), ".998"));

    // lines 45 to 47: all three charges
    let b12 = b_ang(&ratio(1201, 100, p));
    let b21 = b_ang(&Interval::from_i64(21, p));
    let large = &(&one + &b21) * &ratio(45, 100, p).expm1();
    let budget = &(&b12 + &large) + &ratio(1, 18, p);
    g.push(Gate::new("45-47", "all three charges", "large = (1+B_ang(21)) expm1(.45)", large.clone(), ">", ratio(6, 1000, p), ".006"));
    g.push(Gate::new(
        "45-47",
        "all three charges",
        "budget = B_ang(12.01) + large + 1/18",
        budget.clone(),
        "<",
        ratio(775658, 1_000_000, p),
        ".775658",
    ));

    // line 48: edge
    g.push(Gate::new("48", "edge", ".001 e^.4", &ratio(1, 1000, p) * &ratio(4, 10, p).exp(), "<", ratio(45, 100, p), ".45"));

    // line 49: large c radial floor
    let b128 = bern(&ratio(128, 15, p));
    g.push(Gate::new("49", "large c radial floor", "bern(128/15)", b128.clone(), ">", ratio(16, 10_000, p), ".0016"));
    g.push(Gate::new(
        "49",
        "large c radial floor",
        ".995 bern(128/15) log(16/15)",
        &(&ratio(995, 1000, p) * &b128) * &ratio(16, 15, p).log(),
        ">",
        ratio(1, 10_000, p),
        ".0001",
    ));

    // line 50: large w charge: 169 e * 125 * e^{-4.96*5}
    let lw = &(&(&Interval::from_i64(169, p) * &e) * &Interval::from_i64(125, p)) * &(-&(&ratio(496, 100, p) * &Interval::from_i64(5, p))).exp();
    g.push(Gate::new("50", "large w charge", "169 e 125 e^(-4.96*5)", lw, "<", ratio(1, 100, p), ".01"));

    // lines 51, 52: small sections beyond the mesh, at c = 10^6
    let c6 = Interval::from_i64(1_000_000, p);
    let k998_0016 = &ratio(998, 1000, p) * &ratio(16, 10_000, p);
    let lhs51 = &k998_0016 * &c6;
    let rhs51 = &(&Interval::from_i64(100, p) * &c6.powi(4)).log() + &one;
    g.push(Gate::new(
        "51",
        "small sections beyond mesh",
        ".998*.0016*c at c = 10^6",
        lhs51,
        ">",
        rhs51,
        "log(100 c^4) + 1 at c = 10^6",
    ));
    g.push(Gate::new("52", "small sections beyond mesh", ".998*.0016 vs 4/c at c = 10^6", k998_0016.clone(), ">", &Interval::from_i64(4, p) / &c6, "4/10^6"));

    // line 53: broad sections beyond the mesh, at c = 10^6
    let v53 = &(&(&Interval::from_i64(16, p) * &e) * &c6) * &(-&(&ratio(1, 10_000, p) * &c6)).exp();
    g.push(Gate::new("53", "broad sections beyond mesh", "16 e c e^(-.0001 c) at c = 10^6", v53, "<", ratio(25, 100, p), ".25"));
    g.push(Gate::new("53", "broad sections beyond mesh", "1/c at c = 10^6", &one / &c6, "<", ratio(1, 10_000, p), ".0001"));

    // line 54: large c doubling
    g.push(Gate::new(
        "54",
        "large c doubling",
        "log(1 + .998 e^-8)",
        (&ratio(998, 1000, p) * &(-&Interval::from_i64(8, p)).exp()).log1p(),
        ">",
        ratio(1, 10_000, p),
        ".0001",
    ));

    // line 55: large rank
    g.push(Gate::new("55", "large rank", "2 sqrt(3/100)", &two * &ratio(3, 100, p).sqrt(), "<", ratio(35, 100, p), ".35"));
    g.push(Gate::new(
        "55",
        "large rank",
        "pi^2 (16/15)^2 / 2",
        &(&pi.sqr() * &ratio(16, 15, p).sqr()) / &two,
        "<",
        Interval::from_i64(6, p),
        "6",
    ));

    // line 56: angular budgets
    let pi2_1430 = &pi.sqr() / &Interval::from_i64(22 * 65, p);
    g.push(Gate::new(
        "56",
        "angular budgets",
        "12 + pi^2/(22*65)",
        &Interval::from_i64(12, p) + &pi2_1430,
        "<",
        ratio(1201, 100, p),
        "12.01",
    ));
    g.push(Gate::new(
        "56",
        "angular budgets",
        "12 e^(8/15) + pi^2/(22*65)",
        &(&Interval::from_i64(12, p) * &ratio(8, 15, p).exp()) + &pi2_1430,
        "<",
        Interval::from_i64(21, p),
        "21",
    ));

    // line 57: the geometric tail identity, exact rationals:
    // (8/4^5) * (5 - 4/4) / (1 - 1/4)^2 == 1/18
    let lhs = Q::new(8, 1)
        .div(Q::int(4).pow(5))
        .mul(Q::int(5).sub(Q::new(4, 4)))
        .div(Q::int(1).sub(Q::new(1, 4)).pow(2));
    let identity_ok = lhs == Q::new(1, 18);
    let identity_text = format!("(8/4^5)(5-4/4)/(1-1/4)^2 = {}/{} ; 1/18 = 1/18 ; equal: {}", lhs.n, lhs.d, identity_ok);

    GateReport { gates: g, identity_ok, identity_text, budget, large, b12, b21 }
}
