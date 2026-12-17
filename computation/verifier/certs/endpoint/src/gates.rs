//! The seven gates of the continuation to c >= 64, as the copy specifies
//! them (D.6 MACHINE, "the seven gates", `endpoint6.py` lines 31 to 37):
//! each gate is a conjunction evaluated at the single exact point c = 64,
//! with d = 968/1000.
//!
//!  1 quadratic tail floor:  c^3 >= 72,  c - 2 >= d c,  1 > d
//!  2 power coefficients:    8/d^3 < 9,  24/d^4 < 28
//!  3 decreasing log quotient: log(c-1) > (c-2)/(c-1),  1/(c-1) > 1/(c-1)^2
//!  4 first gradient:        (1 + 1/c) max(log(c-1)/(c-2), 2/(c-1)) < 1/10
//!  5 log tangent:           log(1 + c/2) < c/8,  1/(c+2) < 1/8
//!  6 gradient continuations: (9/4)(1/c + 2/c^2) < 1/10,  9/(2c) < 1/10,
//!                           28/c^2 < 1/10
//!  7 variance continuations: 81(1 + 9/c^3)/(2c^2) < 1/4,  9(1 + 9/c^3)/c < 1/4,
//!                           28(1 + 28/c^4)/c^2 < 1/4
//!
//! The passage from c = 64 to every c >= 64 is the hand monotonicity of D.6
//! and D.7; no line evaluates anything at c > 64 (as in the copy).

use crate::arith::{require, Check, Ctx, Refusal, Rel};
use ivl::Interval;

pub struct Gate {
    pub number: u32,
    pub name: &'static str,
    pub checks: Vec<Check>,
}

/// The seven gates at ratio `c` (the certificate uses c = 64; the self-test
/// uses another value to see a gate refuse).
pub fn gates_at(c: &Interval, cx: Ctx) -> Vec<Gate> {
    let one = cx.int(1);
    let two = cx.int(2);
    let d = cx.q(968, 1000);
    let cm1 = c - &one;
    let cm2 = c - &two;
    let c2 = c.powi(2);
    let c3 = c.powi(3);
    let c4 = c.powi(4);
    let tenth = cx.q(1, 10);
    let quarter = cx.q(1, 4);

    // gate 1
    let g1 = vec![
        Check::new("gate 1a", "c^3", c3.clone(), Rel::Ge, cx.int(72), "72"),
        Check::new("gate 1b", "c - 2", cm2.clone(), Rel::Ge, &d * c, "d*c"),
        Check::new("gate 1c", "1", one.clone(), Rel::Gt, d.clone(), "d = 968/1000"),
    ];
    // gate 2
    let g2 = vec![
        Check::new("gate 2a", "8/d^3", &cx.int(8) / &d.powi(3), Rel::Lt, cx.int(9), "9"),
        Check::new("gate 2b", "24/d^4", &cx.int(24) / &d.powi(4), Rel::Lt, cx.int(28), "28"),
    ];
    // gate 3
    let g3 = vec![
        Check::new("gate 3a", "log(c-1)", cm1.log(), Rel::Gt, &cm2 / &cm1, "(c-2)/(c-1)"),
        Check::new("gate 3b", "1/(c-1)", &one / &cm1, Rel::Gt, &one / &cm1.powi(2), "1/(c-1)^2"),
    ];
    // gate 4
    let first = &(&one + &(&one / c)) * &(&cm1.log() / &cm2).max(&(&two / &cm1));
    let g4 = vec![Check::new(
        "gate 4",
        "(1+1/c) max(log(c-1)/(c-2), 2/(c-1))",
        first,
        Rel::Lt,
        tenth.clone(),
        "1/10",
    )];
    // gate 5
    let g5 = vec![
        Check::new("gate 5a", "log(1+c/2)", (&one + &(c / &two)).log(), Rel::Lt, c / &cx.int(8), "c/8"),
        Check::new("gate 5b", "1/(c+2)", &one / &(c + &two), Rel::Lt, cx.q(1, 8), "1/8"),
    ];
    // gate 6
    let g6 = vec![
        Check::new(
            "gate 6a",
            "(9/4)(1/c + 2/c^2)",
            &cx.q(9, 4) * &(&(&one / c) + &(&two / &c2)),
            Rel::Lt,
            tenth.clone(),
            "1/10",
        ),
        Check::new("gate 6b", "9/(2c)", &cx.int(9) / &(&two * c), Rel::Lt, tenth.clone(), "1/10"),
        Check::new("gate 6c", "28/c^2", &cx.int(28) / &c2, Rel::Lt, tenth, "1/10"),
    ];
    // gate 7
    let nine_c3 = &one + &(&cx.int(9) / &c3);
    let g7 = vec![
        Check::new(
            "gate 7a",
            "81(1+9/c^3)/(2c^2)",
            &(&cx.int(81) * &nine_c3) / &(&two * &c2),
            Rel::Lt,
            quarter.clone(),
            "1/4",
        ),
        Check::new("gate 7b", "9(1+9/c^3)/c", &(&cx.int(9) * &nine_c3) / c, Rel::Lt, quarter.clone(), "1/4"),
        Check::new(
            "gate 7c",
            "28(1+28/c^4)/c^2",
            &(&cx.int(28) * &(&one + &(&cx.int(28) / &c4))) / &c2,
            Rel::Lt,
            quarter,
            "1/4",
        ),
    ];
    vec![
        Gate { number: 1, name: "quadratic tail floor", checks: g1 },
        Gate { number: 2, name: "power coefficients", checks: g2 },
        Gate { number: 3, name: "decreasing log quotient", checks: g3 },
        Gate { number: 4, name: "first gradient", checks: g4 },
        Gate { number: 5, name: "log tangent", checks: g5 },
        Gate { number: 6, name: "gradient continuations", checks: g6 },
        Gate { number: 7, name: "variance continuations", checks: g7 },
    ]
}

/// Require every conjunct of every gate, in order; the first one that is not
/// certified is the refusal. `at` names the point in the refusal ("c = 64").
pub fn require_gates(gates: &[Gate], at: &str) -> Result<(), Refusal> {
    for g in gates {
        for ck in &g.checks {
            require(&format!("gate {} ({}) at {}", g.number, g.name, at), ck)?;
        }
    }
    Ok(())
}
