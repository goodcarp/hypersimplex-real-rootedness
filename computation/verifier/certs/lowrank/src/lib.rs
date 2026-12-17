//! lowrank: a blind re-implementation, on the ivl MPFR interval layer, of the
//! low-rank certificates of the reading copy's part K (steps K.11 and K.14 to
//! K.25): for each rank 3 <= k <= 64, the count budgets of the first J_k
//! forward nodes are below 99/100, and the closed interval 0 <= X_r <= 1 is
//! covered, in each orientation, by closed dyadic cells on each of which the
//! sum Sum_0 + Sum_+ is below 999/1000, computed with outward rounding.
//!
//! The library holds the computation; src/main.rs is the command line.
//! Tests: tests/*.rs (cargo test --offline --release).

#![deny(unsafe_code)]

pub mod cell;
pub mod check;
pub mod count;
pub mod cover;
pub mod domain;
pub mod driver;
pub mod fmtx;
