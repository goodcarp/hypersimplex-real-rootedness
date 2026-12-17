//! contour: the ten contour-prism certificates of chapter 7 (Parts I and J of
//! the reading copy), re-implemented blind in Rust on the `ivl` interval layer
//! (MPFR, outward rounding).
//!
//! The library holds the certifier of one cell (`cert`), the cover of a prism
//! with its exact cover check (`cover`, `check`), exact rationals (`q`), the
//! statement of every certificate, where each domain constant is written
//! once (`statement`), and one certificate from run to RESULT line with its
//! closing checks and the exit status of a list of certificates (`run`).
//! The binary `contour` (src/main.rs) is the command line. The items are
//! public so that the tests in tests/ can reach each function the crate adds
//! to the interval layer.

pub mod cert;
pub mod check;
pub mod cover;
pub mod probe;
pub mod q;
pub mod run;
pub mod statement;
