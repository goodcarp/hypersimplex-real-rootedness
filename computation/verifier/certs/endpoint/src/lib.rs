//! endpoint: a blind re-implementation, on the `ivl` interval layer over MPFR,
//! of the certificates that the author's transcript `endpoint-5.txt` stands
//! for (the counting lemma at ratios 22 <= c <= 64 and the threshold-12
//! constants), written from the reading copy's text alone (steps C.10, C.15,
//! C.17, C.18, D.2 to D.7). The binary is src/main.rs; this library holds
//! everything, so that the tests in tests/ can reach each function.
//!
//! Modules:
//!   arith     exact constants, the four certified comparisons, margins,
//!             refusals, outward printing
//!   domain    THE STATEMENT OF THE DOMAIN: every constant the domain names, once
//!   cover     the exact rational cover check
//!   slabs     (S1)-(S10) on one cell; the cover of [22,64]; the fallback
//!   gates     the seven gates at c = 64
//!   corner    the threshold-12 corner checks and the negative control
//!   cert      the certificate driver, the transcript, the RESULT line
//!   runner    one worker thread under a time limit
//!   selftest  the refusal cases
//!   compare   comparison with the copy's printed numbers (not certified)

pub mod arith;
pub mod cert;
pub mod compare;
pub mod corner;
pub mod cover;
pub mod domain;
pub mod gates;
pub mod runner;
pub mod selftest;
pub mod slabs;
