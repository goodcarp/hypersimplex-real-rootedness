//! join: a blind re-implementation of the join of the hypersimplex proof (the author's
//! `join6.py`, transcript `join-6.txt`), written from the reading copy's Part L alone, in Rust,
//! with exact integers and rationals for the parse, the row tests and the cover, and the
//! interval layer `ivl` (MPFR, outward rounding) for the transcendental seam constants.
//! The command line is in `app.rs`; `src/main.rs` only calls it.

pub mod app;
pub mod closing;
pub mod cover;
pub mod cover_check;
pub mod domain;
pub mod exact;
pub mod inventory;
pub mod machine;
pub mod parallel;
pub mod seams;
pub mod sha256;
pub mod transcripts;

/// Working precision of the interval gates, in bits. The copy states 104 bits for the
/// author's join (L.14, `main` line 122); 128 is used here.
pub const PREC: u32 = 128;
