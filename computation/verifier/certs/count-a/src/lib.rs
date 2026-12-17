//! count-a: a blind re-implementation, on the `ivl` MPFR interval layer, of
//! the counting certificates count-low-6 and count-high-5 of the hypersimplex
//! proof, written from the reading copy's Parts C to E. The library holds
//! every computation; `src/main.rs` is the command line.

pub mod closing;
pub mod cover;
pub mod gradient;
pub mod num;
pub mod q;
pub mod rect;
pub mod secant;
pub mod single;
pub mod spec;
pub mod tiling;
pub mod variance;
