//! zones: a clean-room re-implementation, written from the reading copy's
//! Part G (steps G.5 to G.19) alone, of the five zone certificates, on the
//! ivl outward-rounded interval layer over MPFR. The binary (src/main.rs)
//! runs the certificates; this library holds everything it computes, so that
//! the tests in tests/ can reach each function.
//!
//!   num      exact rational constants, endpoint printing, bern, Rem, W_zone
//!   prove    the bound (G.1.1) on one signed slab (G.5 to G.19)
//!   radial   the radial base check (G.17)
//!   cover    the cover of a signed domain (G.19) and the worker threads
//!   check    the exact rational cover check run before every closing line
//!   domain   the domain of every certificate, stated once
//!   result   the RESULT line, the least margin and the exit status

pub mod check;
pub mod cover;
pub mod domain;
pub mod num;
pub mod prove;
pub mod radial;
pub mod result;
