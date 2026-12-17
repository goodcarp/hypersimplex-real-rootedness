//! count-b: a blind re-implementation, from the reading copy's text (Parts
//! C, D, E), of the certificates count-five-5, count-four-5,
//! count-extension-5 and count-infinite-5, on the MPFR interval layer `ivl`.
//! The binary (`src/main.rs`) is a thin command line over this library; the
//! library is also what the tests in `tests/` call.

pub mod ballemu;
pub mod budget;
pub mod certs;
pub mod closing;
pub mod cover;
pub mod fns;
pub mod fourier;
pub mod gates;
pub mod gradient;
pub mod limits;
pub mod q;
pub mod secant;
pub mod selftest;
pub mod spec;
pub mod tiling;
pub mod tilt;
pub mod variance;
