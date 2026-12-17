//! ivl: closed real intervals [lo, hi] with outward (directed) rounding on
//! MPFR, for the independent re-implementation of the interval
//! certificates.
//!
//! Soundness contract: every operation returns an interval that contains the
//! exact real result for every choice of reals in the input intervals, at any
//! precision; when no enclosure can be given the result is UNDEFINED, on
//! which every definite comparison (`lt`, `gt`, `excludes_zero`) is false and
//! `is_finite` is false. See SOUNDNESS.md.
//!
//! All `unsafe` code lives in the module `mpfr` (the hand-written binding);
//! the lint below makes that machine-checked for the rest of the crate.

#![deny(unsafe_code)]

pub mod interval;
pub mod mpfr;

pub use interval::{DecimalError, Interval, DEFAULT_PREC, FACTORIAL_MAX, TRIG_GUARD_BITS, TRIG_LOCATE_MAX_LOG2};
pub use mpfr::{mpfr_version, Float, Rnd, MAX_PREC, MIN_PREC};
