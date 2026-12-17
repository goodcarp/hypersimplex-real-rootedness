//! sparse: a blind re-implementation, from the reading copy's Part F alone,
//! of the certificate `sparse-5.txt` (the author's `sparse6.py`), on the `ivl`
//! interval layer (MPFR, outward rounding).

pub mod closing;
pub mod cover;
pub mod driver;
pub mod exact;
pub mod gates;
pub mod large;
pub mod num;
pub mod slabs;
pub mod small;
pub mod spec;

#[cfg(test)]
mod tests;
