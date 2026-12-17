//! density-certs: blind re-implementation, on the ivl interval layer over
//! MPFR, of the two density certificates of chapter 6 (Part H of the reading
//! copy). The binary `density` (src/main.rs) is the command line; this
//! library holds everything else, so that the tests in tests/ can call it.
//!
//!   cert      the two certificates as complete runs, RESULT lines, the
//!             worker-thread guard (panic and time limit)
//!   density   certificate density-5 (H.4, H.10, H.14 to H.18, H.21)
//!   tail      certificate density-tail-5 (H.3, H.5, H.10, H.12, H.17 to H.23)
//!   funcs     exact constants; hcur, jabs, maj, G, ent
//!   gates     gate log: definite comparisons only, refusal, margins, notes
//!   cover     exact rational cover checks (bands, wave indices)
//!   domain    the statement of the domain: every domain constant, once
//!   closing   closing checks against that statement; the RESULT line
//!   refcheck  the 60-digit reference check of every gated quantity
//!   compare   the author's transcript balls as the copy prints them
//!   copyvals  the copy's hand numbers (not a certificate)
//!   probe     H.24 directions on a grid (not a certificate)

pub mod cert;
pub mod closing;
pub mod compare;
pub mod copyvals;
pub mod cover;
pub mod density;
pub mod domain;
pub mod funcs;
pub mod gates;
pub mod probe;
pub mod refcheck;
pub mod tail;
