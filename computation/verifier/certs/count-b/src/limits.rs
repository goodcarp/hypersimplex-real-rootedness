//! The process-wide time limit (`--time-limit SECONDS`). The cover driver
//! checks it before every cell, and the certificate runners (the row
//! certificates and count-infinite-5) check it at their start, between
//! sections and before closing, so a run that passes the limit stops with a refusal (one cell
//! evaluation takes well under a second).

use std::sync::OnceLock;
use std::time::{Duration, Instant};

static DEADLINE: OnceLock<(Instant, u64)> = OnceLock::new();

/// Set the limit, counted from now. Only the first call has an effect.
pub fn set_time_limit(secs: u64) {
    let _ = DEADLINE.set((Instant::now() + Duration::from_secs(secs), secs));
}

pub fn deadline() -> Option<Instant> {
    DEADLINE.get().map(|d| d.0)
}

pub fn expired_message() -> String {
    match DEADLINE.get() {
        Some((_, s)) => format!("the time limit of {} s was reached", s),
        None => "the time limit was reached".to_string(),
    }
}

/// Err once the limit has passed.
pub fn check() -> Result<(), String> {
    if let Some(d) = deadline() {
        if Instant::now() > d {
            return Err(expired_message());
        }
    }
    Ok(())
}
