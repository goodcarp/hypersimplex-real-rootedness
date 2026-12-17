//! Running a certificate in one worker thread under a time limit.
//!
//! The work runs in a thread of its own; the calling thread waits on a
//! channel with a deadline. Three ways it can end:
//! - the worker sends its result: `Outcome::Done(Ok(..))` or a refusal;
//! - the worker panics: its end of the channel is dropped while it unwinds, the
//!   wait returns at once, and the panic message is recovered by joining the
//!   thread: `Outcome::Panicked`;
//! - the deadline passes first: `Outcome::TimedOut`. The worker is still
//!   running then; the caller must end the process (main does, with a
//!   refusal and a nonzero exit), since a thread cannot be killed.
//! In no case does the caller wait without a bound.
//!
//! The work returns plain data (strings, integers): an MPFR value cannot
//! leave the thread that made it.

use crate::arith::Refusal;
use std::sync::mpsc;
use std::thread;
use std::time::{Duration, Instant};

pub enum Outcome<T> {
    Done(Result<T, Refusal>),
    Panicked(String),
    TimedOut(Duration),
}

fn panic_text(p: Box<dyn std::any::Any + Send>) -> String {
    if let Some(s) = p.downcast_ref::<&str>() {
        (*s).to_string()
    } else if let Some(s) = p.downcast_ref::<String>() {
        s.clone()
    } else {
        "a panic with no message".to_string()
    }
}

/// Run `work` in a worker thread; wait at most `limit` for it.
pub fn run_limited<T, F>(limit: Duration, work: F) -> Outcome<T>
where
    T: Send + 'static,
    F: FnOnce() -> Result<T, Refusal> + Send + 'static,
{
    let (tx, rx) = mpsc::channel();
    let spawned = thread::Builder::new().name("endpoint-worker".to_string()).spawn(move || {
        let r = work();
        // the receiver may be gone after a time-out; nothing to do then
        let _ = tx.send(r);
    });
    let handle = match spawned {
        Ok(h) => h,
        Err(e) => return Outcome::Panicked(format!("the worker thread could not be started: {}", e)),
    };
    let t0 = Instant::now();
    match rx.recv_timeout(limit) {
        Ok(r) => {
            // the worker has sent and is about to return; joining is immediate
            let _ = handle.join();
            Outcome::Done(r)
        }
        Err(mpsc::RecvTimeoutError::Disconnected) => match handle.join() {
            Err(p) => Outcome::Panicked(panic_text(p)),
            Ok(()) => Outcome::Panicked("the worker ended without a result".to_string()),
        },
        Err(mpsc::RecvTimeoutError::Timeout) => Outcome::TimedOut(t0.elapsed()),
    }
}

/// Parse a time limit in seconds: a positive decimal number (at most 10^6).
pub fn parse_limit(s: &str) -> Result<Duration, String> {
    let v: f64 = s.parse().map_err(|_| format!("bad time limit {:?} (seconds expected)", s))?;
    if !v.is_finite() || v <= 0.0 || v > 1.0e6 {
        return Err(format!("time limit {:?} must be a number of seconds in (0, 1000000]", s));
    }
    Ok(Duration::from_secs_f64(v))
}

/// How one certificate run ended.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Status {
    Closed,
    Refused,
    /// the time limit, or a panic in the worker: the run did not finish
    Stopped { timed_out: bool },
}

/// The exit code for a status: 0 closed, 2 refused, 3 did not finish.
pub fn exit_code(s: Status) -> u8 {
    match s {
        Status::Closed => 0,
        Status::Refused => 2,
        Status::Stopped { .. } => 3,
    }
}

/// The exit code of `all`, from the statuses of the certificates in the
/// order run and the number of certificates the unit has: 0 only if there is
/// one status per certificate and every one is Closed; otherwise the largest
/// code of a status (2 refused, 3 did not finish), and at least 2 when a
/// certificate has no status.
pub fn all_exit_code(statuses: &[Status], expected: usize) -> u8 {
    let mut code = statuses.iter().map(|s| exit_code(*s)).max().unwrap_or(0);
    if statuses.len() != expected || statuses.is_empty() {
        code = code.max(exit_code(Status::Refused));
    }
    code
}

/// Run one certificate's work in a worker thread under `limit`; return the
/// block to print (its transcript and RESULT line, or only a RESULT line) and
/// how it ended. Refusals are also written to stderr.
pub fn run_block<F>(name: &str, limit: Duration, work: F) -> (String, Status)
where
    F: FnOnce() -> Result<crate::cert::Report, Refusal> + Send + 'static,
{
    use crate::cert::result_refused;
    match run_limited(limit, work) {
        Outcome::Done(Ok(rep)) => (format!("{}{}\n", rep.transcript, rep.result_line), Status::Closed),
        Outcome::Done(Err(r)) => {
            eprintln!("{}", r);
            let why = r.reason();
            let why = why.strip_prefix("REFUSED: ").unwrap_or(&why).to_string();
            (format!("{}\n", result_refused(name, &why)), Status::Refused)
        }
        Outcome::Panicked(msg) => {
            let why = format!("the worker thread panicked: {}", msg);
            eprintln!("REFUSED: {}", why);
            (format!("{}\n", result_refused(name, &why)), Status::Stopped { timed_out: false })
        }
        Outcome::TimedOut(d) => {
            let why = format!("the time limit of {:.3} s was reached before the certificate closed", d.as_secs_f64());
            eprintln!("REFUSED: {}", why);
            (format!("{}\n", result_refused(name, &why)), Status::Stopped { timed_out: true })
        }
    }
}
