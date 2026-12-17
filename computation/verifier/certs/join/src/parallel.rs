//! Worker threads for the one parallel loop of the join (the direct size test of `cover.rs`).
//!
//! Item i of the list goes to thread i mod `threads`. A worker that panics does not hang the
//! run and does not end it with a panic: the panic is caught in the worker and becomes a
//! refusal ("worker thread panicked: ..."). Every worker checks, before each item, a shared
//! stop flag (set by the first worker that refuses or panics) and the deadline, so a refusal,
//! a panic or the time limit ends the loop promptly. Only std::thread is used.

use crate::exact::{Refuse, R};
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Instant;

/// The message of a panic payload, as text.
pub fn panic_text(p: &(dyn std::any::Any + Send)) -> String {
    if let Some(s) = p.downcast_ref::<&str>() {
        s.to_string()
    } else if let Some(s) = p.downcast_ref::<String>() {
        s.clone()
    } else {
        "a panic with no message".to_string()
    }
}

/// Run `f` on every item, on `threads` threads, and return the sum of the results. The first
/// refusal (or panic, or the deadline) stops every worker and is returned.
pub fn run_items<F>(items: &[i64], threads: usize, deadline: Instant, what: &str, f: F) -> R<u64>
where
    F: Fn(i64) -> R<u64> + Sync,
{
    if threads == 0 {
        return Err(Refuse(format!("{}: zero worker threads", what)));
    }
    let stop = AtomicBool::new(false);
    let results: Vec<R<u64>> = std::thread::scope(|s| {
        let handles: Vec<_> = (0..threads)
            .map(|tid| {
                let (f, stop) = (&f, &stop);
                s.spawn(move || -> R<u64> {
                    let body = || -> R<u64> {
                        let mut acc = 0u64;
                        for (i, &x) in items.iter().enumerate() {
                            if i % threads != tid {
                                continue;
                            }
                            if stop.load(Ordering::Relaxed) {
                                return Err(Refuse(format!("{}: {}", what, STOPPED)));
                            }
                            if Instant::now() > deadline {
                                return Err(Refuse(format!("{}: time limit exceeded", what)));
                            }
                            let v = f(x)?;
                            acc = match acc.checked_add(v) {
                                Some(a) => a,
                                None => return Err(Refuse(format!("{}: count overflow", what))),
                            };
                        }
                        Ok(acc)
                    };
                    let r = match catch_unwind(AssertUnwindSafe(body)) {
                        Ok(r) => r,
                        Err(p) => Err(Refuse(format!("{}: worker thread {} panicked: {}", what, tid, panic_text(p.as_ref())))),
                    };
                    if r.is_err() {
                        stop.store(true, Ordering::Relaxed);
                    }
                    r
                })
            })
            .collect();
        handles
            .into_iter()
            .map(|h| match h.join() {
                Ok(r) => r,
                // unreachable in practice: the body's panics are caught above
                Err(p) => Err(Refuse(format!("{}: worker thread panicked: {}", what, panic_text(p.as_ref())))),
            })
            .collect()
    });
    // report the first real refusal, not the "stopped" echo of the other workers
    let mut sum = 0u64;
    let mut errs: Vec<Refuse> = Vec::new();
    for r in results {
        match r {
            Ok(v) => sum = sum.checked_add(v).ok_or_else(|| Refuse(format!("{}: count overflow", what)))?,
            Err(e) => errs.push(e),
        }
    }
    if let Some(e) = errs.iter().find(|e| !e.0.ends_with(STOPPED)) {
        return Err(e.clone());
    }
    if let Some(e) = errs.into_iter().next() {
        return Err(e);
    }
    Ok(sum)
}

const STOPPED: &str = "stopped (another worker refused)";

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Duration;

    fn far() -> Instant {
        Instant::now() + Duration::from_secs(600)
    }

    #[test]
    fn sums_over_all_items() {
        let items: Vec<i64> = (1..=1000).collect();
        assert_eq!(run_items(&items, 6, far(), "t", |x| Ok(x as u64)).unwrap(), 500500);
        assert_eq!(run_items(&items, 1, far(), "t", |x| Ok(x as u64)).unwrap(), 500500);
    }

    #[test]
    fn a_panic_in_a_worker_is_a_refusal_not_a_hang() {
        let items: Vec<i64> = (1..=600).collect();
        let t0 = Instant::now();
        let r = run_items(&items, 6, far(), "t", |x| {
            if x == 5 {
                panic!("planted panic at item 5");
            }
            std::thread::sleep(Duration::from_millis(2));
            Ok(1)
        });
        let e = r.unwrap_err();
        assert!(e.0.contains("panicked") && e.0.contains("planted panic at item 5"), "{}", e.0);
        assert!(t0.elapsed() < Duration::from_secs(60));
    }

    /// After a worker panics, the others stop at their next item (the stop flag). Item 5 raises
    /// a flag just before it panics, and every other item waits for that flag, so the test does
    /// not depend on timing: without the stop flag all 599 other items would run.
    #[test]
    fn a_panic_stops_the_other_workers() {
        use std::sync::atomic::AtomicUsize;
        let items: Vec<i64> = (0..600).collect();
        let about_to_panic = AtomicBool::new(false);
        let after = AtomicUsize::new(0);
        let r = run_items(&items, 6, far(), "t", |x| {
            if x == 5 {
                about_to_panic.store(true, Ordering::SeqCst);
                panic!("planted panic at item 5");
            }
            let t0 = Instant::now();
            while !about_to_panic.load(Ordering::SeqCst) && t0.elapsed() < Duration::from_secs(20) {
                std::thread::sleep(Duration::from_millis(1));
            }
            std::thread::sleep(Duration::from_millis(5));
            after.fetch_add(1, Ordering::SeqCst);
            Ok(1)
        });
        assert!(r.unwrap_err().0.contains("planted panic at item 5"));
        let n = after.load(Ordering::SeqCst);
        assert!(n < 300, "{} items ran after the panic; the other workers did not stop", n);
    }

    #[test]
    fn a_refusal_stops_the_other_workers() {
        let items: Vec<i64> = (1..=100000).collect();
        let r = run_items(&items, 4, far(), "t", |x| if x == 7 { Err(Refuse("bad item 7".into())) } else { Ok(1) });
        assert_eq!(r.unwrap_err().0, "bad item 7");
    }

    #[test]
    fn the_deadline_is_honoured() {
        let items: Vec<i64> = (1..=100000).collect();
        let t0 = Instant::now();
        let r = run_items(&items, 3, Instant::now() + Duration::from_millis(200), "t", |_| {
            std::thread::sleep(Duration::from_millis(5));
            Ok(1)
        });
        assert!(r.unwrap_err().0.contains("time limit"));
        assert!(t0.elapsed() < Duration::from_secs(30));
    }
}
