//! One certificate from run to RESULT line, and the exit status of a list of
//! certificates (here and not in src/main.rs so that the
//! tests can reach it).
//!
//! A certificate is CLOSED only when (1) its cover closed, with the exact
//! cover check passed (`cover::run_prism`), (2) the closing checks of
//! `close` passed: the domain the cover check verified, the rank floor and
//! the acceptance floor that every cell record carried, and the cover's
//! input are the ones of the statement (src/statement.rs); the least lower
//! end exceeds the floor; the domain text, formatted from the statement,
//! reads back to the verified domain; and (3) every write and the flush of
//! its transcript succeeded. Otherwise it is REFUSED.

use crate::cert::{lo_str, Ctx, I};
use crate::cover::{run_prism, Closed, Options, Prism};
use crate::q::Q;
use crate::statement::{check_domain_text, Row};
use std::io::{self, Write};
use std::panic::{catch_unwind, AssertUnwindSafe};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Status {
    Closed,
    Refused,
}

/// The exit status of a list of certificate statuses: 0 when the list is not
/// empty and every certificate closed, 2 otherwise.
pub fn exit_code(statuses: &[Status]) -> i32 {
    if !statuses.is_empty() && statuses.iter().all(|s| *s == Status::Closed) {
        0
    } else {
        2
    }
}

/// The exit status of `contour all`: 0 only when the certificates run are
/// exactly the expected ones, each once, and every one closed; 2 otherwise.
pub fn all_exit_code(ran: &[(String, Status)], expected: &[String]) -> i32 {
    let complete = ran.len() == expected.len() && expected.iter().all(|e| ran.iter().filter(|(n, _)| n == e).count() == 1);
    let statuses: Vec<Status> = ran.iter().map(|(_, s)| *s).collect();
    if complete {
        exit_code(&statuses)
    } else {
        2
    }
}

/// A writer that remembers its first error (a write or a flush that
/// failed). `cover::run_prism` ignores write errors as it goes; the
/// certificate is refused afterwards if any occurred.
pub struct Tracked<'a> {
    inner: &'a mut dyn Write,
    pub error: Option<String>,
}

impl<'a> Tracked<'a> {
    pub fn new(inner: &'a mut dyn Write) -> Tracked<'a> {
        Tracked { inner, error: None }
    }
    fn note<T>(&mut self, r: io::Result<T>) -> io::Result<T> {
        if let Err(e) = &r {
            self.error.get_or_insert_with(|| e.to_string());
        }
        r
    }
}

impl<'a> Write for Tracked<'a> {
    fn write(&mut self, b: &[u8]) -> io::Result<usize> {
        let r = self.inner.write(b);
        let r = match r {
            Ok(0) if !b.is_empty() => Err(io::Error::new(io::ErrorKind::WriteZero, "the transcript took no bytes")),
            x => x,
        };
        self.note(r)
    }
    fn write_all(&mut self, b: &[u8]) -> io::Result<()> {
        let r = self.inner.write_all(b);
        self.note(r)
    }
    fn flush(&mut self) -> io::Result<()> {
        let r = self.inner.flush();
        self.note(r)
    }
}

/// Plain words for a RESULT reason: one line, no double quotes.
pub fn plain(s: &str) -> String {
    s.replace('"', "'").replace('\n', " ")
}

/// The fields of a CLOSED RESULT line.
pub struct Fields {
    pub cells: usize,
    pub depth: u32,
    pub least: I,
    pub prec: u32,
    pub domain: String,
}

pub fn result_closed(name: &str, f: &Fields) -> String {
    format!(
        "RESULT unit=contour certificate={} status=CLOSED cells={} depth={} least={} prec={} domain=\"{}\"",
        name,
        f.cells,
        f.depth,
        lo_str(&f.least, 12),
        f.prec,
        plain(&f.domain)
    )
}

pub fn result_refused(name: &str, reason: &str) -> String {
    format!("RESULT unit=contour certificate={} status=REFUSED reason=\"{}\"", name, plain(reason))
}

/// The closing checks of a closed cover (see the head of this file). On
/// success returns the RESULT fields and the transcript's closing line.
pub fn close(row: &Row, pr: &Prism, prec: u32, floor: &Q, c: &Closed) -> Result<(Fields, String), String> {
    let fail = |what: String| Err(format!("CLOSING CHECK FAILED: {}", what));
    let dom = row.domain();
    let input = (pr.name, pr.cl, pr.ch, pr.kfl, pr.tlo, pr.thi);
    let stated = (row.name, row.cl_q(), row.ch_q(), row.kfl, row.tlo_q(), row.thi_q());
    if input != stated {
        return fail(format!("the cover's input {:?} is not the statement {:?}", input, stated));
    }
    if c.report.domain != dom {
        return fail(format!(
            "the cover check verified [{},{}] x [0,1] x [{},{}], the statement of {} is [{},{}] x [0,1] x [{},{}]",
            c.report.domain.cl, c.report.domain.ch, c.report.domain.tlo, c.report.domain.thi, row.name, dom.cl, dom.ch, dom.tlo, dom.thi
        ));
    }
    if c.kfl != row.kfl {
        return fail(format!("the cell records carry the rank floor {}, the statement {}", c.kfl, row.kfl));
    }
    if c.floor != *floor {
        return fail(format!("the cell records carry the floor {}, the run's is {}", c.floor, floor));
    }
    if *floor < Q::int(0) {
        return fail(format!("the floor {} is negative", floor));
    }
    if c.leaves != c.report.leaves || c.depth != c.report.max_depth {
        return fail(format!(
            "cells {} and depth {} are not those of the verified list ({} and {})",
            c.leaves, c.depth, c.report.leaves, c.report.max_depth
        ));
    }
    let cx = Ctx::new(prec);
    if !(c.least.is_finite() && c.least.gt(&cx.qq(floor))) {
        return fail(format!("the least lower end {} is not above the floor {}", lo_str(&c.least, 12), floor));
    }
    let text = row.domain_text(floor);
    if let Err(e) = check_domain_text(&text, &c.report.domain, c.kfl, floor) {
        return fail(e);
    }
    let line = format!(
        "closing check: the cover check verified [{},{}] x [0,1] x [{},{}], the domain of the statement of {} (Table I.1); every cell record carries rank floor {} and floor {}; the domain text reads back to the verified domain; {} leaves, depth {}, least lower {} > {}: OK",
        dom.cl,
        dom.ch,
        dom.tlo,
        dom.thi,
        row.name,
        c.kfl,
        floor,
        c.report.leaves,
        c.report.max_depth,
        lo_str(&c.least, 12),
        floor
    );
    Ok((Fields { cells: c.report.leaves, depth: c.report.max_depth, least: c.least.clone(), prec, domain: text }, line))
}

/// What one certificate gave.
pub struct Outcome {
    pub name: String,
    pub status: Status,
    pub line: String,
    /// the least lower end, when closed
    pub least: Option<I>,
}

fn panic_text(e: &(dyn std::any::Any + Send)) -> String {
    if let Some(s) = e.downcast_ref::<&str>() {
        s.to_string()
    } else if let Some(s) = e.downcast_ref::<String>() {
        s.clone()
    } else {
        "no message".to_string()
    }
}

/// Test hook (read in every run; it can only refuse): with
/// CONTOUR_TEST_REFUSE=<certificate name> that certificate is refused
/// without being run. tests/results.rs uses it.
fn refused_by_hook(name: &str) -> bool {
    std::env::var("CONTOUR_TEST_REFUSE").map(|v| v.split(',').any(|x| x.trim() == name)).unwrap_or(false)
}

/// Runs one certificate: writes its transcript to `out`, ending with the
/// RESULT line (also printed to stdout when `echo`).
pub fn certificate(name: &str, row: &Row, floor: &Q, opt: &Options, out: &mut dyn Write, echo: bool) -> Outcome {
    let mut w = Tracked::new(out);
    let pr = row.prism();
    let verdict: Result<(Fields, String), String> = if refused_by_hook(name) {
        let _ = writeln!(w, "test hooks: CONTOUR_TEST_REFUSE names {} (this can only refuse)", name);
        Err("test hook CONTOUR_TEST_REFUSE: not run".to_string())
    } else if opt.floor != *floor {
        Err(format!("internal error: the options carry the floor {}, the certificate {}", opt.floor, floor))
    } else {
        match catch_unwind(AssertUnwindSafe(|| run_prism(&pr, opt, &mut w))) {
            Ok(Ok(c)) => close(row, &pr, opt.prec, floor, &c),
            Ok(Err(reason)) => Err(reason),
            Err(e) => Err(format!("internal error: the main thread panicked: {}", panic_text(&*e))),
        }
    };
    // a transcript that could not be written does not back a CLOSED line
    let _ = w.flush();
    let verdict = match (verdict, &w.error) {
        (Ok(_), Some(e)) => Err(format!("TRANSCRIPT WRITE FAILED: {}", e)),
        (v, _) => v,
    };
    let (mut line, mut status, least) = match verdict {
        Ok((f, closing)) => {
            let _ = writeln!(w, "{}", closing);
            (result_closed(name, &f), Status::Closed, Some(f.least))
        }
        Err(reason) => (result_refused(name, &reason), Status::Refused, None),
    };
    let _ = writeln!(w, "{}", line);
    let _ = w.flush();
    if status == Status::Closed {
        if let Some(e) = w.error.clone() {
            line = result_refused(name, &format!("TRANSCRIPT WRITE FAILED: {}", e));
            status = Status::Refused;
            let _ = writeln!(w, "{}", line);
            let _ = w.flush();
        }
    }
    if echo {
        println!("{}", line);
    }
    Outcome { name: name.to_string(), status, line, least: if status == Status::Closed { least } else { None } }
}
