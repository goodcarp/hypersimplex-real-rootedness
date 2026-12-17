//! The RESULT line, the least margin, and the exit status, each from one
//! function, so that the binary and the tests use the same rules.
//!
//!   RESULT unit=zones certificate=NAME status=CLOSED cells=.. depth=.. least=.. prec=.. domain="..."
//!   RESULT unit=zones certificate=NAME status=REFUSED reason="..."
//!   RESULT unit=zones certificate=NAME status=PARTIAL reason="..."
//!
//! A PARTIAL line is printed by a run of part of a certificate (--cells):
//! the part passed its checks, but the certificate is not closed.

use crate::num::cmp_dec;

/// What a closed certificate reports, taken from the records its cover check
/// verified.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Closed {
    pub cells: u64,
    pub depth: u32,
    /// Plain decimal, a lower endpoint rounded down.
    pub least: String,
    pub domain: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outcome {
    Closed(Closed),
    Refused(String),
    Partial(String),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Status {
    Closed,
    Refused,
    Partial,
}

impl Outcome {
    pub fn status(&self) -> Status {
        match self {
            Outcome::Closed(_) => Status::Closed,
            Outcome::Refused(_) => Status::Refused,
            Outcome::Partial(_) => Status::Partial,
        }
    }
}

/// Exit status of a run of the certificates whose statuses are given, in
/// any number (one for a single certificate, five for `all`): 0 only if the
/// list is not empty and every certificate CLOSED; 2 if any was REFUSED (or
/// the list is empty); otherwise 3 (a partial run).
pub fn exit_code(statuses: &[Status]) -> i32 {
    if statuses.is_empty() || statuses.contains(&Status::Refused) {
        2
    } else if statuses.iter().all(|s| *s == Status::Closed) {
        0
    } else {
        3
    }
}

/// The least margin: the smallest of the given printed lower endpoints
/// (decimal strings, each already rounded down), compared exactly. None for
/// an empty list.
pub fn least<'a, I: IntoIterator<Item = &'a str>>(margins: I) -> Option<String> {
    let mut best: Option<&str> = None;
    for m in margins {
        best = match best {
            None => Some(m),
            Some(b) => {
                if cmp_dec(m, b) == std::cmp::Ordering::Less {
                    Some(m)
                } else {
                    Some(b)
                }
            }
        };
    }
    best.map(|s| s.to_string())
}

fn clean(s: &str) -> String {
    s.replace('"', "'").replace(['\n', '\r'], " ")
}

/// The RESULT line of one certificate.
pub fn line(name: &str, prec: u32, o: &Outcome) -> String {
    match o {
        Outcome::Closed(c) => format!(
            "RESULT unit=zones certificate={} status=CLOSED cells={} depth={} least={} prec={} domain=\"{}\"",
            name,
            c.cells,
            c.depth,
            c.least,
            prec,
            clean(&c.domain)
        ),
        Outcome::Refused(r) => format!("RESULT unit=zones certificate={} status=REFUSED reason=\"{}\"", name, clean(r)),
        Outcome::Partial(r) => format!("RESULT unit=zones certificate={} status=PARTIAL reason=\"{}\"", name, clean(r)),
    }
}

/// Significant digits of `least` kept by `normal_form`.
pub const LEAST_DIGITS: usize = 15;

/// The precision-independent form of a RESULT line, used to compare a run
/// with tests/data/expected_results.txt: the field prec= is removed and
/// least= is cut to its first LEAST_DIGITS significant digits (the digits
/// beyond move with the working precision). Every other byte is kept.
pub fn normal_form(line: &str) -> String {
    let (head, tail) = match line.find(" domain=\"") {
        Some(p) => (&line[..p], &line[p..]),
        None => (line, ""),
    };
    let mut out: Vec<String> = vec![];
    for f in head.split(' ') {
        if f.starts_with("prec=") {
            continue;
        }
        if let Some(v) = f.strip_prefix("least=") {
            out.push(format!("least={}", cut_digits(v, LEAST_DIGITS)));
        } else {
            out.push(f.to_string());
        }
    }
    format!("{}{}", out.join(" "), tail)
}

/// A plain decimal cut (not rounded) to its first n significant digits.
pub fn cut_digits(v: &str, n: usize) -> String {
    let mut out = String::new();
    let mut sig = 0usize;
    for ch in v.chars() {
        if ch.is_ascii_digit() {
            if sig > 0 || ch != '0' {
                if sig == n {
                    break;
                }
                sig += 1;
            }
        }
        out.push(ch);
    }
    out
}
