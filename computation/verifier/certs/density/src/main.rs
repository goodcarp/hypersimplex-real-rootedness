//! density: blind re-implementation, on the ivl interval layer over MPFR, of
//! the two density certificates of chapter 6 (Part H of the reading copy):
//!
//!   density-5       the density chain at the corner (d,n,c) = (900,57600,8)
//!                   (author's transcript density-5.txt, script density6.py)
//!   density-tail-5  the remote charges and the final bounds .019 < M < 6
//!                   (author's transcript density-tail-5.txt, script density_tail6.py)
//!
//! Usage:
//!   density [--prec BITS] [--time-limit SECONDS] all
//!   density [--prec BITS] [--time-limit SECONDS] density-5
//!   density [--prec BITS] [--time-limit SECONDS] density-tail-5
//!   (any of these three also takes --refuse NAME, for testing only: the named
//!   certificate is refused whatever its result)
//!   density [--prec BITS] compare          (both, then the comparison with the
//!                                           transcript numbers the copy prints)
//!   density [--prec BITS] reference-check  (NOT a certificate: every checked
//!                                           quantity beside its stored reference)
//!   density demo-refusal                   (runs density-5 at 24 bits, below the
//!                                           allowed floor, to show the refusal path)
//!   density prec-scan                      (NOT a certificate: the least precision
//!                                           at which every check would close)
//!   density [--prec BITS] probe-directions (NOT a certificate: numerical test of
//!                                           the monotone directions of H.24 on a grid)
//!   density [--prec BITS] copy-values      (NOT a certificate: the copy's printed hand
//!                                           numbers of H.4-H.23 against my enclosures)
//!
//! BITS defaults to 128 and must be at least 104 (the author's precision,
//! H.1). SECONDS (default 600) is the time limit of each certificate. A
//! certificate runs in a worker thread; it prints its transcript only after
//! every gate, its cover checks and its reference check have passed, and ends
//! it with one line "RESULT unit=density certificate=... status=CLOSED ...".
//! On a refusal (a gate not certified, a failed check, a panic, the time
//! limit) it prints the reason to stderr and the line "RESULT ... status=REFUSED
//! reason=..." to stdout, and exits with status 2.

use density_certs::cert::{self, Outcome, Status, DEFAULT_PREC, DEFAULT_TIME_LIMIT, MIN_PREC};
use density_certs::compare;
use density_certs::copyvals;
use density_certs::funcs::Ctx;
use density_certs::probe;
use density_certs::refcheck;
use std::io::Write;
use std::process::exit;
use std::time::Duration;

const USAGE: &str = "usage: density [--prec BITS] [--time-limit SECONDS] [--refuse NAME] all | density-5 | density-tail-5 | compare | \
                     reference-check | copy-values | demo-refusal | prec-scan | probe-directions";

/// Write lines to stdout and flush; an error of the write or of the flush is
/// returned.
fn write_lines(lines: &[String]) -> std::io::Result<()> {
    let out = std::io::stdout();
    let mut h = out.lock();
    for l in lines {
        writeln!(h, "{}", l)?;
    }
    h.flush()
}

/// Print an outcome: the transcript (stdout), or the refusal (stderr) and its
/// RESULT line (stdout). Returns the status of the certificate as printed: a
/// closed certificate whose transcript could not be written or flushed is a
/// refusal (its REFUSED line is then attempted on stdout, the reason goes to
/// stderr).
fn emit(name: &str, o: &Outcome) -> Status {
    match o {
        Outcome::Closed(lines) => match write_lines(lines) {
            Ok(()) => Status::Closed,
            Err(e) => {
                let reason = format!("the transcript could not be written or flushed: {}", e);
                eprintln!("REFUSED: certificate {}: {}", name, reason);
                let _ = write_lines(&[cert::result_refused(name, &format!("output: {}", reason))]);
                Status::Refused
            }
        },
        Outcome::Refused { detail, result } => {
            eprintln!("{}", detail);
            let _ = write_lines(&[result.clone()]);
            Status::Refused
        }
    }
}

/// The outcome, refused if `name` is in the --refuse list (testing only).
fn forced(refuse: &[String], name: &str, o: Outcome) -> Outcome {
    if refuse.iter().any(|n| n == name) {
        let r = density_certs::gates::Refusal::other(name, "--refuse", "refused on request (--refuse), for testing the exit status");
        return cert::refused(name, &r);
    }
    o
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut prec = DEFAULT_PREC;
    let mut limit = DEFAULT_TIME_LIMIT;
    let mut cmd: Option<String> = None;
    // --refuse NAME (for testing only): the named certificate is refused
    // whatever its result. It can only turn a CLOSED into a REFUSED.
    let mut refuse: Vec<String> = Vec::new();
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--prec" => {
                i += 1;
                prec = match args.get(i).and_then(|s| s.parse::<u32>().ok()) {
                    Some(p) => p,
                    None => {
                        eprintln!("--prec needs a positive integer");
                        exit(64);
                    }
                };
            }
            "--time-limit" => {
                i += 1;
                limit = match args.get(i).and_then(|s| s.parse::<u64>().ok()) {
                    Some(t) => t,
                    None => {
                        eprintln!("--time-limit needs a whole number of seconds");
                        exit(64);
                    }
                };
            }
            "--refuse" => {
                i += 1;
                match args.get(i) {
                    Some(n) => refuse.push(n.clone()),
                    None => {
                        eprintln!("--refuse needs a certificate name");
                        exit(64);
                    }
                }
            }
            "-h" | "--help" => {
                println!("{}", USAGE);
                return;
            }
            s => {
                if cmd.is_some() {
                    eprintln!("{}", USAGE);
                    exit(64);
                }
                cmd = Some(s.to_string())
            }
        }
        i += 1;
    }
    let cmd = cmd.unwrap_or_else(|| {
        eprintln!("{}", USAGE);
        exit(64);
    });
    let limit = Duration::from_secs(limit);

    if cmd == "demo-refusal" {
        // Below the floor on purpose: shows that a gate that fails only for
        // width is refused, with a nonzero exit and no transcript.
        // If it ever closed at 24 bits, its transcript and CLOSED line are not
        // printed: only the failure of the demonstration.
        let o = cert::run_guarded("density-5", limit, || cert::certify("density-5", 24));
        if o.closed() {
            eprintln!("demo-refusal: unexpectedly closed at 24 bits; its transcript is not printed");
            exit(1);
        }
        emit("density-5", &o);
        exit(2);
    }
    if cmd == "prec-scan" {
        // Not a certificate: for each precision from 24 to 104 bits, whether
        // both programs would close (gates, cover checks, reference check).
        let mut first_ok: Option<u32> = None;
        for p in 24..=MIN_PREC {
            let cx = Ctx { prec: p };
            let ok5 = cert::density5(&cx);
            let okt = cert::density_tail5(&cx);
            let line = match (&ok5, &okt) {
                (Ok(_), Ok(_)) => "both close".to_string(),
                (Err(r), _) => format!("density-5 refuses: gate '{}', {}", r.gate, r.quantity),
                (_, Err(r)) => format!("density-tail-5 refuses: gate '{}', {}", r.gate, r.quantity),
            };
            if ok5.is_ok() && okt.is_ok() && first_ok.is_none() {
                first_ok = Some(p);
            }
            if ok5.is_err() || okt.is_err() || Some(p) == first_ok || p == MIN_PREC {
                println!("prec {:>3}: {}", p, line);
            }
        }
        match first_ok {
            Some(p) => println!("prec-scan (not a certificate): every gate closes from {} bits on in this scan", p),
            None => println!("prec-scan: no precision up to {} closes every gate", MIN_PREC),
        }
        return;
    }
    let certificate_cmd = cmd == "all" || cert::CERTIFICATES.contains(&cmd.as_str());
    if prec < MIN_PREC {
        let reason = format!("precision {} bits is below the author's 104 bits", prec);
        eprintln!("REFUSED: {}", reason);
        if certificate_cmd {
            let names: Vec<&str> = if cmd == "all" { cert::CERTIFICATES.to_vec() } else { vec![cmd.as_str()] };
            for n in names {
                println!("{}", cert::result_refused(n, &reason));
            }
        }
        exit(2);
    }
    let cx = Ctx { prec };
    match cmd.as_str() {
        "all" => {
            let outcomes = cert::run_all(prec, limit);
            let mut statuses: Vec<(String, Status)> = Vec::new();
            for (name, o) in outcomes {
                let o = forced(&refuse, &name, o);
                statuses.push((name.clone(), emit(&name, &o)));
            }
            let n_closed = statuses.iter().filter(|(_, s)| *s == Status::Closed).count();
            let summary = format!("all: {} of {} certificates of unit density closed", n_closed, statuses.len());
            if write_lines(&[summary]).is_err() {
                exit(2);
            }
            exit(cert::exit_status_all(&statuses));
        }
        "density-5" | "density-tail-5" => {
            let name = cmd.clone();
            let o = cert::run_guarded(&cmd, limit, move || cert::certify(&name, prec));
            let o = forced(&refuse, &cmd, o);
            let s = emit(&cmd, &o);
            exit(cert::exit_code(&[s]));
        }
        "compare" => {
            let c5 = match cert::density5(&cx) {
                Ok(c) => c,
                Err(r) => {
                    eprintln!("{}", r);
                    exit(2)
                }
            };
            let ct = match cert::density_tail5(&cx) {
                Ok(c) => c,
                Err(r) => {
                    eprintln!("{}", r);
                    exit(2)
                }
            };
            let (db, tb) = (&c5.db, &ct.tb);
            let mine5 = [&db.m0, &db.m1, &db.tail, &db.phase, &db.err, &db.margin];
            let rows5: Vec<compare::Row> = compare::DENSITY5
                .iter()
                .zip(mine5.iter())
                .map(|((l, m, r), x)| compare::row(l, x, m, r))
                .collect();
            let mine_t = [&tb.rate_t, &tb.rate_e, &tb.rate_f];
            let rows_t: Vec<compare::Row> = compare::DENSITY_TAIL5
                .iter()
                .zip(mine_t.iter())
                .map(|((l, m, r), x)| compare::row(l, x, m, r))
                .collect();
            println!("comparison at {} bits with the transcript balls as the copy prints them", prec);
            println!("== density-5.txt ==");
            for l in compare::render(&rows5) {
                println!("{}", l);
            }
            println!("== density-tail-5.txt ==");
            for l in compare::render(&rows_t) {
                println!("{}", l);
            }
            let all = rows5.iter().chain(rows_t.iter()).all(|r| r.intersect);
            println!("every pair intersects: {}", all);
        }
        "reference-check" => {
            let tab = match refcheck::table() {
                Ok(t) => t,
                Err(e) => {
                    eprintln!("reference table: {}", e);
                    exit(2)
                }
            };
            let c5 = cert::density5(&cx);
            let ct = cert::density_tail5(&cx);
            match (c5, ct) {
                (Ok(c5), Ok(ct)) => {
                    println!(
                        "reference-check (not a certificate): every checked quantity at {} bits beside its reference \
                         in tests/ref/corner_refs.txt ('=' exact, '~' 60 significant digits)",
                        prec
                    );
                    println!("== density-5 ==");
                    for l in refcheck::render_log(&c5.log, "d5", &tab) {
                        println!("{}", l);
                    }
                    println!("== density-tail-5 (its own gates; its density-5 chain is the list above) ==");
                    for l in refcheck::render_log(&ct.log, "t5", &tab) {
                        println!("{}", l);
                    }
                }
                (Err(r), _) | (_, Err(r)) => {
                    eprintln!("{}", r);
                    exit(2)
                }
            }
        }
        "copy-values" => {
            for l in copyvals::run(&cx) {
                println!("{}", l);
            }
        }
        "probe-directions" => {
            for l in probe::run(&cx) {
                println!("{}", l);
            }
        }
        other => {
            eprintln!("unknown command {:?}\n{}", other, USAGE);
            exit(64);
        }
    }
}
