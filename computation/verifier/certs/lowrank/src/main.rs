//! lowrank: the command line.
//!
//! Subcommands:
//!   all                                  every certificate of the unit, in turn
//!   low-3-23 | low-24-45 | low-46-64     one certificate
//!   ranks A B                            any range 3 <= A <= B <= 64
//!   worked                               the worked numbers of K.26 and the K.11 table rows
//! Options:
//!   --prec N            working precision in bits (default 96; values below 96 are refused)
//!   --threads N         1 to 6 worker threads (default 6), one rank per job
//!   --max-depth D       depth limit of the bisection (default 22, the author's)
//!   --dmin              branch-free minimum in D^(2) instead of the test on C
//!   --no-cells          omit the per-cell lines
//!   --time-limit S      seconds allowed for each certificate (default 3600)
//!   --out DIR           also write each transcript to DIR/<certificate>-6.txt
//!                       (ranks: DIR/ranks-A-B.txt; worked: DIR/worked-K26.txt)
//!   --test-panic-rank K testing only: the worker of rank K panics
//!   --test-refuse-rank K testing only: rank K is refused
//!
//! Each certificate's transcript ends with exactly one line beginning with
//! RESULT. A `ranks A B` run is not a certificate: when it closes its RESULT
//! line says status=PARTIAL. Exit status (driver::exit_code, and
//! driver::exit_code_all for `all`): 0 when every requested certificate
//! closes; 1 on a usage error or an unwritable `worked` file; 2 when some
//! gate or closing check is not certified or a transcript could not be
//! written (the certificate is then REFUSED); 3 when the time limit is
//! exceeded; 4 when a worker thread panicked or stopped without reporting.

use lowrank::cell::DMode;
use lowrank::domain;
use lowrank::driver::{self, CertRun, Opts, Scope, Status};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

fn usage() -> ExitCode {
    eprintln!(
        "usage: lowrank (all | low-3-23 | low-24-45 | low-46-64 | ranks A B | worked) \
         [--prec N] [--threads N] [--max-depth D] [--dmin] [--no-cells] [--time-limit S] [--out DIR]"
    );
    ExitCode::from(1)
}

/// Write the lines to stdout, then flush; an error of either is returned.
fn write_stdout(lines: &[String]) -> std::io::Result<()> {
    let stdout = std::io::stdout();
    let mut w = stdout.lock();
    for l in lines {
        writeln!(w, "{}", l)?;
    }
    w.flush()
}

/// Write the lines to a file, flushed and synced; an error is returned.
fn write_file(p: &Path, lines: &[String]) -> std::io::Result<()> {
    let mut text = lines.join("\n");
    text.push('\n');
    let mut f = std::fs::File::create(p)?;
    f.write_all(text.as_bytes())?;
    f.flush()?;
    f.sync_all()
}

/// Write a certificate's transcript to its file (if any) and to stdout. A
/// failed write or flush of either is a refusal of the certificate: its
/// RESULT line becomes REFUSED (and the file, if it was written, is written
/// again with that line, so that no file says CLOSED for a refused run).
fn emit_run(run: &mut CertRun, file: Option<PathBuf>) {
    if let Some(p) = &file {
        if let Err(e) = write_file(p, &run.lines) {
            let why = format!("the transcript could not be written to {}: {}", p.display(), e);
            eprintln!("{}", why);
            driver::refuse_run(run, &why);
        }
    }
    if let Err(e) = write_stdout(&run.lines) {
        let why = format!("the transcript could not be written to stdout: {}", e);
        eprintln!("{}", why);
        driver::refuse_run(run, &why);
        if let Some(p) = &file {
            let _ = write_file(p, &run.lines);
        }
    }
}

fn run_list(list: &[Scope], o: &Opts, out: &Option<PathBuf>, is_all: bool) -> ExitCode {
    let mut statuses: Vec<Status> = Vec::new();
    for (idx, scope) in list.iter().enumerate() {
        let mut run = driver::run_certificate(*scope, o);
        let file = out.as_ref().map(|d| match scope {
            Scope::Whole(c) => d.join(format!("{}-6.txt", c.name)),
            Scope::Part { .. } => d.join(format!("{}.txt", run.name)),
        });
        emit_run(&mut run, file);
        let stop = matches!(run.status, Status::TimedOut(_) | Status::Panicked(_));
        statuses.push(run.status.clone());
        if stop {
            // Stop the whole run now: the remaining certificates are not
            // run, and the worker threads end with the process.
            let why = "not run: the run stopped at an earlier certificate (time limit or worker panic)";
            let rest: Vec<String> = list[idx + 1..].iter().map(|s| driver::result_refused(&s.name(), why)).collect();
            statuses.extend(list[idx + 1..].iter().map(|_| Status::Refused(why.to_string())));
            if let Err(e) = write_stdout(&rest) {
                eprintln!("the remaining RESULT lines could not be written to stdout: {}", e);
            }
            break;
        }
    }
    let code = if is_all { driver::exit_code_all(&statuses) } else { driver::exit_code(&statuses) };
    // Returning from main ends the process, and with it any worker thread
    // still running after a time limit.
    ExitCode::from(code)
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut o = Opts::default();
    let mut out: Option<PathBuf> = None;
    let mut pos: Vec<String> = Vec::new();
    let mut it = args.iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "--prec" => match it.next().and_then(|v| v.parse::<u32>().ok()) {
                Some(p) if (96..=4096).contains(&p) => o.prec = p,
                _ => {
                    eprintln!("--prec needs an integer from 96 (the copy's precision) to 4096");
                    return usage();
                }
            },
            "--threads" => match it.next().and_then(|v| v.parse::<usize>().ok()) {
                Some(t) if (1..=6).contains(&t) => o.threads = t,
                _ => {
                    eprintln!("--threads needs an integer from 1 to 6");
                    return usage();
                }
            },
            "--max-depth" => match it.next().and_then(|v| v.parse::<u32>().ok()) {
                Some(d) if d <= 40 => o.max_depth = d,
                _ => {
                    eprintln!("--max-depth needs an integer from 0 to 40");
                    return usage();
                }
            },
            "--time-limit" => match it.next().and_then(|v| v.parse::<u64>().ok()) {
                Some(s) if (1..=604800).contains(&s) => o.time_limit_secs = s,
                _ => {
                    eprintln!("--time-limit needs a number of seconds from 1 to 604800");
                    return usage();
                }
            },
            "--out" => match it.next() {
                Some(d) if std::path::Path::new(d).is_dir() => out = Some(PathBuf::from(d)),
                _ => {
                    eprintln!("--out needs an existing directory");
                    return usage();
                }
            },
            "--test-panic-rank" => match it.next().and_then(|v| v.parse::<i64>().ok()) {
                Some(k) => o.test_panic_rank = Some(k),
                None => return usage(),
            },
            "--test-refuse-rank" => match it.next().and_then(|v| v.parse::<i64>().ok()) {
                Some(k) => o.test_refuse_rank = Some(k),
                None => return usage(),
            },
            "--dmin" => o.dmode = DMode::Min,
            "--no-cells" => o.cells = false,
            _ => pos.push(a.clone()),
        }
    }
    match pos.first().map(|s| s.as_str()) {
        Some("all") if pos.len() == 1 => {
            if !domain::certs_cover_every_rank() {
                eprintln!("the stated certificates do not cover the ranks {} to {} each once", domain::RANK_MIN, domain::RANK_MAX);
                return ExitCode::from(2);
            }
            let list: Vec<Scope> = domain::CERTS.iter().map(|c| Scope::Whole(*c)).collect();
            run_list(&list, &o, &out, true)
        }
        Some(n) if pos.len() == 1 && domain::cert(n).is_some() => run_list(&[Scope::Whole(domain::cert(n).unwrap())], &o, &out, false),
        Some("ranks") if pos.len() == 3 => match (pos[1].parse::<i64>(), pos[2].parse::<i64>()) {
            (Ok(a), Ok(b)) if domain::RANK_MIN <= a && a <= b && b <= domain::RANK_MAX => run_list(&[Scope::Part { a, b }], &o, &out, false),
            _ => usage(),
        },
        Some("worked") if pos.len() == 1 => {
            let (lines, ok) = driver::worked_lines(&o);
            let w1 = write_stdout(&lines);
            let w2 = match out.as_ref() {
                Some(d) => write_file(&d.join("worked-K26.txt"), &lines),
                None => Ok(()),
            };
            if let Err(e) = w1.and(w2) {
                eprintln!("cannot write the worked numbers: {}", e);
                return ExitCode::from(1);
            }
            if ok {
                ExitCode::SUCCESS
            } else {
                ExitCode::from(2)
            }
        }
        _ => usage(),
    }
}
