//! endpoint: the command line.
//!
//!   endpoint all      [--time-limit S] [--out DIR]
//!       run every certificate of the unit in turn (endpoint-5 at 100 bits,
//!       endpoint-5-prec256 at 256 bits); after each, its transcript and, as
//!       its last line, its RESULT line; exit 0 only if every one closes.
//!       With --out DIR, also write DIR/<certificate>.txt for each.
//!   endpoint endpoint [--prec N] [--time-limit S]
//!       one certificate at N bits (default 100, at least 100).
//!   endpoint selftest [--prec N] [--time-limit S]
//!       the refusal cases of src/selftest.rs; exit 0 only if each behaves.
//!   endpoint compare  [--prec N] [--time-limit S]
//!       numbers beside the copy's (comparison only; nothing certified).
//!   endpoint dump     [--prec N] [--time-limit S]
//!       per-slab enclosures of the eleven slab quantities, for the truth test
//!       tests/truth/truth_slabs.py (diagnostic only; nothing certified).
//!
//! Exit codes: 0 closed (or self-test passed); 1 self-test failed; 2 a
//! certificate was refused (a transcript that could not be written with
//! --out, or printed, is a refusal of that certificate); 3 a run did not
//! finish (time limit, or a panic in the worker thread); 64 usage error. The
//! code of `all` is runner::all_exit_code of the statuses: 0 only if every
//! certificate of the unit closed.
//! Every run is done in one worker thread; the time limit (default 600 s per
//! run) is honoured by the main thread, which ends the process on expiry.

use endpoint_cert::arith::Ctx;
use endpoint_cert::cert::{self, AUTHOR_PREC, CERTIFICATES};
use endpoint_cert::runner::{self, exit_code, Outcome, Status};
use endpoint_cert::{compare, cover, selftest, slabs};
use std::io::Write;
use std::path::PathBuf;
use std::process::ExitCode;
use std::time::Duration;

const DEFAULT_LIMIT_SECS: u64 = 600;

struct Opts {
    prec: Option<u32>,
    limit: Duration,
    out: Option<PathBuf>,
}

fn parse_opts(args: &[String]) -> Result<Opts, String> {
    let mut o = Opts { prec: None, limit: Duration::from_secs(DEFAULT_LIMIT_SECS), out: None };
    let mut i = 0;
    while i < args.len() {
        let val = || args.get(i + 1).ok_or(format!("{} needs a value", args[i]));
        match args[i].as_str() {
            "--prec" => {
                let v = val()?;
                let p = v.parse::<u32>().map_err(|_| format!("bad precision {:?}", v))?;
                if p < AUTHOR_PREC {
                    return Err(format!("precision {} is below the author's {} bits; refusing", p, AUTHOR_PREC));
                }
                if p > 1 << 16 {
                    return Err(format!("precision {} is unreasonably large", p));
                }
                o.prec = Some(p);
            }
            "--time-limit" => o.limit = runner::parse_limit(val()?)?,
            "--out" => o.out = Some(PathBuf::from(val()?)),
            a => return Err(format!("unknown argument {:?}", a)),
        }
        i += 2;
    }
    Ok(o)
}

fn usage() -> ExitCode {
    eprintln!(
        "usage: endpoint all [--time-limit S] [--out DIR]\n       endpoint (endpoint | selftest | compare | dump) [--prec N] [--time-limit S]\n       (N >= {} bits, default {}; S seconds, default {})",
        AUTHOR_PREC, AUTHOR_PREC, DEFAULT_LIMIT_SECS
    );
    ExitCode::from(64)
}

/// Run one certificate in a worker thread (runner::run_block).
fn run_one(name: &str, prec: u32, limit: Duration) -> (String, Status) {
    let n = name.to_string();
    runner::run_block(name, limit, move || cert::run_certificate(&n, prec))
}

fn emit(block: &str) -> std::io::Result<()> {
    let mut so = std::io::stdout().lock();
    so.write_all(block.as_bytes())?;
    so.flush()
}

/// Write `block` to DIR/<name>.txt: to a temporary file first, flushed to
/// disk, then renamed into place, so that the file is either the whole block
/// or not there. Returns the path written.
fn write_out(dir: &PathBuf, name: &str, block: &str) -> Result<PathBuf, String> {
    std::fs::create_dir_all(dir).map_err(|e| format!("cannot create {:?}: {}", dir, e))?;
    let path = dir.join(format!("{}.txt", name));
    let part = dir.join(format!("{}.txt.partial", name));
    let res = (|| -> std::io::Result<()> {
        let mut f = std::fs::File::create(&part)?;
        f.write_all(block.as_bytes())?;
        f.flush()?;
        f.sync_all()?;
        std::fs::rename(&part, &path)
    })();
    match res {
        Ok(()) => Ok(path),
        Err(e) => {
            let _ = std::fs::remove_file(&part);
            Err(format!("cannot write {:?}: {}", path, e))
        }
    }
}

/// The worse of a status and a refusal.
fn refused(s: Status) -> Status {
    if exit_code(s) >= exit_code(Status::Refused) {
        s
    } else {
        Status::Refused
    }
}

/// Deliver one certificate's block: with --out, write it to DIR/<name>.txt
/// first; then print it. A failed write is a refusal of the certificate: the
/// block printed is then its REFUSED line only (and an older file of that
/// name is removed). A failed print is a refusal too, and the file written is
/// removed. Returns the status after delivery.
fn deliver(dir: Option<&PathBuf>, name: &str, block: String, status: Status) -> Status {
    let mut block = block;
    let mut status = status;
    let mut written: Option<PathBuf> = None;
    if let Some(d) = dir {
        match write_out(d, name, &block) {
            Ok(p) => written = Some(p),
            Err(e) => {
                eprintln!("REFUSED: {}", e);
                let _ = std::fs::remove_file(d.join(format!("{}.txt", name)));
                block = format!("{}\n", cert::result_refused(name, &format!("the transcript could not be written: {}", e)));
                status = refused(status);
            }
        }
    }
    if let Err(e) = emit(&block) {
        eprintln!("REFUSED: the transcript of {} could not be printed: {}", name, e);
        if let Some(p) = written {
            let _ = std::fs::remove_file(p);
        }
        status = refused(status);
    }
    status
}

fn cmd_all(o: &Opts) -> ExitCode {
    let mut statuses: Vec<Status> = Vec::new();
    for (k, (name, prec)) in CERTIFICATES.iter().enumerate() {
        let (block, status) = run_one(name, *prec, o.limit);
        let status = deliver(o.out.as_ref(), name, block, status);
        statuses.push(status);
        if let Status::Stopped { timed_out } = status {
            // A timed-out worker is still running: end the process now.
            // The certificates not run are reported as refused.
            for (rest, _) in CERTIFICATES.iter().skip(k + 1) {
                let line = format!("{}\n", cert::result_refused(rest, &format!("not run: the run stopped at certificate {}", name)));
                statuses.push(deliver(o.out.as_ref(), rest, line, Status::Refused));
            }
            let code = runner::all_exit_code(&statuses, CERTIFICATES.len());
            if timed_out {
                std::process::exit(code as i32);
            }
            return ExitCode::from(code);
        }
    }
    ExitCode::from(runner::all_exit_code(&statuses, CERTIFICATES.len()))
}

fn cmd_endpoint(o: &Opts) -> ExitCode {
    let prec = o.prec.unwrap_or(AUTHOR_PREC);
    let name = cert::certificate_name(prec);
    let (block, status) = run_one(&name, prec, o.limit);
    let status = deliver(o.out.as_ref(), &name, block, status);
    match status {
        Status::Stopped { timed_out: true } => std::process::exit(exit_code(status) as i32),
        _ => ExitCode::from(exit_code(status)),
    }
}

/// selftest, compare, dump: text produced in the worker, printed here.
fn cmd_text(o: &Opts, which: &'static str) -> ExitCode {
    let prec = o.prec.unwrap_or(AUTHOR_PREC);
    let out = runner::run_limited(o.limit, move || -> Result<(bool, String), endpoint_cert::arith::Refusal> {
        let cx = Ctx { prec };
        match which {
            "selftest" => {
                let cases = selftest::run(cx);
                let ok = cases.iter().all(|c| c.pass);
                let text: String = cases.iter().map(|c| format!("{}\n", c.line)).collect();
                Ok((ok, text))
            }
            "compare" => {
                let c = cert::certify(cx)?;
                Ok((true, compare::report(cx, &c.corner, &c.cover, &c.gates, &c.control)))
            }
            _ => {
                let mut s = String::new();
                for i in endpoint_cert::domain::SLAB_FIRST..=endpoint_cert::domain::SLAB_LAST {
                    let c = slabs::cell_interval(&cover::Cell::slab(i), cx)?;
                    s.push_str(&format!("{}", i));
                    for v in slabs::slab_values(&c, cx).iter() {
                        s.push_str(&format!(" {}", v.to_decimal_string(25)));
                    }
                    s.push('\n');
                }
                Ok((true, s))
            }
        }
    });
    match out {
        Outcome::Done(Ok((ok, text))) => {
            if let Err(e) = emit(&text) {
                eprintln!("the output could not be printed: {}", e);
                return ExitCode::from(2);
            }
            if ok {
                ExitCode::SUCCESS
            } else {
                ExitCode::from(1)
            }
        }
        Outcome::Done(Err(r)) => {
            eprintln!("{}", r);
            ExitCode::from(2)
        }
        Outcome::Panicked(msg) => {
            eprintln!("REFUSED: the worker thread panicked: {}", msg);
            ExitCode::from(3)
        }
        Outcome::TimedOut(d) => {
            eprintln!("REFUSED: the time limit of {:.3} s was reached", d.as_secs_f64());
            std::process::exit(3)
        }
    }
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 2 {
        return usage();
    }
    let o = match parse_opts(&args[2..]) {
        Ok(o) => o,
        Err(e) => {
            eprintln!("{}", e);
            return usage();
        }
    };
    match args[1].as_str() {
        "all" => {
            if o.prec.is_some() {
                eprintln!("all runs each certificate at its own precision; --prec is not accepted");
                return usage();
            }
            cmd_all(&o)
        }
        "endpoint" => cmd_endpoint(&o),
        "selftest" | "compare" | "dump" if o.out.is_some() => {
            eprintln!("--out is accepted only by all and endpoint");
            usage()
        }
        "selftest" => cmd_text(&o, "selftest"),
        "compare" => cmd_text(&o, "compare"),
        "dump" => cmd_text(&o, "dump"),
        _ => usage(),
    }
}
