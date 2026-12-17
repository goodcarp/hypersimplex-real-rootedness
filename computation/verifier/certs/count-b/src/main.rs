//! count-b: the command line.
//!
//!   count-b five | four | extension | infinite | all
//!           [--prec BITS] [--threads N] [--time-limit SECONDS] [--dump-cells DIR]
//!   count-b selftest | diag-ball | domains
//!
//! Each certificate prints its transcript on stdout. A line reporting a check
//! is printed only after that check passed. The LAST line of each
//! certificate is its RESULT line:
//!   RESULT unit=count-b certificate=<name> status=CLOSED cells=.. depth=.. least=.. prec=.. domain=".."
//! or, on a refusal (any failed requirement, a panic in any thread, the time
//! limit):
//!   RESULT unit=count-b certificate=<name> status=REFUSED reason=".."
//! with "REFUSED: <reason>" on stderr. The exit status is computed by
//! `closing::exit_code` from the list of statuses: 0 only when every
//! certificate run closed, 2 after a refusal, 1 on a usage error. A failed
//! write or flush of the transcript (stdout) is a refusal of that
//! certificate.

use count_b::closing::{self, Status};
use count_b::{ballemu, certs, cover, limits, selftest, spec};
use std::io::Write;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::path::PathBuf;

const USAGE: &str = "usage: count-b five|four|extension|infinite|all|selftest|diag-ball|domains [--prec BITS] [--threads N] [--time-limit SECONDS] [--dump-cells DIR]";

fn usage(msg: &str) -> ! {
    eprintln!("count-b: {}", msg);
    eprintln!("{}", USAGE);
    std::process::exit(1);
}

/// Print the RESULT line of a refusal (a failed write is ignored: the
/// status is a refusal either way).
fn refuse(name: &str, e: &str) -> Status {
    eprintln!("REFUSED: {}", e);
    let mut out = std::io::stdout().lock();
    let _ = writeln!(out, "{}", certs::result_refused(name, e));
    let _ = out.flush();
    Status::Refused
}

/// Run one certificate (or drill) through the refusal path. CLOSED is
/// printed only after the transcript was flushed without error, and the
/// status is Closed only if the CLOSED line itself was written and flushed.
fn run_one<F>(name: &str, prec: u32, f: F) -> Status
where
    F: FnOnce() -> Result<certs::Summary, String>,
{
    match catch_unwind(AssertUnwindSafe(f)) {
        Ok(Ok(s)) => {
            let mut out = std::io::stdout().lock();
            if let Err(e) = out.flush() {
                drop(out);
                return refuse(name, &format!("the transcript could not be written: {}", e));
            }
            match writeln!(out, "{}", certs::result_closed(name, &s, prec)).and_then(|_| out.flush()) {
                Ok(()) => Status::Closed,
                Err(e) => {
                    drop(out);
                    eprintln!("REFUSED: the RESULT line could not be written: {}", e);
                    Status::Refused
                }
            }
        }
        Ok(Err(e)) => refuse(name, &e),
        Err(p) => refuse(name, &format!("a panic: {}", cover::panic_text(&*p))),
    }
}

/// A test drill: a small cover through the real driver whose evaluation
/// panics in a worker thread at depth 2. It must end in a refusal.
fn drill_panic(o: &certs::Opts) -> Result<certs::Summary, String> {
    let starts: Vec<u32> = (0..8).collect();
    cover::run(starts, o.threads, |c: &u32, depth| {
        if depth == 2 {
            panic!("planted panic (drill) at cell {}", c);
        }
        cover::Verdict::Split(vec![*c, *c])
    })?;
    Err("the drill closed although it must not".into())
}

/// A test drill: a cover whose cells keep splitting and each take 50 ms. It
/// must end in a refusal at the time limit.
fn drill_timeout(o: &certs::Opts) -> Result<certs::Summary, String> {
    let starts: Vec<u32> = vec![0];
    cover::run(starts, o.threads, |c: &u32, _| {
        std::thread::sleep(std::time::Duration::from_millis(50));
        cover::Verdict::Split(vec![*c, *c])
    })?;
    Err("the drill closed although it must not".into())
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let mut prec: u32 = 128;
    let mut threads: usize = 6;
    let mut time_limit: u64 = 7200;
    let mut dump: Option<PathBuf> = None;
    let mut cmd: Option<String> = None;
    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--prec" => {
                i += 1;
                prec = args.get(i).and_then(|s| s.parse().ok()).unwrap_or_else(|| usage("--prec needs a number"));
            }
            "--threads" => {
                i += 1;
                threads = args.get(i).and_then(|s| s.parse().ok()).unwrap_or_else(|| usage("--threads needs a number"));
            }
            "--time-limit" => {
                i += 1;
                time_limit = args.get(i).and_then(|s| s.parse().ok()).unwrap_or_else(|| usage("--time-limit needs a number of seconds"));
            }
            "--dump-cells" => {
                i += 1;
                dump = Some(PathBuf::from(args.get(i).unwrap_or_else(|| usage("--dump-cells needs a folder"))));
            }
            s if s.starts_with("--") => usage(&format!("unknown option {}", s)),
            s => {
                if cmd.is_some() {
                    usage("more than one command");
                }
                cmd = Some(s.to_string());
            }
        }
        i += 1;
    }
    let cmd = cmd.unwrap_or_else(|| usage("no command"));
    limits::set_time_limit(time_limit);
    let names: Vec<&str> = match cmd.as_str() {
        "five" => vec!["count-five-5"],
        "four" => vec!["count-four-5"],
        "extension" => vec!["count-extension-5"],
        "infinite" => vec!["count-infinite-5"],
        "all" => spec::ORDER.to_vec(),
        "drill-panic" => vec!["drill-panic"],
        "drill-timeout" => vec!["drill-timeout"],
        // a test drill: a refusal, then a certificate that closes
        "drill-mixed" => vec!["drill-panic", "count-infinite-5"],
        _ => vec![],
    };
    let bad_opt = if prec < 104 && cmd != "diag-ball" {
        Some("working precision below 104 bits (the copy's largest stated precision) is not allowed".to_string())
    } else if threads == 0 || threads > 6 {
        Some("threads must be 1 to 6".to_string())
    } else {
        None
    };
    if let Some(e) = bad_opt {
        let statuses: Vec<Status> = names.iter().map(|n| refuse(n, &e)).collect();
        // no certificate ran: a refusal
        std::process::exit(if statuses.is_empty() { 2 } else { closing::exit_code(&statuses) });
    }
    let o = certs::Opts { prec, threads, dump };
    if !names.is_empty() {
        let mut statuses: Vec<Status> = Vec::new();
        for n in names {
            let st = match n {
                "drill-panic" => run_one(n, prec, || drill_panic(&o)),
                "drill-timeout" => run_one(n, prec, || drill_timeout(&o)),
                _ => run_one(n, prec, || certs::run(n, &o)),
            };
            statuses.push(st);
        }
        std::process::exit(closing::exit_code(&statuses));
    }
    match cmd.as_str() {
        "domains" => {
            // the statements, one per line: name|domain words
            for n in spec::ORDER {
                println!("{}|{}", n, spec::domain_of(n).unwrap_or_default());
            }
        }
        "diag-ball" => ballemu::run(prec, threads),
        "selftest" => {
            let f = selftest::run(prec);
            if f > 0 {
                eprintln!("REFUSED: selftest: {} checks failed", f);
                std::process::exit(2);
            }
            println!("selftest: all checks ok");
        }
        _ => usage(&format!("unknown command {}", cmd)),
    }
}
