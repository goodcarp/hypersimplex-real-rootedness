//! Command line of the sparse unit.
//!
//!   sparse all          every certificate of the unit (here one: sparse-5),
//!                       each followed by its RESULT line; exit 0 only if all close
//!   sparse sparse-5     the certificate sparse-5 (copy Part F: F.12, F.16, F.22)
//!   sparse dump-leaves  every accepted leaf of the chosen slabs, with exact
//!                       ends (input of the test generators in tests/)
//!
//! A refusal prints the reason on stderr and the line
//! `RESULT unit=sparse certificate=sparse-5 status=REFUSED reason="..."` on
//! stdout, and exits 2 (not certified) or 3 (aborted: time limit, worker
//! panic, internal error). Bad arguments exit 64.

use sparse_cert::closing::{all_exit_code, Status};
use sparse_cert::driver::{self, Config, Outcome, Part, EXIT_ABORTED, EXIT_USAGE};
use sparse_cert::exact::point_to_dec;
use sparse_cert::{large, slabs, small};
use ivl::Interval;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::io::Write;
use std::process::exit;

const MIN_PREC_ALLOWED: u32 = 96; // the author's run used 96 bits (copy F.12)

fn usage() -> ! {
    eprintln!(
        "usage: sparse all [--prec BITS] [--threads N] [--time-limit SECONDS]\n\
         \x20      sparse sparse-5 [--prec BITS] [--min-width DEC] [--threads N] [--time-limit SECONDS] [--part all|small|large|gates] [--slabs A:B]\n\
         \x20      sparse dump-leaves --part small|large --slabs A:B [--prec BITS]\n\
         \n\
         all          run every certificate of the unit (sparse-5) with its RESULT line; exit 0 only if all close\n\
         sparse-5     certify the three checks of sparse-5.txt (copy Part F, steps F.12, F.16, F.22)\n\
         --prec       working precision in bits (default 128, at least 96)\n\
         --min-width  refusal width of a w-cell (default 1e-6, the copy's value)\n\
         --threads    worker threads (default 6); the transcript does not depend on it\n\
         --time-limit refuse if the certificate is not done after this many seconds (default 3600)\n\
         --part       run only one of the three checks (a PARTIAL run: no summary line, no RESULT line)\n\
         --slabs A:B  run only ratio slabs A..B-1 (0-based; a PARTIAL run)\n\
         dump-leaves  print the accepted leaves of the chosen slabs with exact ends (for tests/gen_refs.py)"
    );
    exit(EXIT_USAGE)
}

struct Args {
    cfg: Config,
}

fn parse(args: &[String], allow_partial: bool) -> Args {
    let mut c = Config::full(128);
    let mut i = 0;
    while i < args.len() {
        let a = args[i].as_str();
        let val = |i: usize| -> String {
            match args.get(i + 1) {
                Some(v) => v.clone(),
                None => usage(),
            }
        };
        match a {
            "--prec" => {
                c.prec = val(i).parse().unwrap_or_else(|_| usage());
                i += 2;
            }
            "--min-width" if allow_partial => {
                c.min_width = val(i);
                i += 2;
            }
            "--threads" => {
                c.threads = val(i).parse().unwrap_or_else(|_| usage());
                i += 2;
            }
            "--time-limit" => {
                c.time_limit_s = val(i).parse().unwrap_or_else(|_| usage());
                i += 2;
            }
            "--part" if allow_partial => {
                c.part = match val(i).as_str() {
                    "all" => Part::All,
                    "small" => Part::Small,
                    "large" => Part::Large,
                    "gates" => Part::Gates,
                    _ => usage(),
                };
                i += 2;
            }
            "--slabs" if allow_partial => {
                let v = val(i);
                let mut it = v.split(':');
                c.slab_from = it.next().and_then(|s| s.parse().ok()).unwrap_or_else(|| usage());
                c.slab_to = it.next().and_then(|s| s.parse().ok());
                i += 2;
            }
            "--test-panic-item" => {
                c.test_panic_item = Some(val(i).parse().unwrap_or_else(|_| usage()));
                i += 2;
            }
            _ => usage(),
        }
    }
    if c.prec < MIN_PREC_ALLOWED || c.prec > 4096 {
        eprintln!("precision must be in [{}, 4096] bits", MIN_PREC_ALLOWED);
        exit(EXIT_USAGE);
    }
    if c.threads == 0 || c.threads > 256 {
        eprintln!("--threads must be in [1, 256]");
        exit(EXIT_USAGE);
    }
    if !(c.time_limit_s.is_finite() && c.time_limit_s > 0.0) {
        eprintln!("--time-limit must be a positive number of seconds");
        exit(EXIT_USAGE);
    }
    Args { cfg: c }
}

/// Writes the lines to stdout and flushes; Err if any write or the flush fails.
fn write_lines(lines: &[String]) -> std::io::Result<()> {
    let stdout = std::io::stdout();
    let mut w = stdout.lock();
    for l in lines {
        writeln!(w, "{}", l)?;
    }
    w.flush()
}

/// Runs one certificate; prints its transcript and RESULT line; returns its
/// status. A transcript that cannot be written or flushed is a refusal
/// (exit 3): the CLOSED line is then not known to have reached the reader.
fn run_one(cfg: &Config) -> Status {
    let outcome = match catch_unwind(AssertUnwindSafe(|| driver::run_certificate(cfg))) {
        Ok(o) => o,
        Err(_) => Outcome::Refused {
            detail: "REFUSED: internal error (a panic in the main thread)".into(),
            reason: "internal error: a panic in the main thread".into(),
            code: EXIT_ABORTED,
        },
    };
    match outcome {
        Outcome::Closed { lines } | Outcome::Partial { lines } => {
            let closed = lines.last().map(|l| l.starts_with("RESULT ") && l.contains(" status=CLOSED ")).unwrap_or(false);
            if let Err(e) = write_lines(&lines) {
                eprintln!("REFUSED: the transcript could not be written ({}); the certificate is not reported as closed", e);
                eprintln!("{}", driver::refused_line("the transcript could not be written"));
                return Status::Refused(EXIT_ABORTED);
            }
            if closed {
                Status::Closed
            } else {
                Status::Partial
            }
        }
        Outcome::Refused { detail, reason, code } => {
            eprintln!("{}", detail);
            eprintln!("sparse-5: NOT CERTIFIED; no transcript printed.");
            if let Err(e) = write_lines(&[driver::refused_line(&reason)]) {
                eprintln!("(the REFUSED line could not be written to stdout: {})", e);
            }
            Status::Refused(if code == 0 { EXIT_ABORTED } else { code })
        }
    }
}

/// The exit status of a single certificate run (`sparse sparse-5`): 0 for a
/// closed or a partial run, the refusal code otherwise.
fn single_exit_code(s: Status) -> i32 {
    match s {
        Status::Closed | Status::Partial => 0,
        Status::Refused(c) => c,
    }
}

fn exact_or_dash(x: &Interval) -> String {
    point_to_dec(x).map(|d| d.to_plain()).unwrap_or_else(|| "-".to_string())
}

/// Prints every accepted leaf of the chosen slabs, one thread, with exact
/// ends (for the generators of the reference files in tests/).
fn dump_leaves(cfg: &Config) -> i32 {
    let p = cfg.prec;
    let all = slabs::ratio_slabs();
    let to = cfg.slab_to.unwrap_or(all.len()).min(all.len());
    let mw = match Interval::from_decimal(&cfg.min_width, p) {
        Ok(x) => x,
        Err(_) => usage(),
    };
    for s in &all[cfg.slab_from.min(to)..to] {
        match cfg.part {
            Part::Small => match small::run_slab(s, p, &mw) {
                Ok(rec) => {
                    for r in &rec.ranks {
                        println!("R {} {} {} {} {} {}", s.index, s.n0, s.n1, r.k_lo, r.k_hi, exact_or_dash(&r.w_top));
                        for lf in &r.leaves {
                            println!(
                                "S {} {} {} {} {} {} {} {} {}",
                                s.index,
                                s.n0,
                                s.n1,
                                r.k_lo,
                                r.k_hi,
                                exact_or_dash(&lf.wl),
                                exact_or_dash(&lf.wh),
                                lf.depth,
                                lf.value.to_decimal_string(60)
                            );
                        }
                    }
                    if let Some(k) = rec.stop {
                        println!("STOP {} {}", s.index, k);
                    }
                }
                Err(m) => {
                    eprintln!("{}", m);
                    return 2;
                }
            },
            Part::Large => match large::run_slab(s, p, &mw) {
                Ok(rec) => {
                    for oc in &rec.cells {
                        for lf in &oc.leaves {
                            println!(
                                "L {} {} {} {} {} {} {} {}",
                                s.index,
                                s.n0,
                                s.n1,
                                oc.i,
                                exact_or_dash(&lf.wl),
                                exact_or_dash(&lf.wh),
                                lf.depth,
                                lf.value.to_decimal_string(60)
                            );
                        }
                    }
                }
                Err(m) => {
                    eprintln!("{}", m);
                    return 2;
                }
            },
            _ => usage(),
        }
    }
    0
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 2 {
        usage();
    }
    let code = match args[1].as_str() {
        "sparse-5" => {
            let a = parse(&args[2..], true);
            single_exit_code(run_one(&a.cfg))
        }
        "all" => {
            let a = parse(&args[2..], false);
            // every certificate of the unit, in turn; this unit has one. The
            // exit status is 0 only if every one closed (closing::all_exit_code).
            let statuses: Vec<Status> = [a.cfg.clone()].iter().map(run_one).collect();
            all_exit_code(&statuses)
        }
        "dump-leaves" => {
            let a = parse(&args[2..], true);
            dump_leaves(&a.cfg)
        }
        _ => usage(),
    };
    exit(code)
}
