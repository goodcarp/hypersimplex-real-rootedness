//! contour: the ten contour-prism certificates of chapter 7 (Parts I and J of
//! the reading copy), re-implemented blind in Rust on the `ivl` interval layer
//! (MPFR, outward rounding).
//!
//! Usage:
//!   contour all [--prec BITS] [--threads T] [--time-limit SECS] [--out DIR]
//!       every certificate of the unit in turn: the ten prisms under the
//!       copy's rule (M > 0), then the seven floor runs (M > M_P)
//!   contour <prism> [--prec BITS] [--maxdepth D] [--threads T]
//!                   [--floor X | --floor-mp] [--time-limit SECS] [--leaf-log FILE]
//!       prism: prism-low prism-mid prism-six prism-sixhalf prism-seven
//!              prism-sevenhalf prism-eight prism-nine prism-ten prism-forward
//!   contour cell KFL CLO CHI R1 R2 T1 T2 [--prec BITS]
//!       one cell in the coordinates (c, r, t), r = sqrt(k_fl/k), printed in full
//!   contour list
//!   contour probe [--prec BITS]   (for the test generators; certifies nothing)
//!
//! Every certificate ends with exactly one line beginning with RESULT (the
//! last line of its transcript). Exit status (src/run.rs): 0 when every
//! certificate run closed and, for `all`, when the certificates run are
//! exactly the seventeen of the unit; 2 otherwise; 1 on a usage error; 3 on
//! an internal error outside a certificate.

use contour::cert::Ctx;
use contour::cover::{run_cell, Options, Task};
use contour::q::Q;
use contour::run::{all_exit_code, certificate, exit_code, result_refused, Status};
use contour::statement::{certificate_name, certificates, find, TABLE};
use std::panic::catch_unwind;

fn usage() -> ! {
    eprintln!("usage: contour all [--prec BITS] [--threads T] [--time-limit SECS] [--out DIR]");
    eprintln!("       contour <prism-name> [--prec BITS] [--maxdepth D] [--threads T] [--floor X | --floor-mp] [--time-limit SECS] [--leaf-log FILE]");
    eprintln!("       contour cell KFL CLO CHI R1 R2 T1 T2 [--prec BITS]");
    eprintln!("       contour list");
    eprintln!("       contour probe [--prec BITS]");
    std::process::exit(1);
}

fn real_main() -> i32 {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.is_empty() {
        usage();
    }
    let mut prec: u32 = 128;
    let mut maxdepth: u32 = 23;
    let mut threads: usize = 6;
    let mut floor = Q::int(0);
    let mut floor_mp = false;
    let mut floor_set = false;
    let mut time_limit: u64 = 3600;
    let mut out_dir: Option<String> = None;
    let mut leaf_log: Option<String> = None;
    let mut pos: Vec<String> = Vec::new();
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--prec" => {
                i += 1;
                prec = args.get(i).and_then(|x| x.parse().ok()).unwrap_or_else(|| usage());
            }
            "--maxdepth" => {
                i += 1;
                maxdepth = args.get(i).and_then(|x| x.parse().ok()).unwrap_or_else(|| usage());
            }
            "--floor" => {
                i += 1;
                floor = args.get(i).and_then(|x| Q::parse(x)).unwrap_or_else(|| usage());
                floor_set = true;
                if floor < Q::int(0) {
                    usage();
                }
            }
            "--floor-mp" => floor_mp = true,
            "--time-limit" => {
                i += 1;
                time_limit = args.get(i).and_then(|x| x.parse().ok()).unwrap_or_else(|| usage());
            }
            "--threads" => {
                i += 1;
                threads = args.get(i).and_then(|x| x.parse().ok()).unwrap_or_else(|| usage());
            }
            "--out" => {
                i += 1;
                out_dir = Some(args.get(i).cloned().unwrap_or_else(|| usage()));
            }
            "--leaf-log" => {
                i += 1;
                leaf_log = Some(args.get(i).cloned().unwrap_or_else(|| usage()));
            }
            a if a.starts_with("--") => usage(),
            a => pos.push(a.to_string()),
        }
        i += 1;
    }
    if pos.is_empty() {
        usage();
    }
    if prec < 104 {
        eprintln!("precision below the copy's 104 bits is not allowed");
        return 1;
    }
    if !(2..=6).contains(&threads) {
        eprintln!("threads (main thread included) must be between 2 and 6");
        return 1;
    }
    if maxdepth > 26 {
        eprintln!("depth limit above 26 is not allowed in this run");
        return 1;
    }
    if floor_set && floor_mp {
        usage();
    }
    match pos[0].as_str() {
        "list" => {
            for r in TABLE.iter() {
                let p = r.prism();
                println!("{} [{},{}] k>={} t in [{},{}] M_P {}", p.name, p.cl, p.ch, p.kfl, p.tlo, p.thi, p.mp);
            }
            0
        }
        "probe" => {
            use std::io::BufRead;
            let cx = Ctx::new(prec);
            let stdin = std::io::stdin();
            for line in stdin.lock().lines() {
                let line = match line {
                    Ok(l) => l,
                    Err(_) => break,
                };
                println!("{}", contour::probe::probe_line(&cx, &line));
            }
            0
        }
        "cell" => {
            if pos.len() != 8 {
                usage();
            }
            let kfl: i64 = pos[1].parse().unwrap_or_else(|_| usage());
            let g = |k: usize| Q::parse(&pos[k]).unwrap_or_else(|| usage());
            let t = Task { clo: g(2), chi: g(3), r1: g(4), r2: g(5), t1: g(6), t2: g(7), depth: 0, rc: 0 };
            run_cell(kfl, t, prec);
            0
        }
        "all" => {
            if pos.len() != 1 || floor_set || floor_mp || leaf_log.is_some() || maxdepth != 23 {
                eprintln!("contour all takes only --prec, --threads, --time-limit and --out (depth limit 23, the copy's)");
                return 1;
            }
            if let Some(d) = &out_dir {
                if let Err(e) = std::fs::create_dir_all(d) {
                    eprintln!("cannot create {}: {}", d, e);
                    return 1;
                }
            }
            let expected: Vec<String> = certificates().into_iter().map(|c| c.name).collect();
            let mut specs = certificates();
            // Test hook (it can only make the exit status nonzero): with
            // CONTOUR_TEST_ALL_ONLY=a,b only those certificates are run.
            if let Ok(only) = std::env::var("CONTOUR_TEST_ALL_ONLY") {
                let names: Vec<&str> = only.split(',').map(|x| x.trim()).filter(|x| !x.is_empty()).collect();
                specs.retain(|c| names.contains(&c.name.as_str()));
                println!("test hooks: CONTOUR_TEST_ALL_ONLY runs {} of the {} certificates (this can only refuse)", specs.len(), expected.len());
            }
            let mut ran: Vec<(String, Status)> = Vec::new();
            let mut plain_least: Vec<(String, Option<contour::cert::I>)> = Vec::new();
            let mut floor_closed: Vec<String> = Vec::new();
            for spec in &specs {
                let opt = Options { prec, maxdepth, threads, floor: spec.floor, time_limit, leaf_log: None };
                let outcome = match &out_dir {
                    Some(d) => {
                        let path = std::path::Path::new(d).join(format!("{}.txt", spec.name));
                        match std::fs::File::create(&path) {
                            Ok(f) => {
                                let mut w = std::io::BufWriter::new(f);
                                eprintln!("contour all: {} -> {}", spec.name, path.display());
                                certificate(&spec.name, spec.row, &spec.floor, &opt, &mut w, true)
                            }
                            Err(e) => {
                                // a transcript that cannot be written refuses its certificate
                                let line = result_refused(&spec.name, &format!("TRANSCRIPT WRITE FAILED: cannot create {}: {}", path.display(), e));
                                println!("{}", line);
                                contour::run::Outcome { name: spec.name.clone(), status: Status::Refused, line, least: None }
                            }
                        }
                    }
                    None => {
                        let stdout = std::io::stdout();
                        let mut w = stdout.lock();
                        certificate(&spec.name, spec.row, &spec.floor, &opt, &mut w, false)
                    }
                };
                if spec.floor.is_zero() {
                    plain_least.push((spec.row.name.to_string(), outcome.least.clone()));
                } else if outcome.status == Status::Closed {
                    floor_closed.push(spec.row.name.to_string());
                }
                ran.push((outcome.name, outcome.status));
            }
            let closed = ran.iter().filter(|(_, s)| *s == Status::Closed).count();
            println!("contour all: {} certificates run, {} closed, {} refused", ran.len(), closed, ran.len() - closed);
            let missing: Vec<&String> = expected.iter().filter(|e| !ran.iter().any(|(n, _)| n == *e)).collect();
            if !missing.is_empty() {
                println!(
                    "contour all: INCOMPLETE: {} of the {} certificates of the unit were not run: {}",
                    missing.len(),
                    expected.len(),
                    missing.iter().map(|s| s.as_str()).collect::<Vec<_>>().join(" ")
                );
            }
            // Statement I-T with the constants M_P of Table I.1, per prism.
            for r in TABLE.iter() {
                let mp = Ctx::new(prec).qq(&r.mp_q());
                let by_plain = plain_least.iter().find(|(n, _)| n == r.name).and_then(|(_, l)| l.as_ref()).map(|l| l.gt(&mp));
                let how = if by_plain == Some(true) {
                    "by the run under the copy's rule (its least lower end exceeds M_P)".to_string()
                } else if floor_closed.iter().any(|n| n == r.name) {
                    "by the floor run (every leaf has margin > M_P)".to_string()
                } else {
                    "NOT established by this run".to_string()
                };
                println!("  M > M_P = {} on {}: {}", r.mp, r.name, how);
            }
            all_exit_code(&ran, &expected)
        }
        name => {
            let row = match find(name) {
                Some(r) => r,
                None => usage(),
            };
            if pos.len() != 1 || out_dir.is_some() {
                usage();
            }
            if floor_mp {
                floor = row.mp_q();
            }
            let cname = certificate_name(row, &floor);
            let opt = Options { prec, maxdepth, threads, floor, time_limit, leaf_log: leaf_log.map(std::path::PathBuf::from) };
            let stdout = std::io::stdout();
            let mut w = stdout.lock();
            let outcome = certificate(&cname, row, &floor, &opt, &mut w, false);
            exit_code(&[outcome.status])
        }
    }
}

fn main() {
    let code = match catch_unwind(real_main) {
        Ok(c) => c,
        Err(_) => {
            eprintln!("internal error: the program panicked outside a certificate");
            3
        }
    };
    std::process::exit(code);
}
