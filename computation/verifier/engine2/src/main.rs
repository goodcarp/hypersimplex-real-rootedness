//! engine2: the second engine for the sign certificates of the hypersimplex
//! proof (condition (G) at the grid nodes), written from SPEC.md on the `ivl`
//! interval layer. See SOUNDNESS.md.
//!
//!     engine2 strip K0 K1 LO HI --out FILE.csv [--threads T] [--allow-new-binary]
//!     engine2 pair k n [--verbose] [--no-skip]
//!     engine2 selftest

#![deny(unsafe_code)]

mod eval;
mod exact;
mod fastcheck;
mod output;
mod selftest;
mod sha256;
mod tls;

use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

const USAGE: &str = "usage:
  engine2 strip K0 K1 LO HI --out FILE.csv [--threads T] [--allow-new-binary]
        every pair K0 <= k <= K1, LO*k <= n < HI*k; one CSV row per pair,
        appended as each pair finishes; a rerun skips pairs already present.
        FILE.csv.meta records each start (sha256 of this binary, MPFR
        version); a rerun with another binary is refused unless
        --allow-new-binary is given (the change is then recorded)
  engine2 pair k n [--verbose] [--no-skip]
        one pair; prints its CSV row; --verbose first prints every node as
        'node j prec lo hi' (the enclosure of m_j, outward-rounded decimals);
        --no-skip evaluates every root (for testing)
  engine2 selftest
        built-in checks, exit 0 only if all pass
  engine2 --version
        version, MPFR version and the sha256 of this binary
CSV columns: k,n,D,certified,margin_lo,margin_hi,margin_at_j,max_prec_bits,terms,seconds";

fn die(msg: &str) -> ! {
    eprintln!("engine2: {}", msg);
    eprintln!("{}", USAGE);
    std::process::exit(2);
}

/// A run-time error (not a usage error): message only, exit status 1.
fn fail(msg: &str) -> ! {
    eprintln!("engine2: {}", msg);
    std::process::exit(1);
}

fn parse_u32(s: &str, what: &str) -> u32 {
    s.parse::<u32>().unwrap_or_else(|_| die(&format!("bad {}: {:?}", what, s)))
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.first().map(|s| s.as_str()) {
        Some("strip") => cmd_strip(&args[1..]),
        Some("pair") => cmd_pair(&args[1..]),
        Some("selftest") => {
            if args.len() != 1 {
                die("selftest takes no arguments");
            }
            let ok = selftest::run();
            std::process::exit(if ok { 0 } else { 1 });
        }
        Some("stats") => cmd_stats(&args[1..]),
        Some("--help") | Some("-h") => println!("{}", USAGE),
        Some("--version") => println!(
            "engine2 {} (MPFR {}) sha256 {}",
            env!("CARGO_PKG_VERSION"),
            ivl::mpfr_version(),
            output::binary_digest().unwrap_or_else(|e| format!("unknown ({})", e))
        ),
        _ => die("unknown or missing command"),
    }
}

fn check_pair(k: u32, n: u32) {
    if k < 2 || n < 2 * k {
        die(&format!("need k >= 2 and n >= 2k, got (k, n) = ({}, {})", k, n));
    }
    if n > 1 << 20 {
        die("n too large");
    }
}

fn cmd_pair(args: &[String]) {
    let mut pos = Vec::new();
    let mut verbose = false;
    let mut skip = true;
    for a in args {
        match a.as_str() {
            "--verbose" => verbose = true,
            "--no-skip" => skip = false,
            _ => pos.push(a.clone()),
        }
    }
    if pos.len() != 2 {
        die("pair takes k and n");
    }
    let k = parse_u32(&pos[0], "k");
    let n = parse_u32(&pos[1], "n");
    check_pair(k, n);
    if verbose {
        println!("# node j prec lo hi   (enclosure of m_j; lo rounded down, hi rounded up)");
    }
    let res = eval::eval_pair(k, n, skip, |node| {
        if verbose {
            // An UNDEFINED enclosure is printed as -inf inf (still an enclosure).
            let digits = ((node.prec as usize) * 30103 / 100000 + 5).min(120);
            let (lo, hi) = match node.m.endpoints() {
                Some((lo, hi)) => (lo.to_sci(digits, ivl::Rnd::Down), hi.to_sci(digits, ivl::Rnd::Up)),
                None => (None, None),
            };
            println!("node {} {} {} {}", node.j, node.prec, lo.unwrap_or_else(|| "-inf".into()), hi.unwrap_or_else(|| "inf".into()));
        }
    });
    if verbose {
        println!("{}", output::HEADER);
    }
    println!("{}", output::row(&res));
}

fn cmd_strip(args: &[String]) {
    let mut pos = Vec::new();
    let mut out: Option<PathBuf> = None;
    let mut threads: usize = 1;
    let mut allow_new_binary = false;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--allow-new-binary" => allow_new_binary = true,
            "--out" => {
                i += 1;
                out = Some(PathBuf::from(args.get(i).unwrap_or_else(|| die("--out needs a file"))));
            }
            "--threads" => {
                i += 1;
                threads = parse_u32(args.get(i).unwrap_or_else(|| die("--threads needs a number")), "threads") as usize;
            }
            a => pos.push(a.to_string()),
        }
        i += 1;
    }
    if pos.len() != 4 {
        die("strip takes K0 K1 LO HI");
    }
    let (k0, k1, lo, hi) = (parse_u32(&pos[0], "K0"), parse_u32(&pos[1], "K1"), parse_u32(&pos[2], "LO"), parse_u32(&pos[3], "HI"));
    if k0 < 2 || k1 < k0 || lo < 2 || hi <= lo {
        die("need 2 <= K0 <= K1 and 2 <= LO < HI");
    }
    let out = out.unwrap_or_else(|| die("strip needs --out FILE.csv"));
    if threads == 0 {
        die("--threads must be at least 1");
    }
    if threads > 1 && !tls::mpfr_is_thread_safe() {
        fail("this MPFR was not built thread-safe (mpfr_buildopt_tls_p() = 0); use --threads 1");
    }
    // every pair of the strip must be valid (k >= 2, 2k <= n <= 2^20)
    // before anything is opened; LO >= 2 gives n >= 2k
    if u64::from(hi) * u64::from(k1) > (1u64 << 20) + 1 {
        die("n too large");
    }
    let run = output::RunInfo {
        strip: output::Strip { k0, k1, lo, hi },
        threads,
        allow_new_binary,
        sha256: output::binary_digest().unwrap_or_else(|e| fail(&e)),
    };
    let (sink, done) = output::Out::open(&out, &run).unwrap_or_else(|e| fail(&e));
    let mut work: Vec<(u32, u32)> = Vec::new();
    for k in k0..=k1 {
        for n in lo * k..hi * k {
            if !done.contains(&(k, n)) {
                work.push((k, n));
            }
        }
    }
    // Largest pairs first (by k*D), so that the last pairs of a run are short.
    work.sort_by_key(|&(k, n)| std::cmp::Reverse(u64::from(k) * u64::from(eval::big_d(k, n))));
    let total = work.len();
    eprintln!(
        "[engine2] strip k {}..={}, n in [{}k, {}k): {} pairs already in {}, {} to do, {} thread(s)",
        k0,
        k1,
        lo,
        hi,
        done.len(),
        out.display(),
        total,
        threads
    );
    let next = AtomicUsize::new(0);
    let finished = AtomicUsize::new(0);
    let start = Instant::now();
    std::thread::scope(|s| {
        for _ in 0..threads {
            s.spawn(|| loop {
                let i = next.fetch_add(1, Ordering::SeqCst);
                if i >= total {
                    break;
                }
                let (k, n) = work[i];
                let res = eval::eval_pair(k, n, true, |_| {});
                sink.write_line(&output::row(&res)).unwrap_or_else(|e| panic!("output: {}", e));
                let f = finished.fetch_add(1, Ordering::SeqCst) + 1;
                if f % 1000 == 0 || f == total {
                    eprintln!("[engine2] {} of {} pairs, {:.0} s", f, total, start.elapsed().as_secs_f64());
                }
            });
        }
    });
    eprintln!("[engine2] done: {} pairs in {:.1} s", total, start.elapsed().as_secs_f64());
}

/// `engine2 stats k n [j ...]`: measurement aid, not part of the certificate.
/// Evaluates the nodes at 128 bits once and prints, per node and in total,
/// the sections whose first-root bound was computed, the roots evaluated and
/// the skips, with the time.
fn cmd_stats(args: &[String]) {
    if args.len() < 2 {
        die("stats takes k n [j ...]");
    }
    let k = parse_u32(&args[0], "k");
    let n = parse_u32(&args[1], "n");
    check_pair(k, n);
    let d = eval::big_d(k, n);
    let js: Vec<u32> = if args.len() > 2 { args[2..].iter().map(|a| parse_u32(a, "j")).collect() } else { (1..d).collect() };
    let mut t = eval::Tables::new(k, n, eval::START_PREC);
    let (mut checked, mut terms, mut skips) = (0u64, 0u64, 0u64);
    let start = Instant::now();
    for &j in &js {
        let (ev, c) = eval::eval_node_opts(&mut t, j, eval::Opts::PRODUCTION, None);
        checked += c;
        terms += ev.terms;
        skips += ev.skips;
        if args.len() > 2 {
            println!("j={} sections_checked={} roots={} skips={} m={}", j, c, ev.terms, ev.skips, ev.m.to_decimal_string(20));
        }
    }
    let s = start.elapsed().as_secs_f64();
    println!(
        "k={} n={} nodes={} sections_checked={} ({:.1}/node) roots={} ({:.1}/node) skips={} seconds={:.3} us/root={:.1}",
        k, n, js.len(), checked, checked as f64 / js.len() as f64, terms, terms as f64 / js.len() as f64, skips, s, s * 1e6 / terms.max(1) as f64
    );
}
