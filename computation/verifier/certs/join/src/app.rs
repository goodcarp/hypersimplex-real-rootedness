//! The command line, the order of the checks, the transcript and its RESULT line.
//!
//!   join all [OPTIONS]
//!   join join [--unconditional | --allow-assumed | --missing] [OPTIONS]
//!   join digests [OPTIONS]
//!
//! Every check runs before anything is printed on stdout. A failed check prints
//! `REFUSED: <what>` on stderr, then the line `RESULT ... status=REFUSED reason="..."` on
//! stdout, and exits 1. A panic anywhere (also in a worker thread) and the time limit end the
//! run the same way. Timings go to stderr, so the transcript on stdout is reproducible byte
//! for byte. Exit codes: 0 closed, 1 refused, 2 bad command line, 3 conditional (only with
//! --allow-assumed, when pairs of A_as are missing).

use crate::closing::{self, Verified};
use crate::cover::{self, K_FIRST, K_LAST};
use crate::cover_check;
use crate::domain;
use crate::exact::{need, refuse, Refuse, R};
use crate::inventory;
use crate::machine;
use crate::parallel::panic_text;
use crate::transcripts::{self, Least, Owner, Tables};
use crate::PREC;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::mpsc::{self, RecvTimeoutError};
use std::sync::Mutex;
use std::time::{Duration, Instant};

pub const UNIT: &str = "join";
/// The default input folders, relative to the archive folder.
pub const TRANSCRIPTS_REL: &str = "arb/out";
pub const MACHINE_REL: &str = "data/machine";
pub const DEFAULT_THREADS: usize = 6;
pub const MAX_THREADS: usize = 64;
pub const DEFAULT_TIME_LIMIT: u64 = 3600;

pub const EXIT_CLOSED: u8 = 0;
pub const EXIT_REFUSED: u8 = 1;
pub const EXIT_USAGE: u8 = 2;
pub const EXIT_CONDITIONAL: u8 = 3;

#[derive(PartialEq, Eq, Clone, Copy, Debug)]
pub enum Mode {
    /// the strip 65<=k<=128, 13k<=n<22k must be complete (no assumed pair)
    Default,
    /// the author's name for the same rule
    Unconditional,
    /// the former normal mode: missing pairs of A_as are accepted as (Hyp-3), exit 3
    AllowAssumed,
    /// print the missing pairs as CSV "k,n" (a listing, not a certificate)
    Missing,
}

/// The certificates of the unit, run by `join all`, in order.
pub const CERTIFICATES: [(&str, Mode); 1] = [("join-6", Mode::Default)];

#[derive(Clone, Debug)]
pub struct Args {
    pub cmd: String,
    pub mode: Mode,
    pub archive: PathBuf,
    pub tdir: PathBuf,
    pub mdir: PathBuf,
    pub pinned: bool,
    pub threads: usize,
    pub time_limit: u64,
    pub test_worker_panic: bool,
}

pub fn usage() -> String {
    "usage: join all [OPTIONS]                    run every certificate of the unit (join-6)
       join join [--unconditional | --allow-assumed | --missing] [OPTIONS]
       join digests [OPTIONS]                print the SHA-256 of every input; compare nothing
options:
  --archive DIR       the archive folder (default: $JOIN_ARCHIVE if set, else the folder
                      three levels above this crate, which sits at verifier/certs/join)
  --transcripts DIR   the 28 transcripts (default: <archive>/arb/out)
  --machine DIR       the export of the machine files (default: <archive>/data/machine)
  --threads N         threads of the direct size test, 1 to 64 (default 6)
  --time-limit S      refuse when the run takes more than S seconds (default 3600)
test only (the transcript then says it is not a certificate):
  --unpinned-test-mode   do not compare the digests with the pins
  --test-worker-panic    a worker thread panics (needs --unpinned-test-mode)"
        .into()
}

pub fn default_archive() -> PathBuf {
    match std::env::var_os("JOIN_ARCHIVE") {
        Some(v) if !v.is_empty() => PathBuf::from(v),
        // the crate sits at <archive>/verifier/certs/join
        _ => Path::new(env!("CARGO_MANIFEST_DIR")).join("..").join("..").join(".."),
    }
}

pub fn parse_args(v: &[String]) -> R<Args> {
    if v.is_empty() {
        return refuse(usage());
    }
    let cmd = v[0].clone();
    if cmd != "join" && cmd != "all" && cmd != "digests" {
        return refuse(usage());
    }
    let mut mode = Mode::Default;
    let mut archive: Option<PathBuf> = None;
    let mut tdir: Option<PathBuf> = None;
    let mut mdir: Option<PathBuf> = None;
    let mut pinned = true;
    let mut threads = DEFAULT_THREADS;
    let mut time_limit = DEFAULT_TIME_LIMIT;
    let mut test_worker_panic = false;
    let mut i = 1;
    while i < v.len() {
        let opt = v[i].as_str();
        let value = |i: usize| -> R<&String> {
            match v.get(i + 1) {
                Some(x) => Ok(x),
                None => refuse(format!("{} needs a value\n{}", opt, usage())),
            }
        };
        match opt {
            "--missing" | "--unconditional" | "--allow-assumed" => {
                need(cmd == "join", || format!("{} is an option of 'join join' only\n{}", opt, usage()))?;
                need(mode == Mode::Default, || "--missing, --unconditional and --allow-assumed exclude each other".into())?;
                mode = match opt {
                    "--missing" => Mode::Missing,
                    "--unconditional" => Mode::Unconditional,
                    _ => Mode::AllowAssumed,
                };
            }
            "--archive" => {
                archive = Some(PathBuf::from(value(i)?));
                i += 1;
            }
            "--transcripts" => {
                tdir = Some(PathBuf::from(value(i)?));
                i += 1;
            }
            "--machine" => {
                mdir = Some(PathBuf::from(value(i)?));
                i += 1;
            }
            "--threads" => {
                let s = value(i)?;
                threads = match s.parse::<usize>() {
                    Ok(n) if (1..=MAX_THREADS).contains(&n) => n,
                    _ => return refuse(format!("--threads {:?}: a whole number from 1 to {} is needed", s, MAX_THREADS)),
                };
                i += 1;
            }
            "--time-limit" => {
                let s = value(i)?;
                time_limit = match s.parse::<u64>() {
                    Ok(n) if (1..=10_000_000).contains(&n) => n,
                    _ => return refuse(format!("--time-limit {:?}: a whole number of seconds from 1 to 10000000 is needed", s)),
                };
                i += 1;
            }
            "--unpinned-test-mode" => {
                need(cmd == "join", || "--unpinned-test-mode is an option of 'join join' only".into())?;
                pinned = false;
            }
            "--test-worker-panic" => {
                need(cmd == "join", || "--test-worker-panic is an option of 'join join' only".into())?;
                test_worker_panic = true;
            }
            x => return refuse(format!("unknown argument {:?}\n{}", x, usage())),
        }
        i += 1;
    }
    need(!test_worker_panic || !pinned, || "--test-worker-panic needs --unpinned-test-mode".into())?;
    let archive = archive.unwrap_or_else(default_archive);
    let tdir = tdir.unwrap_or_else(|| archive.join(TRANSCRIPTS_REL));
    let mdir = mdir.unwrap_or_else(|| archive.join(MACHINE_REL));
    Ok(Args { cmd, mode, archive, tdir, mdir, pinned, threads, time_limit, test_worker_panic })
}

/// A folder as the transcript names it: relative to the archive folder, never absolute.
pub fn shown(archive: &Path, dir: &Path) -> String {
    let (c, d) = match (archive.canonicalize(), dir.canonicalize()) {
        (Ok(c), Ok(d)) => (c, d),
        (_, Err(_)) => return "(a folder that does not exist, given on the command line)".into(),
        (Err(_), _) => return "(given on the command line; the archive folder was not found)".into(),
    };
    match d.strip_prefix(&c) {
        Ok(r) if r.as_os_str().is_empty() => "(the archive folder itself)".into(),
        Ok(r) => format!("{} (relative to the archive folder)", r.to_string_lossy()),
        Err(_) => "(a folder outside the archive folder, given on the command line)".into(),
    }
}

/// The name of the certificate a run of `join join` produces.
pub fn certificate_name(a: &Args) -> String {
    let base = match a.mode {
        Mode::Default => "join-6",
        Mode::Unconditional => "join-6-unconditional",
        Mode::AllowAssumed => "join-6-allow-assumed",
        Mode::Missing => "join-6-missing",
    };
    if a.pinned {
        base.to_string()
    } else {
        format!("{}-unpinned-test-not-a-certificate", base)
    }
}

/// What a run that passed every check hands back for printing.
pub struct Closed {
    pub lines: Vec<String>,
    pub missing: Vec<(i64, i64)>,
    /// the rank-halves of the cover, as the closing checks verified them (the measure count's
    /// list and the direct size test's record, which must agree)
    pub cells: i64,
    /// the depth of subdivision of the verified records: 0, the join subdivides nothing (each
    /// record is a whole rank-half)
    pub depth: u32,
    /// `least_text` of the least gate slack (`Least`), the only source of the RESULT's least
    pub least: String,
    pub domain: String,
}

/// The `least` field of the RESULT line: the least exact slack over all ball gates (see
/// `transcripts::Least::see`), truncated toward zero to 4 significant digits.
pub fn least_text(least: &Least) -> R<String> {
    match &least.v {
        Some((x, _)) => {
            need(x.is_pos(), || format!("internal: the least slack {} is not positive", x))?;
            Ok(x.approx(4))
        }
        None => refuse("internal: no gate was decided"),
    }
}

fn timing(what: &str, t: Instant) {
    let ms = t.elapsed().as_millis();
    eprintln!("join: {} took {}.{:03} s", what, ms / 1000, ms % 1000);
}

fn check_deadline(deadline: Instant) -> R<()> {
    need(Instant::now() <= deadline, || "time limit exceeded".into())
}

fn owners_in_words(t: &Tables) -> String {
    let mut seen: Vec<&Owner> = Vec::new();
    for o in t.fwd.iter().chain(t.rev.iter()) {
        if !seen.iter().any(|s| s.name == o.name) {
            seen.push(o);
        }
    }
    let mut parts = Vec::new();
    for o in seen {
        let f = t.fwd.iter().any(|x| x.name == o.name);
        let r = t.rev.iter().any(|x| x.name == o.name);
        let ranks = match o.top {
            None => format!("k>={}", o.floor),
            Some(top) => format!("k={}..{}", o.floor, top),
        };
        let halves = match (f, r) {
            (true, true) => "",
            (true, false) => " forward half only",
            _ => " reversed half only",
        };
        parts.push(format!("{} [{},{}] {}{}", o.name, o.lo, o.hi, ranks, halves));
    }
    parts.join(", ")
}

/// Every check of the join, in order. Nothing is printed on stdout here.
pub fn run_checks(a: &Args, deadline: Instant) -> R<Closed> {
    let t0 = Instant::now();
    let mut out: Vec<String> = Vec::new();
    out.push("join-6 re-established: blind re-implementation (Rust; exact integers and rationals; ivl/MPFR for the seam constants)".into());
    let mode_text = match a.mode {
        Mode::Default => "mode default: every pair of the strip 65<=k<=128, 13k<=n<22k must be a row (the rule of --unconditional; --allow-assumed gives the former normal mode)",
        Mode::Unconditional => "mode --unconditional (the same rule as the default)",
        Mode::AllowAssumed => "mode --allow-assumed: missing pairs of A_as are accepted as the hypothesis (Hyp-3); the run is then conditional and exits 3",
        Mode::Missing => "mode --missing",
    };
    out.push(format!("{}{}", mode_text, if a.pinned { "" } else { "  *** UNPINNED TEST MODE: digests not compared; NOT A CERTIFICATE ***" }));
    out.push(format!("transcripts {}", shown(&a.archive, &a.tdir)));
    out.push(format!("machine files {}", shown(&a.archive, &a.mdir)));
    out.push(format!("interval precision {} bits (the copy's author run: 104 bits); every other quantity is an exact integer, rational or decimal", PREC));

    out.push(format!("[1] inventory: SHA-256 (this crate's own) of the 28 transcripts and the 4 CSV files; every digest pinned in this crate's {} (repair of L.14 'Authentication')", inventory::PINS_FILE));
    let inp = inventory::load(&a.tdir, &a.mdir, a.pinned, &mut out)?;
    need(inp.texts.len() == inventory::TRANSCRIPTS.len() && inp.csvs.len() == inventory::CSV_NAMES.len(), || {
        format!("closing check: {} transcripts and {} CSV files read, the inventory names {} and {}", inp.texts.len(), inp.csvs.len(), inventory::TRANSCRIPTS.len(), inventory::CSV_NAMES.len())
    })?;
    check_deadline(deadline)?;

    let mut least = Least::default();
    out.push("[2] low-rank transcripts (L.14 item 2)".into());
    let (ranks, nlow) = transcripts::lowranks(&inp.texts, &mut out, &mut least)?;

    out.push("[3] scalar transcripts (L.14 item 3): ball gates, each ball [mid +/- rad] read exactly and required certainly below/above the stated threshold".into());
    let den = transcripts::scalars(&inp.texts, &mut out, &mut least)?;

    out.push("[4] prisms (Table L.10.1) and signed rectangles (G-T) (L.14 item 4)".into());
    let tables = transcripts::domains(&inp.texts, &mut out, &mut least)?;
    for (label, tab) in [("forward", &tables.fwd), ("reversed", &tables.rev)] {
        out.push(format!(
            "  {} table: {}",
            label,
            tab.iter().map(|o| format!("{} [{},{}] k>={}{}", o.name, o.lo, o.hi, o.floor, o.top.map(|t| format!("..{}", t)).unwrap_or_default())).collect::<Vec<_>>().join("; ")
        ));
    }
    timing("sections [1] to [4]", t0);
    check_deadline(deadline)?;

    let t5 = Instant::now();
    out.push("[5] machine files (L.12, L.13, L.14 item 6), export data/machine/".into());
    let mo = machine::machine(&inp.csvs, &mut out)?;
    timing("section [5]", t5);
    // By default the strip must be complete; a missing pair is refused here
    if (a.mode == Mode::Default || a.mode == Mode::Unconditional) && !mo.missing.is_empty() {
        return refuse(format!(
            "unproved machine pairs: {} (the strip 13k<=n<22k is not complete; --allow-assumed accepts missing pairs of A_as as the hypothesis (Hyp-3))",
            mo.missing.len()
        ));
    }
    check_deadline(deadline)?;

    let t6 = Instant::now();
    out.push(format!("[6] integer cover of the sizes 2k..22k, every rank {}..{}, both halves (L.15)", K_FIRST, K_LAST));
    let st = cover::run_cover(&tables, &den, &mut out)?;
    timing("section [6], the merge, the real cover and the measure count", t6);
    let t6b = Instant::now();
    let panic_at = if a.test_worker_panic && !a.pinned { Some(K_FIRST + 7) } else { None };
    let (_, sizes, direct) = cover::run_direct(&tables, &den, a.threads, deadline, panic_at, &mut out)?;
    timing(&format!("section [6], the direct size test on {} threads", a.threads), t6b);
    check_deadline(deadline)?;

    let t7 = Instant::now();
    out.push("[7] seams and continuations (L.9, L.15) and the constant of L.6".into());
    let seam_rec = cover::seams(&tables, &den, PREC, &mut out)?;
    timing("section [7]", t7);

    let t8 = Instant::now();
    out.push("[8] tightness (L.15): each rank-capped owner removed in turn (informational; not a gate)".into());
    cover::tightness(&tables, &den, &mut out)?;
    timing("section [8]", t8);
    check_deadline(deadline)?;

    // [9] the cover check (exact), before the closing line
    out.push("[9] cover check (exact rational and integer arithmetic, before the closing line; a failure refuses the run)".into());
    let mut ncells = 0usize;
    for t in &tables.tilings {
        out.push(cover_check::tiling(t)?);
        ncells += t.cells.len();
    }
    out.push(format!("  prism tilings: {} bands, {} ratio cells, each band tiled exactly", tables.tilings.len(), ncells));
    out.push(st.measure.finish()?);
    need(st.measure.sizes == sizes, || format!("cover check: the measure count gives {} sizes, the direct size test {}", st.measure.sizes, sizes))?;
    out.push(cover_check::machine_partition(mo.required, mo.from, mo.missing.len())?);
    // the closing checks: what ran is the whole of what the domain text will say (closing.rs)
    closing::owners_are_the_statement(&tables)?;
    closing::density_is_the_statement(&den)?;
    closing::low_ranks_are_the_statement(&ranks)?;
    let measured_halves = closing::measure_is_the_statement(&st.measure)?;
    let direct_halves = closing::direct_is_the_statement(&direct)?;
    need(measured_halves == direct_halves && st.halves == measured_halves, || {
        format!("closing check: the cover loop closed {} rank-halves, the measure count saw {}, the direct size test decided {}", st.halves, measured_halves, direct_halves)
    })?;
    need(direct.sizes == sizes && st.measure.sizes == sizes, || format!("closing check: the direct size test returned {} sizes and recorded {}", sizes, direct.sizes))?;
    closing::machine_is_the_statement(&mo)?;
    if a.mode == Mode::Default || a.mode == Mode::Unconditional {
        need(mo.missing.len() == domain::ASSUMED_ALLOWED, || format!("closing check: {} assumed pairs, the certificate allows {}", mo.missing.len(), domain::ASSUMED_ALLOWED))?;
    }
    closing::seams_are_the_statement(&seam_rec, PREC)?;
    out.push("  cover check PASSED".into());

    // the gate count, two ways
    let ngates = out.iter().filter(|l| l.contains("   slack ")).count();
    need(least.gates == ngates + nlow, || format!("internal: {} gates recorded, {} + {} printed", least.gates, ngates, nlow))?;
    let least_field = least_text(&least)?;
    let (lslack, llabel) = match &least.v {
        Some(x) => x.clone(),
        None => return refuse("internal: no gate was decided"),
    };

    out.push("summary".into());
    out.push(format!(
        "  short route: 25 verified input transcripts; both orientations at every rank {}..{} and the unbounded seams",
        K_FIRST, K_LAST
    ));
    out.push(format!("  low rank: {} rank certificates, c>=22; rank two exact, exception (n,k)=(4,2)", ranks.len()));
    out.push(format!("  machine files: {} including one exception; {}; {}; {}", mo.rows[0], mo.rows[1], mo.rows[2], mo.rows[3]));
    out.push(format!("  prospective strip: {} total, {} missing; every other required pair present", mo.strip4, mo.missing.len()));
    out.push(format!(
        "  gates: {} scalar, prism and zone ball gates and {} low-rank ball gates passed, each an exact comparison of a printed ball with its threshold; {} rank-halves of the cover closed (cells); depth: not applicable (no subdivision); {} machine rows with certified 1",
        ngates, nlow, st.halves, mo.certified_total
    ));
    let _ = lslack;
    out.push(format!("  least slack of the ball gates: {} (the exact slack truncated toward zero), at {}", least_field, llabel));
    if mo.missing.is_empty() {
        out.push("  unconditional: the assumed set is empty".into());
    }
    // the owners in words, from the stated tables (owners_are_the_statement showed they are
    // the tables the cover ran on)
    let (sf, sr) = closing::stated_tables()?;
    let stated = Tables { fwd: sf, rev: sr, tilings: Vec::new() };
    let domain = closing::domain_text(&Verified {
        pinned: a.pinned,
        transcripts: inp.texts.len(),
        csvs: inp.csvs.len(),
        pins_file: inventory::PINS_FILE,
        scalar_gates: ngates,
        low_gates: nlow,
        owners: owners_in_words(&stated),
        certified_rows: mo.certified_total,
        assumed: mo.missing.len(),
        halves: measured_halves,
        sizes: direct.sizes,
        reach: seam_rec.reach.clone(),
        prec: PREC,
    });
    timing("the whole run", t0);
    Ok(Closed { lines: out, missing: mo.missing, cells: measured_halves, depth: 0, least: least_field, domain })
}

// ----------------------------------------------------------------------------------------------
// panics, the time limit, and the RESULT line
// ----------------------------------------------------------------------------------------------

static PANIC_MSG: Mutex<Option<String>> = Mutex::new(None);

fn install_panic_hook() {
    std::panic::set_hook(Box::new(|info| {
        let msg = panic_text(info.payload());
        // the last two components of the file only: a dependency's path could be absolute
        let short = |f: &str| -> String {
            let parts: Vec<&str> = f.split(['/', '\\']).filter(|x| !x.is_empty()).collect();
            parts[parts.len().saturating_sub(2)..].join("/")
        };
        let loc = info.location().map(|l| format!(" at {}:{}", short(l.file()), l.line())).unwrap_or_default();
        let mut g = PANIC_MSG.lock().unwrap_or_else(|e| e.into_inner());
        if g.is_none() {
            *g = Some(format!("{}{}", msg, loc));
        }
    }));
}

fn take_panic() -> String {
    let g = PANIC_MSG.lock().unwrap_or_else(|e| e.into_inner());
    g.clone().unwrap_or_else(|| "no message".into())
}

/// Run the checks on their own thread; the caller waits at most until the deadline.
fn guarded(a: &Args, deadline: Instant) -> R<Closed> {
    let (tx, rx) = mpsc::channel();
    let a2 = a.clone();
    let spawned = std::thread::Builder::new().name("join-run".into()).spawn(move || {
        let r = run_checks(&a2, deadline);
        let _ = tx.send(r);
    });
    if let Err(e) = spawned {
        return refuse(format!("internal error: cannot start the run thread: {}", e));
    }
    let wait = deadline.saturating_duration_since(Instant::now());
    match rx.recv_timeout(wait) {
        Ok(r) => r,
        Err(RecvTimeoutError::Timeout) => refuse(format!("time limit of {} s exceeded", a.time_limit)),
        Err(RecvTimeoutError::Disconnected) => refuse(format!("internal error: the run panicked: {}", take_panic())),
    }
}

/// Plain words for a RESULT line: no double quote, no line break.
pub fn plain(s: &str) -> String {
    s.replace('"', "'").replace(['\n', '\r'], " ")
}

pub fn result_closed(name: &str, c: &Closed) -> String {
    format!(
        "RESULT unit={} certificate={} status=CLOSED cells={} depth={} least={} prec={} domain=\"{}\"",
        UNIT,
        name,
        c.cells,
        c.depth,
        c.least,
        PREC,
        plain(&c.domain)
    )
}

pub fn result_refused(name: &str, reason: &str) -> String {
    format!("RESULT unit={} certificate={} status=REFUSED reason=\"{}\"", UNIT, name, plain(reason))
}

/// Write lines to stdout and flush. A failed write or flush is an error, never ignored.
pub fn emit<W: Write>(w: &mut W, lines: &[String]) -> std::io::Result<()> {
    for l in lines {
        w.write_all(l.as_bytes())?;
        w.write_all(b"\n")?;
    }
    w.flush()
}

/// Print a refusal: the reason on stderr, the RESULT refusal line on stdout (unless the run was
/// the --missing listing). The exit code is EXIT_REFUSED whether or not stdout can be written.
fn print_refused<W: Write>(w: &mut W, a: &Args, name: &str, m: &str) -> u8 {
    eprintln!("REFUSED: {}", m);
    if a.mode != Mode::Missing {
        if let Err(e) = emit(w, &[result_refused(name, m)]) {
            eprintln!("REFUSED: cannot write the RESULT line: {}", e);
        }
    }
    EXIT_REFUSED
}

/// One certificate (or the --missing listing): run, print, return the exit code. The transcript
/// is written and flushed before the RESULT line; if that fails, the certificate is refused and
/// no CLOSED line is written.
pub fn run_one<W: Write>(w: &mut W, a: &Args, name: &str, deadline: Instant) -> u8 {
    match guarded(a, deadline) {
        Err(Refuse(m)) => print_refused(w, a, name, &m),
        Ok(c) => {
            if a.mode == Mode::Missing {
                let mut v = vec!["k,n".to_string()];
                v.extend(c.missing.iter().map(|(k, n)| format!("{},{}", k, n)));
                return match emit(w, &v) {
                    Ok(()) => EXIT_CLOSED,
                    Err(e) => {
                        eprintln!("REFUSED: cannot write the listing: {}", e);
                        EXIT_REFUSED
                    }
                };
            }
            if let Err(e) = emit(w, &c.lines) {
                return print_refused(w, a, name, &format!("cannot write the transcript: {}", e));
            }
            if !c.missing.is_empty() {
                // only --allow-assumed gets here with missing pairs
                let v = vec![
                    format!("CONDITIONAL ON (Hyp-3) FOR {} PAIRS", c.missing.len()),
                    result_refused(name, &format!("conditional on (Hyp-3) for {} pairs of A_as (--allow-assumed); not a certificate of the complete strip", c.missing.len())),
                ];
                if let Err(e) = emit(w, &v) {
                    eprintln!("REFUSED: cannot write the transcript: {}", e);
                    return EXIT_REFUSED;
                }
                return EXIT_CONDITIONAL;
            }
            match emit(w, &[result_closed(name, &c)]) {
                Ok(()) => EXIT_CLOSED,
                Err(e) => {
                    eprintln!("REFUSED: cannot write the RESULT line: {}", e);
                    EXIT_REFUSED
                }
            }
        }
    }
}

/// The exit code of `join all` from the exit codes of its certificates, in order: 0 only if
/// there is at least one certificate and every one closed; otherwise the largest code (1
/// refused, 3 conditional), never 0.
pub fn all_exit_code(codes: &[u8]) -> u8 {
    if codes.is_empty() {
        return EXIT_REFUSED;
    }
    if codes.iter().all(|&c| c == EXIT_CLOSED) {
        return EXIT_CLOSED;
    }
    let worst = codes.iter().copied().max().unwrap_or(EXIT_REFUSED);
    if worst == EXIT_CLOSED {
        EXIT_REFUSED
    } else {
        worst
    }
}

pub fn main_entry() -> ExitCode {
    install_panic_hook();
    let argv: Vec<String> = std::env::args().skip(1).collect();
    let a = match parse_args(&argv) {
        Ok(a) => a,
        Err(Refuse(m)) => {
            eprintln!("{}", m);
            return ExitCode::from(EXIT_USAGE);
        }
    };
    let deadline = Instant::now() + Duration::from_secs(a.time_limit);
    let stdout = std::io::stdout();
    let mut w = stdout.lock();
    match a.cmd.as_str() {
        "digests" => {
            let mut log = Vec::new();
            match inventory::load(&a.tdir, &a.mdir, false, &mut log) {
                Ok(_) => match emit(&mut w, &log) {
                    Ok(()) => ExitCode::SUCCESS,
                    Err(e) => {
                        eprintln!("REFUSED: cannot write the digests: {}", e);
                        ExitCode::from(EXIT_REFUSED)
                    }
                },
                Err(Refuse(m)) => {
                    eprintln!("REFUSED: {}", m);
                    ExitCode::from(EXIT_REFUSED)
                }
            }
        }
        "join" => ExitCode::from(run_one(&mut w, &a, &certificate_name(&a), deadline)),
        _ => {
            // all: every certificate in turn, under one time limit; 0 only if all close
            let mut codes = Vec::new();
            for (name, mode) in CERTIFICATES.iter() {
                let mut b = a.clone();
                b.mode = *mode;
                codes.push(run_one(&mut w, &b, name, deadline));
            }
            ExitCode::from(all_exit_code(&codes))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn args(v: &[&str]) -> R<Args> {
        parse_args(&v.iter().map(|s| s.to_string()).collect::<Vec<_>>())
    }

    #[test]
    fn command_lines() {
        let a = args(&["join"]).unwrap();
        assert_eq!(a.mode, Mode::Default);
        assert_eq!(a.threads, 6);
        assert!(a.tdir.ends_with(TRANSCRIPTS_REL));
        assert!(args(&["join", "--missing", "--unconditional"]).is_err());
        assert!(args(&["all", "--missing"]).is_err());
        assert!(args(&["all", "--unpinned-test-mode"]).is_err());
        assert!(args(&["join", "--test-worker-panic"]).is_err());
        assert!(args(&["join", "--threads", "0"]).is_err());
        assert!(args(&["join", "--threads", "65"]).is_err());
        assert!(args(&["join", "--time-limit"]).is_err());
        assert!(args(&["join", "--bogus"]).is_err());
        assert!(args(&["nothing"]).is_err());
        let b = args(&["join", "--archive", "/c", "--machine", "/m", "--allow-assumed"]).unwrap();
        assert_eq!(b.tdir, PathBuf::from("/c").join(TRANSCRIPTS_REL));
        assert_eq!(b.mdir, PathBuf::from("/m"));
        assert_eq!(b.mode, Mode::AllowAssumed);
        assert_eq!(certificate_name(&b), "join-6-allow-assumed");
    }

    /// K-P3: an unpinned run never carries the name of the certificate.
    #[test]
    fn an_unpinned_run_is_never_named_as_the_certificate() {
        for (extra, base) in [(None, "join-6"), (Some("--unconditional"), "join-6-unconditional"), (Some("--allow-assumed"), "join-6-allow-assumed"), (Some("--missing"), "join-6-missing")] {
            let mut v = vec!["join"];
            v.extend(extra);
            assert_eq!(certificate_name(&args(&v).unwrap()), base);
            v.push("--unpinned-test-mode");
            assert_eq!(certificate_name(&args(&v).unwrap()), format!("{}-unpinned-test-not-a-certificate", base));
            v.push("--test-worker-panic");
            assert_eq!(certificate_name(&args(&v).unwrap()), format!("{}-unpinned-test-not-a-certificate", base));
        }
    }

    /// K-P1: the exit code of `join all` is 0 only if every certificate closed.
    #[test]
    fn the_exit_code_of_all() {
        assert_eq!(all_exit_code(&[EXIT_CLOSED]), 0);
        assert_eq!(all_exit_code(&[EXIT_CLOSED, EXIT_CLOSED]), 0);
        assert_eq!(all_exit_code(&[EXIT_REFUSED, EXIT_CLOSED]), EXIT_REFUSED);
        assert_eq!(all_exit_code(&[EXIT_CLOSED, EXIT_REFUSED]), EXIT_REFUSED);
        assert_eq!(all_exit_code(&[EXIT_REFUSED]), EXIT_REFUSED);
        assert_eq!(all_exit_code(&[EXIT_CONDITIONAL, EXIT_CLOSED]), EXIT_CONDITIONAL);
        assert_eq!(all_exit_code(&[EXIT_REFUSED, EXIT_CONDITIONAL]), EXIT_CONDITIONAL);
        assert_eq!(all_exit_code(&[]), EXIT_REFUSED);
        for v in [[1u8, 0], [0, 1], [3, 0], [0, 3], [1, 1], [2, 0]] {
            assert_ne!(all_exit_code(&v), 0, "{:?}", v);
        }
    }

    /// A transcript that cannot be written is a refusal, and no CLOSED line follows.
    #[test]
    fn a_failed_write_is_an_error() {
        struct Broken;
        impl Write for Broken {
            fn write(&mut self, _: &[u8]) -> std::io::Result<usize> {
                Err(std::io::Error::new(std::io::ErrorKind::BrokenPipe, "closed"))
            }
            fn flush(&mut self) -> std::io::Result<()> {
                Ok(())
            }
        }
        struct NoFlush(Vec<u8>);
        impl Write for NoFlush {
            fn write(&mut self, b: &[u8]) -> std::io::Result<usize> {
                self.0.extend_from_slice(b);
                Ok(b.len())
            }
            fn flush(&mut self) -> std::io::Result<()> {
                Err(std::io::Error::new(std::io::ErrorKind::Other, "disk full"))
            }
        }
        assert!(emit(&mut Broken, &["x".to_string()]).is_err());
        assert!(emit(&mut NoFlush(Vec::new()), &["x".to_string()]).is_err());
        let mut ok = Vec::new();
        emit(&mut ok, &["a".to_string(), "b".to_string()]).unwrap();
        assert_eq!(ok, b"a\nb\n");
        // a run that refuses at once (no inputs) on a broken stdout still exits 1
        let empty = std::env::temp_dir().join("join-app-test-no-such-folder-x");
        let a = args(&["join", "--transcripts", empty.to_str().unwrap(), "--machine", empty.to_str().unwrap()]).unwrap();
        let far = Instant::now() + Duration::from_secs(60);
        assert_eq!(run_one(&mut Broken, &a, "join-6", far), EXIT_REFUSED);
    }

    #[test]
    fn result_lines_are_one_line_without_inner_quotes() {
        let r = result_refused("join-6", "a \"quoted\"\nthing");
        assert_eq!(r, "RESULT unit=join certificate=join-6 status=REFUSED reason=\"a 'quoted' thing\"");
        assert_eq!(r.matches('"').count(), 2);
    }

    #[test]
    fn folders_are_shown_relative_or_not_at_all() {
        let crate_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
        let s = shown(&crate_dir.join(".."), &crate_dir.join("src"));
        let name = crate_dir.canonicalize().unwrap().file_name().unwrap().to_string_lossy().into_owned();
        assert_eq!(s, format!("{}/src (relative to the archive folder)", name));
        assert!(!shown(&crate_dir.join("src"), crate_dir).contains('/'));
        assert!(!shown(crate_dir, &crate_dir.join("no-such-folder")).contains('/'));
    }
}
