//! zones: a clean-room re-implementation, written from the reading copy's
//! Part G (steps G.5 to G.19) alone, of the five zone certificates, on the
//! ivl outward-rounded interval layer over MPFR.
//!
//!   zones all      every certificate below in turn; exit 0 only if all close
//!   zones radial   radial base < .44 on c in [6,9], < .30 on [9,22]  (G.17)
//!   zones six      reversed half, c in [6,7],  129 <= k <= 215       (G.19)
//!   zones seven    both halves,   c in [7,8],  129 <= k <= 500
//!   zones nine     both halves,   c in [8,10], 129 <= k <= 2800
//!   zones high     both halves,   c in [10,22], 129 <= k <= 19800
//!   zones leaf C0N C0D C1N C1D K0 K1 WLN WLD WHN WHD fwd|rev
//!                  trace every intermediate quantity of one slab
//!
//! Options: --prec BITS (default 96, the copy's precision; at least 96),
//!          --threads N (default 6, at most 6),
//!          --depth D (w-hat refusal at width 2^-D; default 8 = 1/256),
//!          --time-limit S (seconds per certificate, decimal; default 3600),
//!          --leaves-dir DIR (write DIR/leaves-<name>.txt, the accepted cells),
//!          --cells A:B (run only c-cells A..B-1, counted from 0; a PARTIAL
//!          run, which prints no closing line and a RESULT line with
//!          status=PARTIAL, never CLOSED; exit 3),
//!          --test-panic-cell I (test hook: the worker of c-cell index I
//!          panics; the run must refuse).
//!
//! Every certificate ends with exactly one line beginning with RESULT
//! (src/result.rs):
//!   RESULT unit=zones certificate=NAME status=CLOSED cells=.. depth=..
//!          least=.. prec=.. domain="..."
//!   RESULT unit=zones certificate=NAME status=REFUSED reason="..."
//!   RESULT unit=zones certificate=NAME status=PARTIAL reason="..."
//! The domains are stated once, in src/domain.rs; the cover check and the
//! domain text are both taken from there.
//! Exit status (result::exit_code): 0 only when every certificate run
//! closed; 2 on a refusal (a stop, a refused slab at the depth limit, a
//! failed cover check or closing check, the time limit, a worker's panic, a
//! transcript that could not be written); 3 for a partial run; 1 on a usage
//! error.

use std::collections::BTreeMap;
use std::io::Write;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::process::exit;
use std::time::{Duration, Instant};
use zones::check::{check_boxes, check_tree, BoxReport, QBox, TreeReport, Q};
use zones::cover;
use zones::domain::{self, CERTS, RADIAL};
use zones::num::*;
use zones::prove;
use zones::radial;
use zones::result::{self, Closed, Outcome, Status};

fn usage() -> ! {
    eprintln!(
        "usage: zones (all|radial|six|seven|nine|high) [--prec BITS] [--threads N] [--depth D] [--time-limit S]\n             \
         [--leaves-dir DIR] [--cells A:B] [--test-panic-cell I]\n       \
         zones leaf C0N C0D C1N C1D K0 K1 WLN WLD WHN WHD (fwd|rev) [--prec BITS]"
    );
    exit(1)
}

struct Opts {
    prec: u32,
    threads: usize,
    depth: u32,
    time_limit_ms: u64,
    leaves_dir: Option<String>,
    cells: Option<(usize, usize)>,
    test_panic_cell: Option<i64>,
    rest: Vec<String>,
}

/// "S" or "S.fff" (decimal seconds) as milliseconds, without floating point.
fn parse_ms(s: &str) -> Option<u64> {
    let (a, b) = s.split_once('.').unwrap_or((s, ""));
    if a.is_empty() && b.is_empty() {
        return None;
    }
    if !a.bytes().all(|c| c.is_ascii_digit()) || !b.bytes().all(|c| c.is_ascii_digit()) {
        return None;
    }
    let secs: u64 = if a.is_empty() { 0 } else { a.parse().ok()? };
    let mut frac = b.to_string();
    frac.truncate(3);
    while frac.len() < 3 {
        frac.push('0');
    }
    let ms: u64 = frac.parse().ok()?;
    secs.checked_mul(1000)?.checked_add(ms)
}

fn parse_opts(args: &[String]) -> Opts {
    let mut o = Opts {
        prec: 96,
        threads: 6,
        depth: domain::DEPTH_LIMIT,
        time_limit_ms: 3_600_000,
        leaves_dir: None,
        cells: None,
        test_panic_cell: None,
        rest: vec![],
    };
    let mut i = 0;
    while i < args.len() {
        let a = &args[i];
        let val = |i: usize| -> String { args.get(i + 1).cloned().unwrap_or_else(|| usage()) };
        match a.as_str() {
            "--prec" => {
                o.prec = val(i).parse().unwrap_or_else(|_| usage());
                i += 2;
            }
            "--threads" => {
                o.threads = val(i).parse().unwrap_or_else(|_| usage());
                i += 2;
            }
            "--depth" => {
                o.depth = val(i).parse().unwrap_or_else(|_| usage());
                i += 2;
            }
            "--time-limit" => {
                o.time_limit_ms = parse_ms(&val(i)).unwrap_or_else(|| usage());
                i += 2;
            }
            "--leaves-dir" => {
                o.leaves_dir = Some(val(i));
                i += 2;
            }
            "--test-panic-cell" => {
                o.test_panic_cell = Some(val(i).parse().unwrap_or_else(|_| usage()));
                i += 2;
            }
            "--cells" => {
                let v = val(i);
                let mut it = v.split(':');
                let a: usize = it.next().and_then(|x| x.parse().ok()).unwrap_or_else(|| usage());
                let b: usize = it.next().and_then(|x| x.parse().ok()).unwrap_or_else(|| usage());
                o.cells = Some((a, b));
                i += 2;
            }
            _ => {
                o.rest.push(a.clone());
                i += 1;
            }
        }
    }
    if o.prec < 96 {
        eprintln!("refusing --prec {}: the copy states 96 bits for the author's run; use at least 96", o.prec);
        exit(1);
    }
    if o.prec > 4096 {
        eprintln!("--prec above 4096 is not supported");
        exit(1);
    }
    if o.threads == 0 || o.threads > 6 {
        eprintln!("--threads must be 1 to 6");
        exit(1);
    }
    if o.depth > 40 {
        eprintln!("--depth must be at most 40");
        exit(1);
    }
    o
}

/// Write one line to the transcript (stdout) and flush it; false if either
/// failed. Never panics.
fn emit(line: &str) -> bool {
    let out = std::io::stdout();
    let mut out = out.lock();
    writeln!(out, "{}", line).is_ok() && out.flush().is_ok()
}

/// Print the transcript of one certificate and its RESULT line (the last
/// line for that certificate). Returns the status that line states, which is
/// REFUSED also when the transcript or the RESULT line could not be written.
fn run_certificate(name: &str, o: &Opts) -> Status {
    let r = catch_unwind(AssertUnwindSafe(|| match name {
        "radial" => cert_radial(o),
        n => cert_cover(n, o),
    }));
    let mut outcome = match r {
        Ok(Ok(oc)) => oc,
        Ok(Err(reason)) => Outcome::Refused(reason),
        Err(p) => {
            let msg = if let Some(s) = p.downcast_ref::<&str>() {
                s.to_string()
            } else if let Some(s) = p.downcast_ref::<String>() {
                s.clone()
            } else {
                "no message".to_string()
            };
            let _ = emit(&format!("NOT CERTIFIED: the program panicked: {}", msg));
            Outcome::Refused(format!("the program panicked: {}", msg))
        }
    };
    // a transcript that could not be written (a panic of println above is
    // already a refusal) refuses the certificate
    if let Err(e) = std::io::stdout().flush() {
        outcome = Outcome::Refused(format!("the transcript could not be written: {}", e));
    }
    let line = result::line(name, o.prec, &outcome);
    if !emit(&line) {
        eprintln!("NOT CERTIFIED: the RESULT line of {} could not be written", name);
        return Status::Refused;
    }
    outcome.status()
}

fn deadline(o: &Opts) -> Instant {
    Instant::now() + Duration::from_millis(o.time_limit_ms)
}

fn time_limit_text(o: &Opts) -> String {
    format!("{}.{:03}", o.time_limit_ms / 1000, o.time_limit_ms % 1000)
}

fn not_certified(e: &str, t0: Instant) -> String {
    println!("NOT CERTIFIED: {}", e);
    println!("seconds {:.2}", t0.elapsed().as_secs_f64());
    eprintln!("NOT CERTIFIED: {}", e);
    e.to_string()
}

fn write_leaves(o: &Opts, name: &str, header: &[String], lines: &[String]) -> Result<(), String> {
    if let Some(dir) = &o.leaves_dir {
        let path = std::path::Path::new(dir).join(format!("leaves-{}.txt", name));
        let mut s = String::new();
        for h in header {
            s.push_str(h);
            s.push('\n');
        }
        for l in lines {
            s.push_str(l);
            s.push('\n');
        }
        std::fs::write(&path, s).map_err(|e| format!("cannot write the leaf list {}: {}", path.display(), e))?;
        println!("leaf list written to {}", path.display());
    }
    Ok(())
}

fn print_box_report(r: &BoxReport, what: &str) {
    println!(
        "  (1) {} accepted cells, each inside the domain; pairwise interior-disjoint ({} pairs with overlapping first \
         coordinates compared);",
        r.boxes, r.pairs_compared
    );
    println!("      sum of their measures {} = measure of the domain {} ({})", r.measure_sum, r.domain_measure, what);
}

fn print_tree_report(t: &TreeReport, first: &str, second: &str, third: &str) {
    let (mn, mx) = (
        t.second_per_first.iter().min().cloned().unwrap_or(0),
        t.second_per_first.iter().max().cloned().unwrap_or(0),
    );
    println!("  (2) {} {} tile the range; in each of the {} (orientation, cell) pairs the {} tile the range", t.first, first, t.pairs, second);
    println!("      ({} to {} per pair); in each of the {} groups the {} tile [0,1]", mn, mx, t.groups, third);
}

/// A rational below 1 with at most two decimals, as ".dd" (11/25 = .44).
fn two_decimals(r: (i64, i64)) -> String {
    if r.1 > 0 && 0 <= r.0 && r.0 < r.1 && (100 * r.0) % r.1 == 0 {
        format!(".{:02}", 100 * r.0 / r.1)
    } else {
        format!("{}/{}", r.0, r.1)
    }
}

fn cert_radial(o: &Opts) -> Result<Outcome, String> {
    let t0 = Instant::now();
    let dl = deadline(o);
    let cx = Ctx { prec: o.prec };
    println!("zones radial -- radial base of the large sections (copy step G.17, (G.17.1))");
    println!("statement: b_rad < r_rad on every closed cell of c x omega x w, c in the band in eighths,");
    println!("           omega in [1/4,1] in 128ths, w in [0, W_zone(129,c_b)] = [0, 2 asinh sqrt(c_b/129)]");
    println!("           by closed bisection of w, refusal (stop) at w-width not above 1/10000");
    println!("precision {} bits (ivl over MPFR {}), outward rounding", o.prec, ivl::mpfr_version());
    println!("time limit {} s for this certificate (refusal when reached)", time_limit_text(o));
    // the r_rad of the high charge (prove.rs) is the one this certificate certifies
    domain::check_rrad_rule().map_err(|e| not_certified(&format!("closing check failed: {}", e), t0))?;
    let mut lines = vec![];
    let mut counted = 0u64;
    let mut counted_depth = 0u32;
    // the records the cover checks verified, one list per band
    let mut checked: Vec<Vec<(i64, i64, i64, u32)>> = vec![];
    let mut margins: Vec<String> = vec![];
    let mut leaf_lines = vec![];
    for band in &RADIAL.bands {
        let (clo, chi, r) = (band.clo, band.chi, band.r_rad);
        let b = match radial::band(clo, chi, r, cx, Some(dl)) {
            Ok(b) => b,
            Err(e) => return Err(not_certified(&e, t0)),
        };
        if (b.clo, b.chi, b.threshold.q) != (band.clo, band.chi, band.r_rad) {
            return Err(not_certified(
                &format!(
                    "closing check failed: the band run is [{},{}] with r_rad {}/{}, the stated band is [{},{}] with r_rad {}/{}",
                    b.clo, b.chi, b.threshold.q.0, b.threshold.q.1, band.clo, band.chi, band.r_rad.0, band.r_rad.1
                ),
                t0,
            ));
        }
        // the interval every bound of the band was compared with is the stated r_rad, endpoint for endpoint
        if !domain::same(&b.threshold.iv, &cx.r(band.r_rad.0, band.r_rad.1)) {
            return Err(not_certified(
                &format!(
                    "closing check failed: the radial band [{},{}] compared its bounds with {}, not with the stated r_rad {}/{}",
                    band.clo,
                    band.chi,
                    iv_str(&b.threshold.iv, 22),
                    band.r_rad.0,
                    band.r_rad.1
                ),
                t0,
            ));
        }
        println!(
            "band [{},{}]: (c,omega) cells {}, accepted w-cells {}, bisections {}, deepest w-cell depth {}",
            b.clo, b.chi, b.co_cells, b.cells, b.bisections, b.max_depth
        );
        println!(
            "  greatest upper endpoint of the bound {}  (threshold r_rad = {}/{} = {})",
            hi_sci(&b.max_upper, 16),
            b.threshold.q.0,
            b.threshold.q.1,
            two_decimals(b.threshold.q)
        );
        println!("  its ball {}", iv_str(&b.max_upper, 16));
        println!("  at {}", b.max_where);
        let lm = lo_sci(&b.least, 22);
        println!("  least margin r_rad - bound over the band (lower endpoint, rounded down) {}", lm);
        // the cover check, in exact rationals, in the coordinates (c, omega, w-hat = w/W_zone(129,c_b)),
        // against the stated band (domain.rs), not against the cells that happened to run
        let dom = band.check_box();
        let boxes: Vec<QBox> = radial::cell_boxes(&b.list);
        println!(
            "  cover check (exact rational arithmetic, coordinates c, omega, w-hat = w/W_zone({},c_b)), domain [{},{}] x [{},{}] x [0,1]:",
            RADIAL.rank, dom.lo[0], dom.hi[0], dom.lo[1], dom.hi[1]
        );
        let br = check_boxes(&dom, &boxes).map_err(|e| not_certified(&format!("cover check failed: {}", e), t0))?;
        print_box_report(&br, &format!("{} x {} x 1", dom.hi[0].sub(dom.lo[0]), dom.hi[1].sub(dom.lo[1])));
        let tr = check_tree(&dom, &boxes).map_err(|e| not_certified(&format!("cover check failed: {}", e), t0))?;
        print_tree_report(&tr, "c-cells", "omega-cells", "w-hat cells");
        println!("  cover check PASSED");
        // the constants the cells were computed with are the stated ones
        domain::check_radial_constants(&b.cos_t, &b.w_tops, band, cx)
            .map_err(|e| not_certified(&format!("closing check failed: {}", e), t0))?;
        println!(
            "  stated constants checked: r_rad {}/{} also in the high charge on every c-cell; cos(4 pi/{}) and W_zone({},c_b) on {} c-cells",
            band.r_rad.0, band.r_rad.1, RADIAL.rank, RADIAL.rank, b.w_tops.len()
        );
        let mut sorted = b.list.clone();
        sorted.sort();
        let text: String = sorted.iter().map(|(ic, io, j, d)| format!("{} {} {} {}\n", ic, io, j, d)).collect();
        println!("  cell-set digest (FNV-1a 64 of the sorted cell list) {:016x}", fnv1a64(text.as_bytes()));
        for (ic, io, j, d) in &sorted {
            leaf_lines.push(format!("{} {} {} {} {}", clo, ic, io, j, d));
        }
        counted += b.cells;
        counted_depth = counted_depth.max(b.max_depth);
        checked.push(b.list.clone());
        margins.push(lm.clone());
        lines.push(format!("radial {} {} {} {}", b.clo, b.chi, b.cells, iv_str(&b.max_upper, 12)));
    }
    // every part of the certificate ran: each stated band once, in order
    if checked.len() != RADIAL.bands.len() || margins.len() != RADIAL.bands.len() {
        return Err(not_certified("closing check failed: not every stated band ran", t0));
    }
    // cells and depth from the lists the cover checks verified
    let cells: u64 = checked.iter().map(|l| l.len() as u64).sum();
    let depth: u32 = checked.iter().flat_map(|l| l.iter().map(|c| c.3)).max().unwrap_or(0);
    if cells != counted || depth != counted_depth {
        return Err(not_certified(
            &format!(
                "closing check failed: the checked lists hold {} cells of depth {}, the counters say {} and {}",
                cells, depth, counted, counted_depth
            ),
            t0,
        ));
    }
    let least = result::least(margins.iter().map(|s| s.as_str()))
        .ok_or_else(|| not_certified("closing check failed: no band margin", t0))?;
    let least_band = &RADIAL.bands[margins.iter().position(|m| *m == least).unwrap_or(0)];
    write_leaves(
        o,
        "radial",
        &["# zones radial: accepted cells: band_lo ic io j d = c in [ic/8,(ic+1)/8], omega in [io/128,(io+1)/128], \
           w in [j/2^d, (j+1)/2^d] W_zone(129,(ic+1)/8)"
            .to_string()],
        &leaf_lines,
    )
    .map_err(|e| not_certified(&e, t0))?;
    println!("seconds {:.2}", t0.elapsed().as_secs_f64());
    for l in lines {
        println!("{}", l);
    }
    Ok(Outcome::Closed(Closed { cells, depth, least: sci_to_plain(&least), domain: domain::radial_text(least_band) }))
}

fn cmd_leaf(o: &Opts) {
    let r = &o.rest;
    if r.len() != 12 {
        usage();
    }
    let p = |i: usize| -> i64 { r[i].parse().unwrap_or_else(|_| usage()) };
    let rev = match r[11].as_str() {
        "fwd" => false,
        "rev" => true,
        _ => usage(),
    };
    let s = prove::Slab {
        c0: (p(1), p(2)),
        c1: (p(3), p(4)),
        k0: p(5),
        k1: p(6),
        wl: (p(7), p(8)),
        wh: (p(9), p(10)),
        rev,
    };
    let cx = Ctx { prec: o.prec };
    let mut sg = prove::StopGates::default();
    let mut tr: prove::Trace = vec![];
    let res = prove::prove(&s, cx, &mut sg, Some(&mut tr));
    println!("slab {:?}, precision {}", s, o.prec);
    for l in prove::trace_lines(&tr) {
        println!("  {}", l);
    }
    match res {
        Err(e) => {
            println!("STOP: {}", e);
            exit(2)
        }
        Ok(prove::Verdict::Refuse(w)) => {
            println!("REFUSED: {}", w);
            exit(2)
        }
        Ok(prove::Verdict::Accept(m, _)) => {
            println!("ACCEPTED: certified lower bound {}  (lower endpoint {})", iv_str(&m, 22), lo_sci(&m, 17));
        }
    }
}

fn cert_cover(name: &str, o: &Opts) -> Result<Outcome, String> {
    // the stated domain (domain.rs): the run, the cover check and the text all come from it
    let z = match domain::zone(name) {
        Some(z) => z,
        None => usage(),
    };
    let spec = z.spec();
    let (figure, author_line) = (z.figure, z.author_line);
    let t0 = Instant::now();
    let cx = Ctx { prec: o.prec };
    let all: Vec<i64> = ((8 * spec.clo)..(8 * spec.chi)).collect();
    let (a, b) = o.cells.unwrap_or((0, all.len()));
    if a >= b || b > all.len() {
        eprintln!("--cells {}:{} outside 0:{}", a, b, all.len());
        exit(1);
    }
    let partial = (a, b) != (0, all.len());
    let cells: Vec<i64> = all[a..b].to_vec();

    println!(
        "zones {} -- signed sections (copy steps G.5 to G.19): lower bound (G.1.1) for M_s certified positive",
        name
    );
    println!(
        "domain: c in [{},{}] in closed eighths; ranks {} <= k <= {} in slabs [k, min({}, ceil(1.08 k))];",
        z.clo, z.chi, z.kmin, z.kmax, z.kmax
    );
    println!(
        "        {}; w-hat = w/W_zone(k0,c1) in [0,1] by closed bisection,",
        if spec.rev_only { "reversed half only" } else { "both halves (forward, reversed)" }
    );
    println!(
        "        refusal at w-hat width 1/{} (depth limit {}; the copy's limit is 1/256)",
        1u64 << o.depth,
        o.depth
    );
    println!(
        "precision {} bits (ivl over MPFR {}), outward rounding; threads {}",
        o.prec,
        ivl::mpfr_version(),
        o.threads
    );
    println!("time limit {} s for this certificate (refusal when reached)", time_limit_text(o));
    if partial {
        println!("PARTIAL RUN: c-cells {}..{} of 0..{} (c in [{}/8,{}/8])", a, b, all.len(), cells[0], cells[cells.len() - 1] + 1);
    }
    if let Some(i) = o.test_panic_cell {
        println!("TEST HOOK: the worker of c-cell index {} will panic", i);
    }

    let cfg = cover::RunCfg {
        depth_limit: o.depth,
        threads: o.threads,
        deadline: Some(deadline(o)),
        panic_cell: o.test_panic_cell,
    };
    let res = cover::run(&spec, cx, &cfg, &cells);
    let secs = t0.elapsed().as_secs_f64();

    // any error? (a cell stopped only because another stopped is reported
    // after the error that stopped it, but it refuses the run as well)
    let mut err: Option<String> = None;
    for c in &res.cells {
        if let Some(e) = &c.error {
            if !e.starts_with("stopped because") {
                err = Some(e.clone());
                break;
            }
        }
    }
    if err.is_none() {
        if let Some(e) = res.cells.iter().find_map(|c| c.error.clone()) {
            err = Some(e);
        }
    }
    if err.is_none() && res.timed_out {
        err = Some(format!(
            "time limit of {} s reached; workers did not return within the grace of {} s",
            time_limit_text(o),
            cover::GRACE.as_secs()
        ));
    }
    if err.is_none() && res.cells.len() != cells.len() {
        err = Some(format!("only {} of {} c-cells finished", res.cells.len(), cells.len()));
    }
    if let Some(e) = err {
        let e = if e.starts_with("time limit reached") {
            format!("time limit of {} s reached", time_limit_text(o))
        } else {
            e
        };
        return Err(not_certified(&e, t0));
    }

    // aggregate
    let mut leaves = 0u64;
    let mut calls = 0u64;
    let mut slabs = 0u64;
    let mut so = 0u64;
    let mut refusals: BTreeMap<String, u64> = BTreeMap::new();
    let mut depth_hist: BTreeMap<u32, u64> = BTreeMap::new();
    let mut max_depth = 0u32;
    let mut min_margin: Option<cover::Ext> = None;
    let mut maxes: BTreeMap<&'static str, cover::Ext> = BTreeMap::new();
    let mut mins: BTreeMap<&'static str, cover::Ext> = BTreeMap::new();
    let mut islack: Option<i64> = None;
    let mut max_oc = 0i64;
    let mut list: Vec<cover::LeafRec> = vec![];
    for c in &res.cells {
        leaves += c.leaves;
        calls += c.calls;
        slabs += c.slabs;
        so += c.slab_orients;
        list.extend(c.list.iter().cloned());
        for (k, v) in &c.refusals {
            *refusals.entry(k.clone()).or_insert(0) += v;
        }
        for (k, v) in &c.depth_hist {
            *depth_hist.entry(*k).or_insert(0) += v;
        }
        max_depth = max_depth.max(c.max_depth);
        if let Some(m) = &c.min_margin {
            let better = match &min_margin {
                None => true,
                Some(e) => cmp_dec(&m.val, &e.val) == std::cmp::Ordering::Less,
            };
            if better {
                min_margin = Some(m.clone());
            }
        }
        for (k, v) in &c.maxes {
            let better = match maxes.get(k) {
                None => true,
                Some(e) => cmp_dec(&v.val, &e.val) == std::cmp::Ordering::Greater,
            };
            if better {
                maxes.insert(k, v.clone());
            }
        }
        for (k, v) in &c.mins {
            let better = match mins.get(k) {
                None => true,
                Some(e) => cmp_dec(&v.val, &e.val) == std::cmp::Ordering::Less,
            };
            if better {
                mins.insert(k, v.clone());
            }
        }
        if let Some(s) = c.islack {
            islack = Some(islack.map_or(s, |x| x.min(s)));
        }
        max_oc = max_oc.max(c.max_ord_cut);
    }
    let mm = match min_margin {
        Some(m) => m,
        None => return Err(not_certified("no leaf", t0)),
    };
    // the least lower endpoint, starting from 1
    let least = if cmp_dec(&mm.val, "1") == std::cmp::Ordering::Less { mm.val.clone() } else { "1".to_string() };

    println!("c-cells {}, rank slabs {} ({} per c-cell), slab-orientations {}", res.cells.len(), slabs, slabs / res.cells.len() as u64, so);
    println!("prove calls {}, refused {}", calls, calls - leaves);
    for (k, v) in &refusals {
        println!("  refusals by reason: {:>6}  {}", v, k);
    }
    print!("leaves {} ; leaves by w-hat depth:", leaves);
    for (d, n) in &depth_hist {
        print!(" d{}:{}", d, n);
    }
    println!(" ; deepest {} (width 1/{})", max_depth, 1u64 << max_depth);
    println!("least certified margin (lower endpoint, rounded down) {}", least);
    println!("  its ball {}", mm.ball);
    println!("  at the leaf {}", mm.place);
    println!("  threshold 0 (accept iff the lower endpoint > 0); the copy's figure {}", figure);
    println!("gate values (extreme over the run, printed outward) next to their thresholds:");
    let gate_max = |k: &str, thr: &str, what: &str| {
        if let Some(e) = maxes.get(k) {
            println!("  max {:<24} {:<28} {}   [{}]  at {}", k, e.val, thr, what, e.place);
        }
    };
    gate_max("X_s", "< 3 (stop)", "every call");
    gate_max("kappa^2/36 (concavity)", "< 1 (stop)", "every call");
    gate_max("kappa^2/36 (norm2)", "< 1 (stop)", "every call");
    gate_max("omega-bar", "< 1 (stop)", "every call");
    if let Some(e) = mins.get("kappa_out") {
        println!("  min {:<24} {:<28} {}   [{}]  at {}", "kappa_out", e.val, "> 0 (stop)", "every call", e.place);
    }
    if let Some(s) = islack {
        println!("  min {:<24} {:<28} {}   [{}]", "floor(3k0/4)-2(2h_max+1)", s, "> 0 (stop)", "every call");
    }
    gate_max("P_s", "< 1 (refuse)", "accepted leaves");
    gate_max("2L/(ord_cut+2)", "< 1 (refuse)", "accepted leaves");
    gate_max("concavity", "< 0 (refuse)", "accepted leaves");
    gate_max("E_run", "<= 1 (early refuse)", "accepted leaves");
    gate_max("E_diff", "(charge)", "accepted leaves");
    gate_max("L_act", "(activity)", "accepted leaves");
    gate_max("s_step", "(charge)", "accepted leaves");
    gate_max("A_ang", "(charge)", "accepted leaves");
    gate_max("outer_s", "(charge)", "accepted leaves");
    gate_max("high", "(charge)", "accepted leaves");
    println!("  max {:<24} {}", "ord_cut", max_oc);
    println!("seconds {:.2}", secs);
    println!("author's transcript line, as the copy prints it:");
    println!("  {}", author_line);

    // ---- the cover check, in exact rational arithmetic, before any closing line ----
    // A whole run is checked against the stated domain (domain.rs), never
    // against the cells that happened to run; a partial run against its part.
    let c_lo = cells[0];
    let c_hi = cells[cells.len() - 1] + 1;
    if !partial && cells != z.cells() {
        return Err(not_certified(
            &format!(
                "closing check failed: the c-cells run are {}..{} ({} cells), the stated domain has {}..{} ({} cells)",
                c_lo,
                c_hi,
                cells.len(),
                domain::C_DEN * z.clo,
                domain::C_DEN * z.chi,
                z.cells().len()
            ),
            t0,
        ));
    }
    let dom = if partial { z.part_box(c_lo, c_hi) } else { z.check_box() };
    let orients = dom.orients.clone();
    let boxes: Vec<QBox> = cover::leaf_boxes(&list);
    println!(
        "cover check (exact rational arithmetic, coordinates c, k, w-hat = w/W_zone(k0,c1)), domain [{},{}] x [{},{}] x [0,1], {}:",
        dom.lo[0],
        dom.hi[0],
        dom.lo[1],
        dom.hi[1],
        if z.rev_only { "reversed half" } else { "forward and reversed halves" }
    );
    let br = check_boxes(&dom, &boxes).map_err(|e| not_certified(&format!("cover check failed: {}", e), t0))?;
    print_box_report(
        &br,
        &format!(
            "{} x {} x 1 x {} orientation{}",
            dom.hi[0].sub(dom.lo[0]),
            dom.hi[1].sub(dom.lo[1]),
            orients.len(),
            if orients.len() == 1 { "" } else { "s" }
        ),
    );
    let tr = check_tree(&dom, &boxes).map_err(|e| not_certified(&format!("cover check failed: {}", e), t0))?;
    print_tree_report(&tr, "c-cells", "rank slabs (from 129 to k_max, shared ends)", "w-hat leaves");
    println!("  cover check PASSED");
    // ---- closing checks: the records against the statement ----
    let closing = |e: String| not_certified(&format!("closing check failed: {}", e), t0);
    // every (orientation, c-cell) holds exactly the copy's rank slabs, from the stated floor to the stated ceiling
    let want_slabs = cover::rank_slabs(z.kmax);
    if want_slabs.first().map(|s| s.0) != Some(z.kmin) || want_slabs.last().map(|s| s.1) != Some(z.kmax) {
        return Err(closing(format!("the rank slabs do not run from {} to {}", z.kmin, z.kmax)));
    }
    let mut slabs_of: BTreeMap<(bool, i64), Vec<(i64, i64)>> = BTreeMap::new();
    for l in &list {
        let v = slabs_of.entry((l.rev, l.i)).or_default();
        if v.last() != Some(&(l.k0, l.k1)) && !v.contains(&(l.k0, l.k1)) {
            v.push((l.k0, l.k1));
        }
    }
    let want_orients: Vec<bool> = orients.iter().map(|&x| x == 1).collect();
    for &rev in &want_orients {
        for &i in &cells {
            let mut got = slabs_of.get(&(rev, i)).cloned().unwrap_or_default();
            got.sort();
            if got != want_slabs {
                return Err(closing(format!(
                    "the {} half of c-cell {}/8 holds the rank slabs {:?}, not the {} slabs from {} to {}",
                    if rev { "reversed" } else { "forward" },
                    i,
                    got,
                    want_slabs.len(),
                    z.kmin,
                    z.kmax
                )));
            }
        }
    }
    if slabs_of.len() != want_orients.len() * cells.len() {
        return Err(closing(format!("{} (half, c-cell) groups hold leaves, {} were stated", slabs_of.len(), want_orients.len() * cells.len())));
    }
    // the r_rad of the high charge is the one the radial certificate certifies
    domain::check_rrad_rule().map_err(closing)?;
    // cells, depth and least from the list the cover check verified
    let rec_cells = list.len() as u64;
    let rec_depth = list.iter().map(|l| l.d).max().unwrap_or(0);
    let rec_least = result::least(list.iter().map(|l| l.lo22.as_str())).ok_or_else(|| closing("no leaf".into()))?;
    if rec_cells != leaves || rec_depth != max_depth || cmp_dec(&rec_least, &mm.val) != std::cmp::Ordering::Equal {
        return Err(closing(format!(
            "the checked list gives cells {}, depth {}, least {}; the counters say {}, {}, {}",
            rec_cells, rec_depth, rec_least, leaves, max_depth, mm.val
        )));
    }
    println!(
        "closing checks PASSED: the {} c-cells, halves and rank slabs [{}..{}] ({} per half and c-cell); r_rad of the high charge as \
         certified by radial; cells {}, depth {} and least from the checked list",
        if partial { "run" } else { "stated" },
        z.kmin,
        z.kmax,
        want_slabs.len(),
        rec_cells,
        rec_depth
    );
    let (dig_shape, dig_values, values) = cover::leaf_digests(&mut list);
    println!(
        "leaf-set digest {:016x}, leaf-values digest {:016x} (FNV-1a 64 of the sorted leaf list without and with the lower endpoints)",
        dig_shape, dig_values
    );
    let leaf_lines: Vec<String> = values.lines().map(|s| s.to_string()).collect();
    write_leaves(
        o,
        name,
        &[format!(
            "# zones {}: accepted leaves: rev i k0 k1 j d lower = orientation (1 reversed), c in [i/8,(i+1)/8], \
             k in [k0,k1], w-hat in [j/2^d,(j+1)/2^d], certified lower endpoint (rounded down)",
            name
        )],
        &leaf_lines,
    )
    .map_err(|e| not_certified(&e, t0))?;

    if partial {
        println!("PARTIAL RUN: no closing line (the cover of the whole domain was not run)");
        return Ok(Outcome::Partial(format!(
            "c-cells {}..{} of 0..{} only (c in [{},{}]); their cover passed its checks, but the certificate is not closed",
            a,
            b,
            all.len(),
            Q::new(c_lo as i128, 8),
            Q::new(c_hi as i128, 8)
        )));
    }
    println!(
        "signed boxes {} {} {} {} reverse only {} leaves {} minimum {}",
        z.clo,
        z.chi,
        z.kmin,
        z.kmax,
        if z.rev_only { "True" } else { "False" },
        rec_cells,
        mm.ball
    );
    Ok(Outcome::Closed(Closed { cells: rec_cells, depth: rec_depth, least: sci_to_plain(&rec_least), domain: z.text() }))
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.is_empty() {
        usage();
    }
    let o = parse_opts(&args[1..]);
    match args[0].as_str() {
        "all" => {
            if o.cells.is_some() {
                eprintln!("--cells is not allowed with all");
                exit(1);
            }
            let mut statuses: Vec<Status> = vec![];
            for (k, name) in CERTS.iter().enumerate() {
                if k > 0 && !emit("") {
                    statuses.push(Status::Refused);
                }
                statuses.push(run_certificate(name, &o));
            }
            let closed = statuses.iter().filter(|s| **s == Status::Closed).count();
            eprintln!("zones all: {} of {} certificates closed", closed, CERTS.len());
            exit(result::exit_code(&statuses));
        }
        "radial" => exit(result::exit_code(&[run_certificate("radial", &o)])),
        "leaf" => {
            let mut o2 = o;
            o2.rest.insert(0, "leaf".into());
            cmd_leaf(&o2)
        }
        n @ ("six" | "seven" | "nine" | "high") => exit(result::exit_code(&[run_certificate(n, &o)])),
        _ => usage(),
    }
}
