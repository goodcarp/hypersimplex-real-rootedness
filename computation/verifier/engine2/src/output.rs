//! The output file: one CSV row per pair, appended under a lock, one whole
//! line per write, flushed. A rerun skips the pairs already present; a
//! partial last line (from an interrupted write) is cut off first. Every
//! complete line already in the file is checked strictly before anything is
//! written, and a run record FILE.csv.meta says which binary wrote the rows.

use crate::eval::{big_d, PairResult, MAX_PREC_BITS, START_PREC};
use crate::sha256;
use ivl::{Interval, Rnd};
use std::collections::HashSet;
use std::ffi::OsString;
use std::fs::{File, OpenOptions};
use std::io::{Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};
use std::sync::Mutex;

pub const HEADER: &str = "k,n,D,certified,margin_lo,margin_hi,margin_at_j,max_prec_bits,terms,seconds";

/// Significant digits of margin_lo and margin_hi.
pub const MARGIN_DIGITS: usize = 17;

/// Precision used to compare two printed margins exactly enough: 17-digit
/// decimals that differ are separated at this precision.
const CHECK_PREC: u32 = 256;

/// The strip of a run: K0 <= k <= K1 and LO*k <= n < HI*k.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Strip {
    pub k0: u32,
    pub k1: u32,
    pub lo: u32,
    pub hi: u32,
}

impl Strip {
    pub fn contains(&self, k: u32, n: u32) -> bool {
        let (k64, n64) = (u64::from(k), u64::from(n));
        k >= self.k0 && k <= self.k1 && n64 >= u64::from(self.lo) * k64 && n64 < u64::from(self.hi) * k64
    }

    fn text(&self) -> String {
        format!("{},{},{},{}", self.k0, self.k1, self.lo, self.hi)
    }
}

/// The CSV row of a pair, without the newline. margin_lo is printed rounded
/// down and margin_hi rounded up (mpfr_get_str with directed rounding), so
/// the printed numbers are still a lower and an upper bound. A margin that is
/// not known (an UNDEFINED node enclosure) is printed as -inf (margin_lo) or
/// inf (margin_hi); both are still valid bounds, and such a row has
/// certified = 0. This function never panics.
pub fn row(r: &PairResult) -> String {
    let lo = r
        .margin_lo
        .as_ref()
        .and_then(|m| m.endpoints().and_then(|e| e.0.to_sci(MARGIN_DIGITS, Rnd::Down)))
        .unwrap_or_else(|| "-inf".into());
    let hi = r
        .margin_hi
        .as_ref()
        .and_then(|m| m.endpoints().and_then(|e| e.1.to_sci(MARGIN_DIGITS, Rnd::Up)))
        .unwrap_or_else(|| "inf".into());
    // A row is certified only with a finite positive lower margin; the
    // evaluation guarantees this, and it is restated here so that no row
    // can say otherwise.
    let certified = r.certified && r.margin_lo.is_some();
    format!(
        "{},{},{},{},{},{},{},{},{},{:.3}",
        r.k,
        r.n,
        r.d,
        if certified { 1 } else { 0 },
        lo,
        hi,
        r.margin_at_j,
        r.max_prec,
        r.terms,
        r.seconds
    )
}

fn all_digits(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit())
}

fn uint<T: std::str::FromStr>(s: &str, what: &str) -> Result<T, String> {
    if !all_digits(s) {
        return Err(format!("{} is not a plain unsigned integer: {:?}", what, s));
    }
    s.parse::<T>().map_err(|_| format!("{} out of range: {:?}", what, s))
}

/// The decimals this program prints: -?D+(.D+)?(e[+-]?D+)?
fn is_decimal(s: &str) -> bool {
    let s = s.strip_prefix('-').unwrap_or(s);
    let (mant, exp) = match s.split_once('e') {
        Some((m, e)) => (m, Some(e)),
        None => (s, None),
    };
    let mant_ok = match mant.split_once('.') {
        Some((a, b)) => all_digits(a) && all_digits(b),
        None => all_digits(mant),
    };
    let exp_ok = match exp {
        None => true,
        Some(e) => all_digits(e.strip_prefix('-').or_else(|| e.strip_prefix('+')).unwrap_or(e)),
    };
    mant_ok && exp_ok
}

fn margin(s: &str, infinite: &str, what: &str) -> Result<Option<Interval>, String> {
    if s == infinite {
        return Ok(None);
    }
    if !is_decimal(s) {
        return Err(format!("{} is not a decimal number (or {}): {:?}", what, infinite, s));
    }
    match Interval::from_decimal(s, CHECK_PREC) {
        Ok(iv) if iv.is_finite() => Ok(Some(iv)),
        _ => Err(format!("{} cannot be read: {:?}", what, s)),
    }
}

/// Check one complete data line strictly and return its pair. With a strip,
/// the pair must lie in it. Every field must be what this program writes:
/// D = n - ceil(n/k); certified 0 or 1; margins decimals (or -inf / inf);
/// margin_lo <= margin_hi; certified = 1 exactly when margin_lo > 0;
/// 1 <= margin_at_j <= D-1; max_prec_bits one of 128, 256, ..., 4096;
/// terms an integer; seconds a decimal.
pub fn check_row(line: &str, strip: Option<&Strip>) -> Result<(u32, u32), String> {
    let f: Vec<&str> = line.split(',').collect();
    if f.len() != 10 {
        return Err(format!("{} fields, expected 10", f.len()));
    }
    let k: u32 = uint(f[0], "k")?;
    let n: u32 = uint(f[1], "n")?;
    let d: u32 = uint(f[2], "D")?;
    let certified = match f[3] {
        "0" => false,
        "1" => true,
        other => return Err(format!("certified must be 0 or 1, got {:?}", other)),
    };
    let j: u32 = uint(f[6], "margin_at_j")?;
    let prec: u32 = uint(f[7], "max_prec_bits")?;
    let _terms: u64 = uint(f[8], "terms")?;
    match f[9].split_once('.') {
        Some((a, b)) if all_digits(a) && all_digits(b) => {}
        _ => return Err(format!("seconds is not a decimal: {:?}", f[9])),
    }
    if k < 2 || u64::from(n) < 2 * u64::from(k) || n > (1 << 20) {
        return Err(format!("({}, {}) is not a pair with k >= 2 and 2k <= n <= 2^20", k, n));
    }
    if let Some(s) = strip {
        if !s.contains(k, n) {
            return Err(format!("pair ({}, {}) is outside the strip {}", k, n, s.text()));
        }
    }
    let dd = big_d(k, n);
    if d != dd {
        return Err(format!("D = {} but n - ceil(n/k) = {}", d, dd));
    }
    if j < 1 || j + 1 > d {
        return Err(format!("margin_at_j = {} is not a node 1..{}", j, d - 1));
    }
    let mut ok_prec = false;
    let mut p = START_PREC;
    while p <= MAX_PREC_BITS {
        ok_prec |= p == prec;
        p *= 2;
    }
    if !ok_prec {
        return Err(format!("max_prec_bits = {} is not one of {}, ..., {}", prec, START_PREC, MAX_PREC_BITS));
    }
    let lo = margin(f[4], "-inf", "margin_lo")?;
    let hi = margin(f[5], "inf", "margin_hi")?;
    if let (Some(lo), Some(hi)) = (&lo, &hi) {
        if lo.gt(hi) {
            return Err(format!("margin_lo {} > margin_hi {}", f[4], f[5]));
        }
    }
    let lo_positive = match &lo {
        Some(lo) => lo.gt(&Interval::zero(CHECK_PREC)),
        None => false,
    };
    if certified != lo_positive {
        return Err(format!("certified = {} but margin_lo = {}", f[3], f[4]));
    }
    Ok((k, n))
}

/// FILE.csv -> FILE.csv.meta, the run record.
pub fn meta_path(path: &Path) -> PathBuf {
    let mut s: OsString = path.as_os_str().to_owned();
    s.push(".meta");
    PathBuf::from(s)
}

/// One "start" line of the run record.
struct Start {
    strip: String,
    sha256: String,
    mpfr: String,
}

fn parse_meta(text: &str) -> Result<Vec<Start>, String> {
    let mut v = Vec::new();
    for (i, line) in text.lines().enumerate() {
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let mut words = line.split(' ');
        if words.next() != Some("start") {
            return Err(format!("run record line {}: not a start line: {:?}", i + 1, line));
        }
        let (mut strip, mut sha, mut mpfr) = (None, None, None);
        for w in words {
            match w.split_once('=') {
                Some(("strip", x)) => strip = Some(x.to_string()),
                Some(("sha256", x)) => sha = Some(x.to_string()),
                Some(("mpfr", x)) => mpfr = Some(x.to_string()),
                _ => {}
            }
        }
        match (strip, sha, mpfr) {
            (Some(strip), Some(sha256), Some(mpfr)) => v.push(Start { strip, sha256, mpfr }),
            _ => return Err(format!("run record line {}: strip, sha256 or mpfr missing: {:?}", i + 1, line)),
        }
    }
    Ok(v)
}

/// What a run records about itself.
pub struct RunInfo {
    pub strip: Strip,
    pub threads: usize,
    /// Accept rows written by another binary (or rows without a record),
    /// and say so in the record.
    pub allow_new_binary: bool,
    /// SHA-256 of the running binary.
    pub sha256: String,
}

/// The open output file, locked for this process.
pub struct Out {
    file: Mutex<File>,
}

impl Out {
    /// Open (or create) `path`, take an exclusive advisory lock on it (so two
    /// processes cannot append to one file), cut off a partial last line,
    /// check every complete line strictly (`check_row`, against the strip of
    /// the run), check the run record FILE.csv.meta (same strip; same binary
    /// and MPFR as the last start, unless `allow_new_binary`), append this
    /// start to the record, write the header if the file is empty, and return
    /// the set of pairs already present. Any problem is an error and nothing
    /// is written: the program does not guess.
    pub fn open(path: &Path, run: &RunInfo) -> Result<(Out, HashSet<(u32, u32)>), String> {
        let mut f = OpenOptions::new()
            .read(true)
            .append(true)
            .create(true)
            .open(path)
            .map_err(|e| format!("cannot open {}: {}", path.display(), e))?;
        f.try_lock().map_err(|e| format!("cannot lock {} (another engine2 writing it?): {}", path.display(), e))?;
        let mut text = String::new();
        f.seek(SeekFrom::Start(0)).map_err(|e| e.to_string())?;
        f.read_to_string(&mut text).map_err(|e| format!("cannot read {}: {}", path.display(), e))?;
        let mut partial = 0usize;
        if !text.is_empty() && !text.ends_with('\n') {
            let keep = text.rfind('\n').map(|i| i + 1).unwrap_or(0);
            partial = text.len() - keep;
            text.truncate(keep);
        }
        let mut done = HashSet::new();
        for (i, line) in text.lines().enumerate() {
            if i == 0 {
                if line != HEADER {
                    return Err(format!("{} line 1 is not the header {:?}: {:?}", path.display(), HEADER, line));
                }
                continue;
            }
            let pair = check_row(line, Some(&run.strip)).map_err(|e| format!("{} line {}: {}: {:?}", path.display(), i + 1, e, line))?;
            if !done.insert(pair) {
                return Err(format!("{} line {}: pair ({}, {}) appears twice", path.display(), i + 1, pair.0, pair.1));
            }
        }
        // The run record. Checked before anything is written.
        let mp = meta_path(path);
        let mpfr = ivl::mpfr_version();
        let mut note = String::new();
        let mut header = String::new();
        if mp.exists() {
            let mtext = std::fs::read_to_string(&mp).map_err(|e| format!("cannot read {}: {}", mp.display(), e))?;
            let starts = parse_meta(&mtext).map_err(|e| format!("{}: {}", mp.display(), e))?;
            let last = starts.last().ok_or_else(|| format!("{}: no start line", mp.display()))?;
            for s in &starts {
                if s.strip != run.strip.text() {
                    return Err(format!("{} records the strip {}, this run is the strip {}", mp.display(), s.strip, run.strip.text()));
                }
            }
            if last.sha256 != run.sha256 || last.mpfr != mpfr {
                if !run.allow_new_binary {
                    return Err(format!(
                        "{} was last written by the engine2 binary with sha256 {} and MPFR {}; this binary has sha256 {} and MPFR {}. \
                         Rows of two binaries would be mixed. Run the same binary, or pass --allow-new-binary to record the change and go on.",
                        path.display(),
                        last.sha256,
                        last.mpfr,
                        run.sha256,
                        mpfr
                    ));
                }
                note = " override=allow-new-binary".to_string();
            }
        } else {
            if !done.is_empty() {
                if !run.allow_new_binary {
                    return Err(format!(
                        "{} holds {} rows but has no run record {}, so the binary that wrote them is unknown. \
                         Pass --allow-new-binary to accept them and start the record.",
                        path.display(),
                        done.len(),
                        mp.display()
                    ));
                }
                note = " override=allow-new-binary".to_string();
            }
            header = format!(
                "# engine2 run record of {}: one line per start of the program (sha256 of the binary, its version, the MPFR version).\n",
                path.file_name().map(|s| s.to_string_lossy().to_string()).unwrap_or_default()
            );
        }
        if partial > 0 {
            eprintln!("[engine2] {}: discarding a partial last line of {} bytes", path.display(), partial);
            f.set_len(text.len() as u64).map_err(|e| format!("cannot truncate: {}", e))?;
        }
        let unix = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map(|d| d.as_secs()).unwrap_or(0);
        let start_line = format!(
            "{}start unix={} strip={} sha256={} version={} mpfr={} threads={} rows_present={}{}\n",
            header,
            unix,
            run.strip.text(),
            run.sha256,
            env!("CARGO_PKG_VERSION"),
            mpfr,
            run.threads,
            done.len(),
            note
        );
        let mut m = OpenOptions::new().append(true).create(true).open(&mp).map_err(|e| format!("cannot open {}: {}", mp.display(), e))?;
        m.write_all(start_line.as_bytes()).map_err(|e| format!("cannot write {}: {}", mp.display(), e))?;
        m.flush().map_err(|e| format!("cannot write {}: {}", mp.display(), e))?;
        let out = Out { file: Mutex::new(f) };
        if text.is_empty() {
            out.write_line(HEADER)?;
        }
        Ok((out, done))
    }

    /// Append one whole line under the lock, then flush. The file is opened
    /// in append mode, so every write goes to the current end of the file.
    pub fn write_line(&self, line: &str) -> Result<(), String> {
        let mut buf = String::with_capacity(line.len() + 1);
        buf.push_str(line);
        buf.push('\n');
        let mut f = self.file.lock().map_err(|_| "output lock poisoned".to_string())?;
        f.write_all(buf.as_bytes()).map_err(|e| format!("write failed: {}", e))?;
        f.flush().map_err(|e| format!("flush failed: {}", e))?;
        Ok(())
    }
}

/// SHA-256 of the running binary (for `--version` and the run record).
pub fn binary_digest() -> Result<String, String> {
    sha256::current_exe_digest()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::eval::PairResult;

    const GOOD: &[&str] = &[
        "3,11,7,1,3.5139199977014153e-1,3.5139199977014154e-1,1,128,24,0.004",
        "2,4,2,0,-1.3596467994552104e-1231,1.6851960331275847e-1231,1,4096,6,0.019",
        "2,5,2,1,8.5296567773486789e-2,8.5296567773486790e-2,1,128,1,0.000",
        "3,9,6,0,-inf,5.0e-1,2,4096,10,1.000",
        "3,9,6,0,-inf,inf,1,4096,10,1.000",
    ];

    #[test]
    fn good_rows_pass() {
        for l in GOOD {
            assert!(check_row(l, None).is_ok(), "{}: {:?}", l, check_row(l, None));
        }
        let s = Strip { k0: 2, k1: 3, lo: 2, hi: 4 };
        assert!(check_row(GOOD[0], Some(&s)).is_ok());
    }

    #[test]
    fn bad_rows_fail() {
        let s = Strip { k0: 2, k1: 3, lo: 2, hi: 4 };
        let bad = [
            "3,9,abc,def,ghi,jkl,mno,pqr,stu,vwx",                                        // garbage
            "+3,9,6,1,1,1,1,128,1,1.0",                                                  // sign on an integer
            "3,9,6,1,1,1,1,128,1",                                                       // 9 fields
            "3,9,6,1,1,1,1,128,1,1.0,7",                                                 // 11 fields
            "50,7,1,1,2,3,4,128,6,7.0",                                                  // n < 2k
            "9,9999,9998,1,1e-3,1e-3,1,128,1,0.1",                                       // outside the strip
            "3,11,8,1,3.5139199977014153e-1,3.5139199977014154e-1,1,128,24,0.004",       // wrong D
            "3,11,7,1,3.5139199977014153e-1,3.5139199977014154e-1,7,128,24,0.004",       // j = D
            "3,11,7,1,3.5139199977014153e-1,3.5139199977014154e-1,0,128,24,0.004",       // j = 0
            "3,11,7,1,3.5139199977014153e-1,3.5139199977014154e-1,1,8192,24,0.004",      // prec above 4096
            "3,11,7,1,3.5139199977014153e-1,3.5139199977014154e-1,1,192,24,0.004",       // prec not a doubling
            "3,11,7,2,3.5139199977014153e-1,3.5139199977014154e-1,1,128,24,0.004",       // certified 2
            "3,11,7,yes,3.5139199977014153e-1,3.5139199977014154e-1,1,128,24,0.004",     // certified yes
            "3,11,7,0,3.5139199977014153e-1,3.5139199977014154e-1,1,128,24,0.004",       // certified 0 with lo > 0
            "3,11,7,1,-1.0e-3,3.5139199977014154e-1,1,128,24,0.004",                     // certified 1 with lo < 0
            "3,11,7,1,0,3.5139199977014154e-1,1,128,24,0.004",                           // certified 1 with lo = 0
            "3,11,7,1,4.5139199977014153e-1,3.5139199977014154e-1,1,128,24,0.004",       // lo > hi
            "3,11,7,1,nan,3.5139199977014154e-1,1,128,24,0.004",                         // nan
            "3,11,7,1,3.5139199977014153e-1,nan,1,128,24,0.004",                         // nan
            "3,11,7,0,inf,inf,1,128,24,0.004",                                           // lo = +inf
            "3,11,7,0,-inf,-inf,1,128,24,0.004",                                         // hi = -inf
            "3,11,7,1,3.5139199977014153e-1,3.5139199977014154e-1,1,128,-24,0.004",      // negative terms
            "3,11,7,1,3.5139199977014153e-1,3.5139199977014154e-1,1,128,24,abc",         // seconds
            "3,11,7,1, 3.5139199977014153e-1,3.5139199977014154e-1,1,128,24,0.004",      // blank
        ];
        for l in bad {
            assert!(check_row(l, Some(&s)).is_err(), "accepted: {}", l);
        }
    }

    fn result(margin_lo: Option<Interval>, margin_hi: Option<Interval>, certified: bool) -> PairResult {
        PairResult { k: 3, n: 9, d: 6, certified, margin_lo, margin_hi, margin_at_j: 2, max_prec: 4096, terms: 10, seconds: 1.0 }
    }

    #[test]
    fn row_of_undefined_margins() {
        // Regression (S-D5): an unknown margin is printed, never a panic.
        let r = result(None, Some(Interval::from_ratio(1, 2, 128)), false);
        let line = row(&r);
        assert!(line.starts_with("3,9,6,0,-inf,5.0000000000000000e-1,2,4096,10,"), "{}", line);
        assert!(check_row(&line, None).is_ok(), "{}", line);
        let line = row(&result(None, None, false));
        assert!(line.contains(",-inf,inf,"), "{}", line);
        assert!(check_row(&line, None).is_ok(), "{}", line);
        // certified can never be printed without a finite lower margin
        let line = row(&result(None, None, true));
        assert!(line.starts_with("3,9,6,0,"), "{}", line);
    }

    fn tmp(name: &str) -> PathBuf {
        let p = std::env::temp_dir().join(format!("engine2_test_{}_{}", std::process::id(), name));
        let _ = std::fs::remove_file(&p);
        let _ = std::fs::remove_file(meta_path(&p));
        p
    }

    fn run_info(allow: bool, sha: &str) -> RunInfo {
        RunInfo { strip: Strip { k0: 2, k1: 3, lo: 2, hi: 4 }, threads: 1, allow_new_binary: allow, sha256: sha.to_string() }
    }

    #[test]
    fn open_rejects_bad_files() {
        let cases: &[(&str, &str)] = &[
            ("garbage", "k,n,D,certified,margin_lo,margin_hi,margin_at_j,max_prec_bits,terms,seconds\n3,9,abc,def,ghi,jkl,mno,pqr,stu,vwx\n"),
            ("outside", "k,n,D,certified,margin_lo,margin_hi,margin_at_j,max_prec_bits,terms,seconds\n9,99,87,1,1e-3,1e-3,1,128,1,0.1\n"),
            ("plus", "k,n,D,certified,margin_lo,margin_hi,margin_at_j,max_prec_bits,terms,seconds\n+3,9,6,1,1,1,1,128,1,1.0\n"),
            ("dup", "k,n,D,certified,margin_lo,margin_hi,margin_at_j,max_prec_bits,terms,seconds\n3,11,7,1,3.5139199977014153e-1,3.5139199977014154e-1,1,128,24,0.004\n3,11,7,1,3.5139199977014153e-1,3.5139199977014154e-1,1,128,24,0.004\n"),
            ("noheader", "3,11,7,1,3.5139199977014153e-1,3.5139199977014154e-1,1,128,24,0.004\n"),
            ("header_twice", "k,n,D,certified,margin_lo,margin_hi,margin_at_j,max_prec_bits,terms,seconds\nk,n,D,certified,margin_lo,margin_hi,margin_at_j,max_prec_bits,terms,seconds\n"),
        ];
        for (name, text) in cases {
            let p = tmp(name);
            std::fs::write(&p, text).unwrap();
            let r = Out::open(&p, &run_info(true, "aa"));
            assert!(r.is_err(), "{} accepted", name);
            // nothing written: the file is unchanged and no record was started
            assert_eq!(std::fs::read_to_string(&p).unwrap(), *text, "{} changed", name);
            assert!(!meta_path(&p).exists(), "{}: record started", name);
            let _ = std::fs::remove_file(&p);
        }
    }

    #[test]
    fn open_record_and_resume() {
        let p = tmp("record");
        // a fresh file: header and record written
        {
            let (out, done) = Out::open(&p, &run_info(false, "aa")).unwrap();
            assert!(done.is_empty());
            out.write_line(GOOD[0]).unwrap();
            // a partial line, as left by a kill during a write
            out.write_line("3,10,6,1,3.12").unwrap();
        }
        let text = std::fs::read_to_string(&p).unwrap();
        std::fs::write(&p, text.trim_end_matches('\n')).unwrap();
        // the same binary resumes; the partial line is cut off
        {
            let (_out, done) = Out::open(&p, &run_info(false, "aa")).unwrap();
            assert_eq!(done.len(), 1);
            assert!(done.contains(&(3, 11)));
        }
        assert_eq!(std::fs::read_to_string(&p).unwrap(), format!("{}\n{}\n", HEADER, GOOD[0]));
        // another binary is refused without the override, and nothing is recorded
        let before = std::fs::read_to_string(meta_path(&p)).unwrap();
        assert!(Out::open(&p, &run_info(false, "bb")).is_err());
        assert_eq!(std::fs::read_to_string(meta_path(&p)).unwrap(), before);
        // with the override it goes on and says so
        {
            let _ = Out::open(&p, &run_info(true, "bb")).unwrap();
        }
        let meta = std::fs::read_to_string(meta_path(&p)).unwrap();
        assert!(meta.lines().last().unwrap().contains("sha256=bb"));
        assert!(meta.lines().last().unwrap().contains("override=allow-new-binary"));
        // and now "bb" is the binary of record
        assert!(Out::open(&p, &run_info(false, "bb")).is_ok());
        assert!(Out::open(&p, &run_info(false, "aa")).is_err());
        // another strip on the same file is refused even with the override
        let mut other = run_info(true, "bb");
        other.strip = Strip { k0: 2, k1: 4, lo: 2, hi: 4 };
        assert!(Out::open(&p, &other).is_err());
        // rows without a record are refused unless overridden
        std::fs::remove_file(meta_path(&p)).unwrap();
        assert!(Out::open(&p, &run_info(false, "bb")).is_err());
        assert!(Out::open(&p, &run_info(true, "bb")).is_ok());
        let _ = std::fs::remove_file(&p);
        let _ = std::fs::remove_file(meta_path(&p));
    }

    #[test]
    fn second_process_lock() {
        let p = tmp("lock");
        let (_out, _) = Out::open(&p, &run_info(false, "aa")).unwrap();
        // a second open of the same file while the first holds the lock fails
        assert!(Out::open(&p, &run_info(false, "aa")).is_err());
        drop(_out);
        let _ = std::fs::remove_file(&p);
        let _ = std::fs::remove_file(meta_path(&p));
    }
}
