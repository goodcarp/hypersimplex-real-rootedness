//! The reference check (run inside both certificates, before the closing
//! line). Every quantity that enters a gate at the corner has a reference
//! value of 60 significant digits, computed independently of this program
//! from the copy's formulas by tests/ref/gen_corner_refs.py (mpmath at 120
//! digits; exact rationals where the quantity is rational) and stored, as
//! exact decimal strings, in tests/ref/corner_refs.txt. The table also lists
//! every gate and guard of each certificate in the copy's order, with its
//! relation and threshold.
//!
//! The check, for the log of a certificate:
//!   - the gate and guard records are exactly the table's list for that
//!     certificate: same number, same order, same keys, same relations, same
//!     threshold texts;
//!   - each record's value and each threshold meet their reference;
//!   - the noted intermediate quantities are exactly the table's notes for
//!     that certificate, in order, and each meets its reference.
//!
//! "Meets": the program's enclosure X and the reference bracket R have a
//! common point. For an exact reference ("=" in the table), R is an enclosure
//! of the exact decimal at 512 bits. For a 60-digit reference r ("~"), R is
//! an enclosure at 512 bits of [r - u, r + u], u one unit in the 60th digit;
//! the true value lies in [r - u, r + u] (the generator rounds a 120-digit
//! value to 60 digits). A correct enclosure contains the true value, so it
//! always meets R; this check can only refuse. At 104 and 128 bits the
//! enclosures are about 1e-28 and 1e-35 wide (relative), far wider than u, so
//! "meets R" is "contains r" up to 1e-60; the transcript also counts how many
//! enclosures contain r itself. A slip that moves a quantity by more than the
//! width of its enclosure (about 1e-35 at 128 bits) makes the enclosure miss
//! its reference and the run refuses.

use crate::gates::Log;
use ivl::Interval;

/// The table, compiled into the program.
pub const CORNER_REFS: &str = include_str!("../tests/ref/corner_refs.txt");

/// Precision of the reference brackets.
pub const REF_PREC: u32 = 512;

#[derive(Clone, Debug)]
pub struct RefVal {
    /// The decimal string, without its "=" or "~" mark.
    pub text: String,
    /// True for an exact decimal; false for a 60-digit rounded value.
    pub exact: bool,
}

impl RefVal {
    pub fn parse(s: &str) -> Result<RefVal, String> {
        let s = s.trim();
        if let Some(t) = s.strip_prefix('=') {
            Interval::from_decimal(t, REF_PREC).map_err(|e| format!("bad exact reference {:?}: {}", s, e))?;
            return Ok(RefVal { text: t.to_string(), exact: true });
        }
        if let Some(t) = s.strip_prefix('~') {
            Interval::from_decimal(t, REF_PREC).map_err(|e| format!("bad reference {:?}: {}", s, e))?;
            let v = RefVal { text: t.to_string(), exact: false };
            v.unit_exponent()?;
            return Ok(v);
        }
        Err(format!("a reference must start with '=' or '~': {:?}", s))
    }

    /// For "~d.ddd...e<E>" with k significant digits, the exponent of one
    /// unit in the last digit: E - (k - 1).
    fn unit_exponent(&self) -> Result<i64, String> {
        let t = self.text.trim_start_matches('-');
        let (mant, exp) = match t.find(|c| c == 'e' || c == 'E') {
            Some(k) => (&t[..k], t[k + 1..].parse::<i64>().map_err(|_| format!("bad exponent in {:?}", self.text))?),
            None => return Err(format!("a rounded reference needs the form d.ddd...e<E>: {:?}", self.text)),
        };
        let digits: Vec<char> = mant.chars().filter(|c| c.is_ascii_digit()).collect();
        if !mant.contains('.') || mant.find('.') != Some(1) || digits.is_empty() || digits[0] == '0' {
            return Err(format!("a rounded reference needs the form d.ddd...e<E>: {:?}", self.text));
        }
        Ok(exp - (digits.len() as i64 - 1))
    }

    /// An enclosure (at REF_PREC bits) of r itself.
    pub fn point(&self) -> Interval {
        Interval::from_decimal(&self.text, REF_PREC).expect("checked in parse")
    }

    /// The reference bracket R: the exact value, or [r - u, r + u].
    pub fn bracket(&self) -> Interval {
        let r = self.point();
        if self.exact {
            return r;
        }
        let k = self.unit_exponent().expect("checked in parse");
        let u = Interval::from_decimal(&format!("1e{}", k), REF_PREC).expect("unit");
        (&r - &u).hull(&(&r + &u))
    }
}

#[derive(Clone, Debug)]
pub struct RefEntry {
    /// "gate", "guard" or "note".
    pub kind: String,
    /// "d5" (the density-5 chain) or "t5" (density-tail-5's own gates).
    pub cert: String,
    pub key: String,
    pub rel: String,
    pub thr_text: String,
    pub thr: Option<RefVal>,
    pub val: RefVal,
}

/// Parse the compiled-in table.
pub fn table() -> Result<Vec<RefEntry>, String> {
    parse_table(CORNER_REFS)
}

pub fn parse_table(text: &str) -> Result<Vec<RefEntry>, String> {
    let mut out = Vec::new();
    for (n, line) in text.lines().enumerate() {
        let line = line.trim_end();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let f: Vec<&str> = line.split('|').collect();
        if f.len() != 7 {
            return Err(format!("corner_refs.txt line {}: {} fields, need 7", n + 1, f.len()));
        }
        let kind = f[0].to_string();
        if kind != "gate" && kind != "guard" && kind != "note" {
            return Err(format!("corner_refs.txt line {}: unknown kind {:?}", n + 1, kind));
        }
        let thr = if kind == "note" {
            None
        } else {
            if f[3] != "<" && f[3] != ">" {
                return Err(format!("corner_refs.txt line {}: relation {:?}", n + 1, f[3]));
            }
            Some(RefVal::parse(f[5]).map_err(|e| format!("corner_refs.txt line {}: {}", n + 1, e))?)
        };
        out.push(RefEntry {
            kind,
            cert: f[1].to_string(),
            key: f[2].to_string(),
            rel: f[3].to_string(),
            thr_text: f[4].to_string(),
            thr,
            val: RefVal::parse(f[6]).map_err(|e| format!("corner_refs.txt line {}: {}", n + 1, e))?,
        });
    }
    Ok(out)
}

/// True iff both are defined and have a common point.
pub fn meets(x: &Interval, r: &Interval) -> bool {
    x.is_finite() && r.is_finite() && !x.lt(r) && !x.gt(r)
}

pub struct RefReport {
    pub records: usize,
    pub notes: usize,
    /// Values and thresholds checked (records * 2 + notes).
    pub checked: usize,
    /// How many of them contain the reference r itself (not only meet R).
    pub literal: usize,
}

impl RefReport {
    pub fn line(&self, what: &str) -> String {
        format!(
            "reference check ({}): {} gate and guard records (keys, order, relations, thresholds) and {} noted \
             quantities match tests/ref/corner_refs.txt; each of the {} values and thresholds meets its stored \
             60-digit reference (generated from the copy's formulas by tests/ref/gen_corner_refs.py), and {} of {} \
             contain the reference value itself: PASSED",
            what, self.records, self.notes, self.checked, self.literal, self.checked
        )
    }
}

/// Check a certificate's log against the table entries of `cert`.
pub fn check_log(log: &Log, cert: &str, tab: &[RefEntry]) -> Result<RefReport, String> {
    let gates: Vec<&RefEntry> = tab.iter().filter(|e| e.cert == cert && e.kind != "note").collect();
    let notes: Vec<&RefEntry> = tab.iter().filter(|e| e.cert == cert && e.kind == "note").collect();
    let mut errs: Vec<String> = Vec::new();
    let mut literal = 0usize;
    if log.records.len() != gates.len() {
        errs.push(format!("{} gate and guard records, the table lists {}", log.records.len(), gates.len()));
    }
    for (k, (r, e)) in log.records.iter().zip(gates.iter()).enumerate() {
        let kind = if r.is_guard { "guard" } else { "gate" };
        if r.key != e.key || kind != e.kind || r.relation != e.rel || r.threshold_text != e.thr_text {
            errs.push(format!(
                "record {}: program has {} {} {} {}, the table has {} {} {} {}",
                k + 1, kind, r.key, r.relation, r.threshold_text, e.kind, e.key, e.rel, e.thr_text
            ));
            continue;
        }
        if !meets(&r.value, &e.val.bracket()) {
            errs.push(format!("{}: value {} misses its reference {}", r.key, r.value.to_decimal_string(30), e.val.text));
        } else if r.value.encloses(&e.val.point()) {
            literal += 1;
        }
        let t = e.thr.as_ref().expect("gate entries have thresholds");
        if !meets(&r.threshold, &t.bracket()) {
            errs.push(format!("{}: threshold {} misses its reference {}", r.key, r.threshold.to_decimal_string(30), t.text));
        } else if r.threshold.encloses(&t.point()) {
            literal += 1;
        }
    }
    if log.notes.len() != notes.len() {
        errs.push(format!("{} noted quantities, the table lists {}", log.notes.len(), notes.len()));
    }
    for (k, (n, e)) in log.notes.iter().zip(notes.iter()).enumerate() {
        if n.key != e.key {
            errs.push(format!("note {}: program has {}, the table has {}", k + 1, n.key, e.key));
            continue;
        }
        if !meets(&n.value, &e.val.bracket()) {
            errs.push(format!("{}: value {} misses its reference {}", n.key, n.value.to_decimal_string(30), e.val.text));
        } else if n.value.encloses(&e.val.point()) {
            literal += 1;
        }
    }
    if !errs.is_empty() {
        let more = if errs.len() > 4 { format!(" (and {} more)", errs.len() - 4) } else { String::new() };
        errs.truncate(4);
        return Err(format!("{}{}", errs.join("; "), more));
    }
    Ok(RefReport {
        records: log.records.len(),
        notes: log.notes.len(),
        checked: 2 * log.records.len() + log.notes.len(),
        literal,
    })
}

/// One line per checked quantity (for the `reference-check` subcommand).
pub fn render_log(log: &Log, cert: &str, tab: &[RefEntry]) -> Vec<String> {
    let gates: Vec<&RefEntry> = tab.iter().filter(|e| e.cert == cert && e.kind != "note").collect();
    let notes: Vec<&RefEntry> = tab.iter().filter(|e| e.cert == cert && e.kind == "note").collect();
    let mut out = Vec::new();
    for (r, e) in log.records.iter().zip(gates.iter()) {
        out.push(format!(
            "{:<6} {:<26} {} {:<14} mine {}  ref {}{}  meets: {}  contains r: {}",
            if r.is_guard { "guard" } else { "gate" },
            r.key,
            r.relation,
            r.threshold_text,
            r.value.to_decimal_string(30),
            if e.val.exact { "=" } else { "~" },
            e.val.text,
            meets(&r.value, &e.val.bracket()),
            r.value.encloses(&e.val.point())
        ));
    }
    for (n, e) in log.notes.iter().zip(notes.iter()) {
        out.push(format!(
            "{:<6} {:<26}   {:<14} mine {}  ref {}{}  meets: {}  contains r: {}",
            "note",
            n.key,
            "",
            n.value.to_decimal_string(30),
            if e.val.exact { "=" } else { "~" },
            e.val.text,
            meets(&n.value, &e.val.bracket()),
            n.value.encloses(&e.val.point())
        ));
    }
    out
}
