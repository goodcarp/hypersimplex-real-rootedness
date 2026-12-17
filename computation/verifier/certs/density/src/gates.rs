//! Gate bookkeeping: every certified inequality goes through `Log::lt` or
//! `Log::gt`, which use the layer's DEFINITE comparisons only
//! (`a.lt(b)` iff a.hi < b.lo, `a.gt(b)` iff a.lo > b.hi; both false on
//! UNDEFINED and on overlapping intervals). A gate that is not certified
//! returns a `Refusal`, which `main` prints before exiting nonzero.
//!
//! Every gate record carries a stable key, the value and the threshold as
//! intervals, so that the run can check them against the stored reference
//! values (`refcheck`). `Log::note` records an intermediate quantity under a
//! key for the same check. Nothing here uses f64.

use ivl::Interval;

/// Number of significant digits used when an interval is printed.
pub const DIGITS: usize = 36;

pub fn show(x: &Interval) -> String {
    x.to_decimal_string(DIGITS)
}

/// The lower end of `x`, printed rounded down with `digits` digits (a
/// decimal that is <= every point of `x`).
pub fn lower_text(x: &Interval, digits: usize) -> String {
    x.lower().to_decimal_string(digits).trim_start_matches('[').split(',').next().unwrap_or("").to_string()
}

/// Display only: "mid +/- rad" computed in the interval layer
/// (mid = enclosure of (lo+hi)/2 printed at its lower end, rad = upper end of
/// (hi-lo)/2 plus the width of the mid enclosure). Not used in any gate.
pub fn ball(x: &Interval) -> String {
    if x.is_undefined() {
        return "UNDEFINED".to_string();
    }
    let p = x.prec();
    let mid = x.midpoint();
    let two = Interval::from_i64(2, p);
    let half_width = &(&x.upper() - &x.lower()) / &two;
    let mid_slack = &mid.upper() - &mid.lower();
    let rad = (&half_width + &mid_slack).upper();
    let m = mid.lower().to_decimal_string(32);
    let r = rad.to_decimal_string(3);
    // to_decimal_string gives "[a,b]"; for a point a == b; take the first.
    let first = |s: String| -> String {
        let t = s.trim_start_matches('[').trim_end_matches(']').to_string();
        t.split(',').next().unwrap_or("").to_string()
    };
    let rr = r.trim_start_matches('[').trim_end_matches(']').to_string();
    let rr = rr.split(',').last().unwrap_or("").to_string();
    format!("{} +/- {}", first(m), rr)
}

#[derive(Debug, Clone)]
pub struct Refusal {
    pub certificate: String,
    pub gate: String,
    pub quantity: String,
    pub value: String,
    pub relation: String,
    pub threshold: String,
    pub reason: String,
}

impl Refusal {
    /// A refusal that is not a failed inequality (cover check, reference
    /// check, precision floor, time limit, a panic): `reason` says what.
    pub fn other(certificate: &str, gate: &str, reason: &str) -> Refusal {
        Refusal {
            certificate: certificate.to_string(),
            gate: gate.to_string(),
            quantity: String::new(),
            value: String::new(),
            relation: String::new(),
            threshold: String::new(),
            reason: reason.to_string(),
        }
    }

    /// The refusal in plain words on one line, without double quotes (for
    /// the reason="..." field of the RESULT line).
    pub fn plain(&self) -> String {
        let s = if self.quantity.is_empty() {
            format!("{}: {}", self.gate, self.reason)
        } else {
            format!(
                "gate {}: {} = {} is not certified {} {} ({})",
                self.gate, self.quantity, self.value, self.relation, self.threshold, self.reason
            )
        };
        s.replace('"', "'").replace('\n', " ")
    }
}

/// "(d,n,c)=(900,57600,8)", from the statement of the domain.
fn cell_text() -> String {
    use crate::domain::{C_MIN, D_MIN, N_MIN};
    format!("(d,n,c)=({},{},{})", D_MIN, N_MIN, C_MIN)
}

impl std::fmt::Display for Refusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if self.quantity.is_empty() {
            return write!(
                f,
                "REFUSED: certificate {}, check '{}', cell = the corner {}: {}",
                self.certificate, self.gate, cell_text(), self.reason
            );
        }
        write!(
            f,
            "REFUSED: certificate {}, gate '{}', cell = the corner {}: \
             quantity {} = {} is NOT certified {} {} ({})",
            self.certificate, self.gate, cell_text(), self.quantity, self.value, self.relation, self.threshold, self.reason
        )
    }
}

pub struct GateRecord {
    /// Stable key of this inequality (the same key in tests/ref/corner_refs.txt).
    pub key: String,
    pub gate: String,
    pub quantity: String,
    pub value: Interval,
    pub relation: &'static str,
    /// The threshold as the interval the comparison used.
    pub threshold: Interval,
    pub threshold_text: String,
    /// Certified lower bound for the margin (threshold - value for '<',
    /// value - threshold for '>'), as an interval; its lower end is > 0.
    pub margin: Interval,
    /// True for the domain guards of hcur and jabs (H.1), false for the
    /// copy's own gates.
    pub is_guard: bool,
}

/// An intermediate quantity recorded under a key for the reference check.
pub struct Note {
    pub key: String,
    pub value: Interval,
}

pub struct Log {
    pub certificate: String,
    pub records: Vec<GateRecord>,
    pub notes: Vec<Note>,
    guard_mode: bool,
}

impl Log {
    pub fn new(certificate: &str) -> Log {
        Log { certificate: certificate.to_string(), records: Vec::new(), notes: Vec::new(), guard_mode: false }
    }

    fn refuse(&self, gate: &str, quantity: &str, value: &Interval, rel: &str, thr_text: &str) -> Refusal {
        let reason = if value.is_undefined() {
            "the enclosure is UNDEFINED".to_string()
        } else {
            "the enclosure overlaps or lies on the wrong side of the threshold".to_string()
        };
        Refusal {
            certificate: self.certificate.clone(),
            gate: gate.to_string(),
            quantity: quantity.to_string(),
            value: show(value),
            relation: rel.to_string(),
            threshold: thr_text.to_string(),
            reason,
        }
    }

    /// Record an intermediate quantity under `key` (no inequality).
    pub fn note(&mut self, key: &str, value: &Interval) {
        self.notes.push(Note { key: key.to_string(), value: value.clone() });
    }

    /// Certify value < threshold (every point of `value` below every point of
    /// `threshold`).
    pub fn lt(
        &mut self,
        key: &str,
        gate: &str,
        quantity: &str,
        value: &Interval,
        threshold: &Interval,
        thr_text: &str,
    ) -> Result<(), Refusal> {
        if value.is_finite() && threshold.is_finite() && value.lt(threshold) {
            let margin = threshold - value;
            self.records.push(GateRecord {
                key: key.to_string(),
                gate: gate.to_string(),
                quantity: quantity.to_string(),
                value: value.clone(),
                relation: "<",
                threshold: threshold.clone(),
                threshold_text: thr_text.to_string(),
                margin,
                is_guard: self.guard_mode,
            });
            Ok(())
        } else {
            Err(self.refuse(gate, quantity, value, "<", thr_text))
        }
    }

    /// Certify value > threshold.
    pub fn gt(
        &mut self,
        key: &str,
        gate: &str,
        quantity: &str,
        value: &Interval,
        threshold: &Interval,
        thr_text: &str,
    ) -> Result<(), Refusal> {
        if value.is_finite() && threshold.is_finite() && value.gt(threshold) {
            let margin = value - threshold;
            self.records.push(GateRecord {
                key: key.to_string(),
                gate: gate.to_string(),
                quantity: quantity.to_string(),
                value: value.clone(),
                relation: ">",
                threshold: threshold.clone(),
                threshold_text: thr_text.to_string(),
                margin,
                is_guard: self.guard_mode,
            });
            Ok(())
        } else {
            Err(self.refuse(gate, quantity, value, ">", thr_text))
        }
    }

    /// A domain guard (H.1: hcur needs r^2/36 < 1, jabs needs 0 < r < 2 pi):
    /// certified exactly like a gate, but counted apart.
    pub fn guard_lt(
        &mut self,
        key: &str,
        gate: &str,
        quantity: &str,
        value: &Interval,
        threshold: &Interval,
        thr_text: &str,
    ) -> Result<(), Refusal> {
        self.guard_mode = true;
        let r = self.lt(key, gate, quantity, value, threshold, thr_text);
        self.guard_mode = false;
        r
    }

    pub fn guard_gt(
        &mut self,
        key: &str,
        gate: &str,
        quantity: &str,
        value: &Interval,
        threshold: &Interval,
        thr_text: &str,
    ) -> Result<(), Refusal> {
        self.guard_mode = true;
        let r = self.gt(key, gate, quantity, value, threshold, thr_text);
        self.guard_mode = false;
        r
    }

    pub fn n_gates(&self) -> usize {
        self.records.iter().filter(|r| !r.is_guard).count()
    }

    pub fn n_guards(&self) -> usize {
        self.records.iter().filter(|r| r.is_guard).count()
    }

    /// The gate lines, one per certified inequality.
    pub fn render(&self) -> Vec<String> {
        self.records
            .iter()
            .enumerate()
            .map(|(i, r)| {
                format!(
                    "{} {:>2} '{}': {} = {} {} {}   margin >= {}",
                    if r.is_guard { "guard" } else { "gate " },
                    i + 1,
                    r.gate,
                    r.quantity,
                    show(&r.value),
                    r.relation,
                    r.threshold_text,
                    lower_text(&r.margin, 20)
                )
            })
            .collect()
    }

    /// The gate with the least certified absolute margin (comparison of the
    /// margins' lower ends, done in the layer with definite comparisons; ties
    /// keep the first).
    pub fn least_margin(&self) -> Option<&GateRecord> {
        let mut best: Option<&GateRecord> = None;
        for r in self.records.iter().filter(|r| !r.is_guard) {
            best = match best {
                None => Some(r),
                Some(b) => {
                    if r.margin.lower().lt(&b.margin.lower()) {
                        Some(r)
                    } else {
                        Some(b)
                    }
                }
            };
        }
        best
    }

    /// The copy's gate with the least relative margin, margin/|threshold|
    /// (thresholds here are nonzero except the '> 0' gates, which are
    /// skipped). Computed in the layer; comparison of lower ends.
    pub fn least_relative_margin(&self) -> Option<(&GateRecord, Interval)> {
        let mut best: Option<(&GateRecord, Interval)> = None;
        for r in self.records.iter().filter(|r| !r.is_guard) {
            let t = match Interval::from_decimal(r.threshold_text.trim_start_matches('-'), r.margin.prec()) {
                Ok(t) => t,
                Err(_) => continue, // thresholds such as "1/10", "2 pi", ".008001*57600"
            };
            if !t.excludes_zero() {
                continue;
            }
            let rel = &r.margin / &t;
            best = match best {
                None => Some((r, rel)),
                Some((b, brel)) => {
                    if rel.lower().lt(&brel.lower()) {
                        Some((r, rel))
                    } else {
                        Some((b, brel))
                    }
                }
            };
        }
        best
    }
}
