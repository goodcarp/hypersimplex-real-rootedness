//! Printing and recording the gates of one certificate. Every gate line is
//! printed only after the gate is re-checked here with the layer's definite
//! comparison, and its margin (threshold minus value, its lower end printed
//! rounded down) is recorded, so that the RESULT line can report the least
//! certified margin of the whole certificate. A cover contributes its least
//! per-cell margin. The least is the smallest of these lower bounds; it is
//! never rounded up.
//!
//! THE LEAST (one function, `least_of`, used here and by the cover driver):
//! the smallest, compared as exact decimals, of the recorded margin lower
//! bounds, each a positive decimal rounded down; the first one in the given
//! order wins a tie. For a certificate these are every gate's margin
//! (threshold minus value, 12 digits) and every cover's least cell margin
//! (25 digits). They are margins of unlike quantities: the least is a
//! positive lower bound of one of them, not a margin of the statement.

use crate::cover::{dec_less, margin_positive};
use crate::fns::{ivs, lo_str};
use crate::q::Q;
use ivl::Interval;

pub const DIG: usize = 30;

/// THE LEAST of the items (margin, name): the first of the margins that no
/// later one is below, compared as exact decimals (`dec_less`). None for no
/// item.
pub fn least_of<'a, I>(items: I) -> Option<(String, String)>
where
    I: IntoIterator<Item = (&'a str, &'a str)>,
{
    let mut best: Option<(&str, &str)> = None;
    for (m, n) in items {
        let better = match best {
            None => true,
            Some((cur, _)) => dec_less(m, cur),
        };
        if better {
            best = Some((m, n));
        }
    }
    best.map(|(m, n)| (m.to_string(), n.to_string()))
}

pub struct Gates {
    pub prec: u32,
    /// every recorded (name, margin decimal), in the order recorded
    pub records: Vec<(String, String)>,
}

impl Gates {
    pub fn new(prec: u32) -> Gates {
        Gates { prec, records: Vec::new() }
    }

    /// Record a margin lower bound (a decimal). Err unless it is certainly
    /// positive.
    pub fn record(&mut self, name: &str, margin: &str) -> Result<(), String> {
        if !margin_positive(margin) {
            return Err(format!("{}: the margin {} is not certainly positive", name, margin));
        }
        self.records.push((name.to_string(), margin.to_string()));
        Ok(())
    }

    /// The least recorded margin and its name.
    pub fn least(&self) -> Option<(String, String)> {
        least_of(self.records.iter().map(|(n, m)| (m.as_str(), n.as_str())))
    }

    /// value < threshold: re-check, print the gate line, record the margin.
    pub fn lt(&mut self, name: &str, v: &Interval, thr: Q) -> Result<(), String> {
        let t = thr.iv(self.prec);
        if !v.lt(&t) {
            return Err(format!("{} < {} not certified: {}", name, thr, v.to_decimal_string(20)));
        }
        let m = &t - &v.upper();
        let ms = lo_str(&m, 12);
        println!("  {} = {}  < {}   margin >= {}", name, ivs(v, DIG), thr, ms);
        self.record(name, &ms)
    }

    /// value > threshold: re-check, print the gate line, record the margin.
    pub fn gt(&mut self, name: &str, v: &Interval, thr: Q) -> Result<(), String> {
        let t = thr.iv(self.prec);
        if !v.gt(&t) {
            return Err(format!("{} > {} not certified: {}", name, thr, v.to_decimal_string(20)));
        }
        let m = &v.lower() - &t;
        let ms = lo_str(&m, 12);
        println!("  {} = {}  > {}   margin >= {}", name, ivs(v, DIG), thr, ms);
        self.record(name, &ms)
    }

    /// value > 0 for a gate whose line is printed by the caller: re-check
    /// and record only.
    pub fn gt_quiet(&mut self, name: &str, v: &Interval, thr: Q) -> Result<(), String> {
        let t = thr.iv(self.prec);
        if !v.gt(&t) {
            return Err(format!("{} > {} not certified: {}", name, thr, v.to_decimal_string(20)));
        }
        self.record(name, &lo_str(&(&v.lower() - &t), 12))
    }

    /// value < an interval threshold (pi/2), printed by the caller.
    pub fn lt_iv_quiet(&mut self, name: &str, v: &Interval, t: &Interval) -> Result<String, String> {
        if !v.lt(t) {
            return Err(format!("{} not certified: {}", name, v.to_decimal_string(20)));
        }
        let ms = lo_str(&(t - &v.upper()), 12);
        self.record(name, &ms)?;
        Ok(ms)
    }

    /// a < b in exact rationals (printed by the caller).
    pub fn exact_lt(&mut self, name: &str, a: Q, b: Q) -> Result<(), String> {
        if !(a < b) {
            return Err(format!("{}: {} < {} fails", name, a, b));
        }
        let m = b.sub(a).iv(self.prec);
        self.record(name, &lo_str(&m, 12))
    }

    /// A cover's least per-cell margin (already a lower bound).
    pub fn cover(&mut self, name: &str, least: &str) -> Result<(), String> {
        self.record(name, least)
    }

    pub fn least_margin(&self) -> String {
        match self.least() {
            Some((m, _)) => m,
            None => "-".into(),
        }
    }
}
