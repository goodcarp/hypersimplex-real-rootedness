//! The statement of every certificate of the unit, stated once.
//! Every domain constant of the ten prisms (ratio band, rank
//! floor, t-range, orientation, the constant M_P of Table I.1) and the list
//! of floor runs are written here and nowhere else in src/. The cover's
//! input (`cover::prisms()`) is built from this table; at closing
//! (`run::close`) the program checks that the domain its exact cover check
//! verified, the rank floor every cell record carried and the floor every
//! cell record carried are the ones stated here; and the domain text of the
//! RESULT line is formatted from this table and then read back
//! (`check_domain_text`) against the domain the cover check verified.
//!
//! The numbers are those of Table I.1 of the copy (part-I.md) and of
//! `Owner.dom` in lean/Hypersimplex/Ownership.lean (prismLow ... prismForward).
//! tests/results.rs pins each of them from those two sources.

use crate::check::Domain;
use crate::cover::Prism;
use crate::q::Q;

/// Which nodes of the prism's band the t-range stands for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Halves {
    /// t in [-T, T]: both halves of the node set.
    Both,
    /// t in [0, T]: the first half only (Table I.1, "first half only").
    FirstOnly,
}

impl Halves {
    pub fn words(self) -> &'static str {
        match self {
            Halves::Both => "both halves",
            Halves::FirstOnly => "first half only, t >= 0",
        }
    }
}

/// One row of Table I.1, as the copy writes it.
#[derive(Clone, Copy, Debug)]
pub struct Row {
    pub name: &'static str,
    /// ratio band [cl, ch] (decimals as in the copy; read exactly)
    pub cl: &'static str,
    pub ch: &'static str,
    /// rank floor k_fl: every rank k >= k_fl
    pub kfl: i64,
    /// t-range [tlo, thi]
    pub tlo: &'static str,
    pub thi: &'static str,
    pub halves: Halves,
    /// the constant M_P of Table I.1, as written
    pub mp: &'static str,
    /// whether `contour all` runs the floor run (accept only margin > M_P)
    /// of this prism: the prisms whose run under the copy's rule prints a
    /// least lower end below M_P (part-I.md, after Statement I-T)
    pub floor_run: bool,
}

const fn row(
    name: &'static str,
    cl: &'static str,
    ch: &'static str,
    kfl: i64,
    tlo: &'static str,
    thi: &'static str,
    halves: Halves,
    mp: &'static str,
    floor_run: bool,
) -> Row {
    Row { name, cl, ch, kfl, tlo, thi, halves, mp, floor_run }
}

use Halves::{Both, FirstOnly};

/// Table I.1: the ten prisms.
pub const TABLE: [Row; 10] = [
    row("prism-low", "2", "4", 129, "-2.83", "2.83", Both, ".00039966", false),
    row("prism-mid", "4", "5.5", 129, "-2.24", "2.24", Both, ".0096138", true),
    row("prism-six", "5.5", "6", 129, "-2", "2", Both, ".0012838", false),
    row("prism-sixhalf", "6", "6.5", 142, "-2", "2", Both, ".000334722", true),
    row("prism-seven", "6.5", "7", 197, "-2", "2", Both, ".000157264", true),
    row("prism-sevenhalf", "7", "7.5", 276, "-2", "2", Both, ".0000849642", true),
    row("prism-eight", "7.5", "8", 389, "-2", "2", Both, ".0000403667", true),
    row("prism-nine", "8", "9", 788, "-2", "2", Both, ".0000625503", false),
    row("prism-ten", "9", "10", 1636, "-2", "2", Both, ".000108766", true),
    row("prism-forward", "6", "7", 129, "0", "2", FirstOnly, ".00094309", true),
];

/// The r-range of every cover: r = sqrt(k_fl / k) runs over (0, 1] as k runs
/// over k >= k_fl, and the cover covers the closed [0, 1] (I.1 item 2).
pub const R_RANGE: (i128, i128) = (0, 1);

fn q(s: &str) -> Q {
    Q::parse(s).unwrap_or_else(|| panic!("constant {:?} of Table I.1 does not parse", s))
}

pub fn find(name: &str) -> Option<&'static Row> {
    TABLE.iter().find(|r| r.name == name)
}

impl Row {
    pub fn cl_q(&self) -> Q {
        q(self.cl)
    }
    pub fn ch_q(&self) -> Q {
        q(self.ch)
    }
    pub fn tlo_q(&self) -> Q {
        q(self.tlo)
    }
    pub fn thi_q(&self) -> Q {
        q(self.thi)
    }
    pub fn mp_q(&self) -> Q {
        q(self.mp)
    }

    /// The domain [cl, ch] x [0, 1] x [tlo, thi] of the stated prism.
    pub fn domain(&self) -> Domain {
        Domain { cl: self.cl_q(), ch: self.ch_q(), tlo: self.tlo_q(), thi: self.thi_q() }
    }

    /// The cover's input for this prism.
    pub fn prism(&self) -> Prism {
        Prism { name: self.name, cl: self.cl_q(), ch: self.ch_q(), kfl: self.kfl, tlo: self.tlo_q(), thi: self.thi_q(), mp: self.mp }
    }

    /// The statement certified, for a given acceptance floor.
    pub fn statement_words(&self, floor: &Q) -> String {
        if floor.is_zero() {
            "M > 0 at every physical node of the prism".to_string()
        } else if *floor == self.mp_q() {
            format!("M > M_P at every physical node of the prism, with M_P = {} = {} (Table I.1)", self.mp, floor)
        } else {
            format!("M > {} at every physical node of the prism", floor)
        }
    }

    /// The domain text of the RESULT line: every number formatted from this
    /// row. The clause in parentheses after the node set names the copy's
    /// hand argument (I.1, and its Orientation paragraph on a first-half
    /// prism) that the program does not check.
    pub fn domain_text(&self, floor: &Q) -> String {
        let (cl, ch, tlo, thi) = (self.cl_q(), self.ch_q(), self.tlo_q(), self.thi_q());
        let hand = match self.halves {
            Halves::Both => format!(
                "the copy's I.1 maps these nodes into the box (c, r, t) in [{}, {}] x [0, 1] x [{}, {}], r = sqrt({}/k), that the program covers; the program does not check that map",
                cl, ch, tlo, thi, self.kfl
            ),
            Halves::FirstOnly => format!(
                "the copy's I.1 maps these nodes into the box (c, r, t) in [{}, {}] x [0, 1] x [{}, {}], r = sqrt({}/k), that the program covers, and shows that t >= 0 is exactly the first half; the program does not check either",
                cl, ch, tlo, thi, self.kfl
            ),
        };
        format!(
            "ratio band c = n/k in [{}, {}]; every rank k >= {}; scaled radius t = a/sqrt(n) in [{}, {}] ({}); physical nodes (n, k, j) with integers k >= {}, n/k in the band, 1 <= j <= n - ceil(n/k) - 1 and t in the range ({}); statement certified: {}",
            cl,
            ch,
            self.kfl,
            tlo,
            thi,
            self.halves.words(),
            self.kfl,
            hand,
            self.statement_words(floor)
        )
    }
}

/// One certificate of `contour all`.
#[derive(Clone, Debug)]
pub struct Spec {
    pub name: String,
    pub row: &'static Row,
    /// the acceptance floor: 0, or the row's M_P
    pub floor: Q,
}

/// Every certificate of the unit, in the order `contour all` runs them: the
/// ten prisms under the copy's rule, then the floor runs.
pub fn certificates() -> Vec<Spec> {
    let mut v: Vec<Spec> = TABLE.iter().map(|r| Spec { name: r.name.to_string(), row: r, floor: Q::int(0) }).collect();
    for r in TABLE.iter().filter(|r| r.floor_run) {
        v.push(Spec { name: format!("{}-floor", r.name), row: r, floor: r.mp_q() });
    }
    v
}

/// The certificate name of a single run: the prism, `<prism>-floor` for the
/// floor M_P, `<prism>-floor-custom` for any other floor (its domain text
/// states M > that floor).
pub fn certificate_name(row: &Row, floor: &Q) -> String {
    if floor.is_zero() {
        row.name.to_string()
    } else if *floor == row.mp_q() {
        format!("{}-floor", row.name)
    } else {
        format!("{}-floor-custom", row.name)
    }
}

/// A small reader for `check_domain_text`.
struct Cur<'a> {
    s: &'a str,
}

impl<'a> Cur<'a> {
    fn lit(&mut self, p: &str) -> Result<(), String> {
        match self.s.strip_prefix(p) {
            Some(r) => {
                self.s = r;
                Ok(())
            }
            None => Err(format!("expected {:?} at {:?}", p, &self.s[..self.s.len().min(60)])),
        }
    }
    fn until(&mut self, d: &str) -> Result<&'a str, String> {
        match self.s.find(d) {
            Some(i) => {
                let (a, b) = self.s.split_at(i);
                self.s = &b[d.len()..];
                Ok(a)
            }
            None => Err(format!("expected {:?} after {:?}", d, &self.s[..self.s.len().min(60)])),
        }
    }
    fn num(&mut self, d: &str) -> Result<Q, String> {
        let t = self.until(d)?;
        Q::parse(t).ok_or_else(|| format!("{:?} is not a number", t))
    }
}

/// Reads the domain text of a RESULT line back and checks it against the
/// domain that the exact cover check verified, the rank floor that every
/// cell record carried and the floor of the run: the band, the rank floor
/// (twice), the t-range, the orientation words (both halves exactly when
/// t_lo = -t_hi < 0, first half only exactly when t_lo = 0), the box of the
/// parenthesis, and the statement (M > 0 for floor 0; M > M_P with the
/// written M_P equal to the floor; otherwise M > the floor). This reads the
/// text; it does not use the formatting code of `Row::domain_text`.
pub fn check_domain_text(text: &str, dom: &Domain, kfl: i64, floor: &Q) -> Result<(), String> {
    let mut c = Cur { s: text };
    let bad = |what: &str, saw: String, want: String| Err(format!("domain text: {} is {} where the verified cover has {}", what, saw, want));
    c.lit("ratio band c = n/k in [")?;
    let (a, b) = (c.num(", ")?, c.num("]; every rank k >= ")?);
    if (a, b) != (dom.cl, dom.ch) {
        return bad("the ratio band", format!("[{}, {}]", a, b), format!("[{}, {}]", dom.cl, dom.ch));
    }
    let k1 = c.until("; scaled radius t = a/sqrt(n) in [")?;
    if k1 != kfl.to_string() {
        return bad("the rank floor", k1.to_string(), kfl.to_string());
    }
    let (x, y) = (c.num(", ")?, c.num("] (")?);
    if (x, y) != (dom.tlo, dom.thi) {
        return bad("the t-range", format!("[{}, {}]", x, y), format!("[{}, {}]", dom.tlo, dom.thi));
    }
    let halves = c.until("); physical nodes (n, k, j) with integers k >= ")?;
    let want = if dom.tlo.is_zero() && Q::int(0) < dom.thi {
        Halves::FirstOnly.words()
    } else if dom.tlo == dom.thi.neg() && dom.tlo < Q::int(0) {
        Halves::Both.words()
    } else {
        return Err(format!("domain text: the verified t-range [{}, {}] is neither [0, T] nor [-T, T]", dom.tlo, dom.thi));
    };
    if halves != want {
        return bad("the orientation", format!("{:?}", halves), format!("{:?}", want));
    }
    let k2 = c.until(", n/k in the band, 1 <= j <= n - ceil(n/k) - 1 and t in the range (the copy's I.1 maps these nodes into the box (c, r, t) in [")?;
    if k2 != kfl.to_string() {
        return bad("the rank floor of the node set", k2.to_string(), kfl.to_string());
    }
    let (b1, b2) = (c.num(", ")?, c.num("] x [0, 1] x [")?);
    let (b3, b4) = (c.num(", ")?, c.num("], r = sqrt(")?);
    if (b1, b2, b3, b4) != (dom.cl, dom.ch, dom.tlo, dom.thi) {
        return bad("the box", format!("[{}, {}] x [0, 1] x [{}, {}]", b1, b2, b3, b4), format!("[{}, {}] x [0, 1] x [{}, {}]", dom.cl, dom.ch, dom.tlo, dom.thi));
    }
    let k3 = c.until("/k), that the program covers")?;
    if k3 != kfl.to_string() {
        return bad("the rank floor of r", k3.to_string(), kfl.to_string());
    }
    let tail = if want == Halves::FirstOnly.words() {
        ", and shows that t >= 0 is exactly the first half; the program does not check either); statement certified: "
    } else {
        "; the program does not check that map); statement certified: "
    };
    c.lit(tail)?;
    let st = c.s;
    if floor.is_zero() {
        if st != "M > 0 at every physical node of the prism" {
            return Err(format!("domain text: the statement {:?} is not M > 0 for a run with floor 0", st));
        }
    } else if let Some(r) = st.strip_prefix("M > M_P at every physical node of the prism, with M_P = ") {
        let (w, rest) = r.split_once(" = ").ok_or("domain text: M_P without its exact value")?;
        let e = rest.strip_suffix(" (Table I.1)").ok_or("domain text: M_P without (Table I.1)")?;
        if Q::parse(w) != Some(*floor) || Q::parse(e) != Some(*floor) {
            return Err(format!("domain text: the statement names M_P = {} = {}, the run's floor is {}", w, e, floor));
        }
    } else {
        let r = st.strip_prefix("M > ").ok_or_else(|| format!("domain text: statement {:?}", st))?;
        let (v, rest) = r.split_once(' ').ok_or("domain text: statement without its floor")?;
        if Q::parse(v) != Some(*floor) || rest != "at every physical node of the prism" {
            return Err(format!("domain text: the statement {:?} does not state M > {}", st, floor));
        }
    }
    Ok(())
}
