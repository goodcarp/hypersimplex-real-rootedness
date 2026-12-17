//! Constructors for exact constants and the five functions of Part H that the
//! layer does not have as single operations: hcur, jabs, maj, G and ent.
//! Each is a finite composition of layer operations, every one of which
//! returns an enclosure of its exact result (ivl contract 1); a composition
//! of enclosing operations encloses the composed function (inclusion
//! isotonicity). No series, no f64. The guards that the copy attaches to
//! hcur and jabs are certified as gates (definite comparisons) before the
//! function value is used.
//!
//! Each of these functions is tested at 200 or more arguments against
//! 60-digit reference values (tests/functions.rs, tests/ref/func_refs.txt).

use crate::gates::{Log, Refusal};
use ivl::Interval as I;

pub struct Ctx {
    pub prec: u32,
}

impl Ctx {
    /// The integer n, rounded outward: exact for |n| < 2^prec. The
    /// certificates run at 104 bits or more, where every integer used here
    /// (at most 1000 * 57600^3 < 2^58) is exact; prec-scan and demo-refusal
    /// also build contexts below 58 bits, where the outward rounding is still
    /// an enclosure.
    pub fn int(&self, n: i64) -> I {
        I::from_i64(n, self.prec)
    }
    /// The rational p/q, outward.
    pub fn rat(&self, p: i64, q: i64) -> I {
        I::from_ratio(p, q, self.prec)
    }
    /// The exact decimal s, outward (".09" contains 9/100 exactly).
    pub fn dec(&self, s: &str) -> I {
        I::from_decimal(s, self.prec).unwrap_or_else(|e| panic!("bad decimal constant {:?}: {}", s, e))
    }
    pub fn pi(&self) -> I {
        I::pi(self.prec)
    }
    /// Euler's number e = exp(1), outward.
    pub fn e(&self) -> I {
        self.int(1).exp()
    }
}

/// hcur(r) = (1 + r^2/36) / (12 (1 - r^2/36)^2), the bound (H.4.1) on |J''| on
/// |zeta| <= r < 6. Guard (H.1): r^2/36 < 1, certified as a gate under the key
/// "<key>.hcur_guard".
pub fn hcur(cx: &Ctx, log: &mut Log, r: &I, key: &str, label: &str) -> Result<I, Refusal> {
    let u = &r.sqr() / &cx.int(36);
    log.guard_lt(&format!("{}.hcur_guard", key), "hcur guard", &format!("r^2/36 at r = {}", label), &u, &cx.int(1), "1")?;
    let one = cx.int(1);
    let num = &one + &u;
    let den = &cx.int(12) * &(&one - &u).sqr();
    Ok(&num / &den)
}

/// jabs(r) = log(r / (2 sin(r/2))). Guard (H.1): 0 < r < 2 pi, certified as
/// gates under the keys "<key>.r>0" and "<key>.r<2pi" (pi is the layer's
/// outward enclosure of pi).
pub fn jabs(cx: &Ctx, log: &mut Log, r: &I, key: &str, label: &str) -> Result<I, Refusal> {
    log.guard_gt(&format!("{}.r>0", key), "jabs guard", &format!("r = {}", label), r, &cx.int(0), "0")?;
    let two_pi = &cx.int(2) * &cx.pi();
    log.guard_lt(&format!("{}.r<2pi", key), "jabs guard", &format!("r = {}", label), r, &two_pi, "2 pi")?;
    let two = cx.int(2);
    let s = (r / &two).sin();
    Ok((r / &(&two * &s)).log())
}

/// maj(r) = r/2 + jabs(r) - J_floor with J_floor = -.068 (H.19); the scripts'
/// p(x) = x/2 + jabs(x) + .068. The value of jabs is noted as "<key>.jabs".
pub fn maj(cx: &Ctx, log: &mut Log, r: &I, key: &str, label: &str) -> Result<I, Refusal> {
    let j = jabs(cx, log, r, key, label)?;
    log.note(&format!("{}.jabs", key), &j);
    Ok(&(&(r / &cx.int(2)) + &j) + &cx.dec(".068"))
}

/// G(v) = log(1 + v^2/1.8)/4 (H.11).
pub fn g_decay(cx: &Ctx, v: &I) -> I {
    let x = &v.sqr() / &cx.dec("1.8");
    &(&cx.int(1) + &x).log() / &cx.int(4)
}

/// ent(rho) = -rho log rho - (1 - rho) log(1 - rho) (H.22). Requires
/// 0 < rho < 1; otherwise a log argument is not positive and the layer
/// returns UNDEFINED, which no gate certifies.
pub fn ent(cx: &Ctx, rho: &I) -> I {
    let one = cx.int(1);
    let q = &one - rho;
    let a = rho * &rho.log();
    let b = &q * &q.log();
    -(&a + &b)
}
