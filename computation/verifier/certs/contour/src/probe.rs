//! `contour probe`: reads one request per line on stdin and prints one
//! answer line. It is used only by the Python generators in tests/gen/ to
//! read this program's present values, which the stored-reference tests
//! then compare with. It certifies nothing.
//!
//!   cell KFL CLO CHI R1 R2 T1 T2       every charge of the cell, key=value
//!   at KFL CLO CHI R1 R2 T1 T2 LGT     the residual enclosure of I.4 at LGT
//!
//! Numbers are printed as intervals with 45 significant digits, outward.

use crate::cert::{accepts, cert, Ctx, Sad, I};
use crate::cover::{cell_in, Task};
use crate::q::Q;

fn p(x: &I) -> String {
    x.to_decimal_string(45)
}

fn task(w: &[&str]) -> Option<(i64, Task)> {
    let kfl: i64 = w.first()?.parse().ok()?;
    let g = |k: usize| Q::parse(w.get(k)?);
    Some((kfl, Task { clo: g(1)?, chi: g(2)?, r1: g(3)?, r2: g(4)?, t1: g(5)?, t2: g(6)?, depth: 0, rc: 0 }))
}

pub fn probe_line(cx: &Ctx, line: &str) -> String {
    let w: Vec<&str> = line.split_whitespace().collect();
    if w.is_empty() {
        return String::new();
    }
    match w[0] {
        "cell" => {
            let (kfl, t) = match task(&w[1..]) {
                Some(x) => x,
                None => return "BAD REQUEST".to_string(),
            };
            let ci = cell_in(cx, kfl, &t);
            match cert(cx, &ci) {
                Err(r) => format!("REFUSED {}", r.kind),
                Ok(o) => {
                    let mut v = vec![
                        format!("accepted={}", accepts(&o, &cx.zero)),
                        format!("nlo={}", p(&ci.nlo)),
                        format!("nhi={}", p(&ci.nhi)),
                        format!("lgtp={}", o.lgt.0),
                        format!("lgtm={}", o.lgt.1),
                        format!("nbands={}", o.nbands),
                        format!("wins={},{},{}", o.wins[0], o.wins[1], o.wins[2]),
                    ];
                    for (k, x) in [
                        ("margin", &o.margin),
                        ("upper", &o.upper),
                        ("near", &o.near),
                        ("loss", &o.loss),
                        ("tail0", &o.tail0),
                        ("middle", &o.middle),
                        ("last", &o.last),
                        ("trunc", &o.trunc),
                        ("outer", &o.outer),
                        ("peak", &o.peak),
                        ("vlo", &o.gates.vlo),
                        ("vhi", &o.vhi),
                        ("sigma", &o.sigma),
                        ("xmax", &o.xmax),
                        ("f4", &o.f4),
                        ("msc", &o.msc),
                        ("ya", &o.ya),
                        ("yf", &o.yf),
                        ("m0", &o.m0),
                        ("eta", &o.eta),
                        ("kang", &o.kang),
                        ("wbox1", &o.wbox1),
                        ("bloc", &o.bloc),
                        ("nbox", &o.gates.nbox),
                        ("gloc", &o.gates.gloc),
                        ("glg", &o.gates.glg),
                        ("rate4", &o.rate4),
                    ] {
                        v.push(format!("{}={}", k, p(x)));
                    }
                    v.join(" ")
                }
            }
        }
        "at" => {
            let (kfl, t) = match task(&w[1..]) {
                Some(x) => x,
                None => return "BAD REQUEST".to_string(),
            };
            let lgt = match w.get(8).and_then(|s| Q::parse(s)) {
                Some(l) => l,
                None => return "BAD REQUEST".to_string(),
            };
            let ci = cell_in(cx, kfl, &t);
            let c = cx.qq(&t.clo).hull(&cx.qq(&t.chi));
            let nn = ci.nlo.hull(&ci.nhi);
            let tt = cx.qq(&t.t1).hull(&cx.qq(&t.t2));
            let rho = &cx.one / &c;
            let alpha = &cx.half - &rho;
            let sad = Sad::new(cx, &rho, &alpha, &tt, &nn, false);
            match sad.at(&lgt) {
                Ok((lo, up, _)) => format!("{} {}", p(&lo), p(&up)),
                Err(r) => format!("REFUSED {}", r.kind),
            }
        }
        _ => "UNKNOWN REQUEST".to_string(),
    }
}
