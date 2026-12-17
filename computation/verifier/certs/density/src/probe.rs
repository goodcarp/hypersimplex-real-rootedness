//! probe-directions: a NUMERICAL TEST of the copy's H.24 (the monotone
//! directions that carry each corner check to the whole domain c >= 8,
//! d >= 900). It is NOT a certificate and certifies nothing: it evaluates the
//! node version of each gate quantity, as the H.24 table and the steps it
//! cites define it, in interval arithmetic at a finite grid of (c, d), with
//! n = d c^2, and reports (a) whether the gate's inequality holds at every
//! grid point and (b) whether no grid value is definitely more adverse than
//! the corner value. Only sample points are visited; nothing between them is
//! claimed.

use crate::funcs::{ent, g_decay, hcur, maj, Ctx};
use crate::gates::{show, Log};
use ivl::Interval as I;

pub struct Node {
    pub c: I,
    pub d: I,
    pub n: I,
    pub label: String,
}

/// The node quantities of H.24, in the copy's order. Each returns
/// (value, threshold, '<' or '>').
struct Q {
    name: &'static str,
    rel: &'static str,
    thr: I,
    f: Box<dyn Fn(&Ctx, &Node, &mut Log) -> I>,
}

fn rho_loc(cx: &Ctx, nd: &Node) -> I {
    &(&cx.int(6) * &cx.int(5).sqrt()) / &nd.d.sqrt()
}

fn p_lin(cx: &Ctx, nd: &Node) -> I {
    &cx.dec(".5") + &(&(&cx.int(10) * &cx.dec(".09")) / &nd.d.sqrt())
}

fn e0(cx: &Ctx, nd: &Node) -> I {
    &cx.dec(".09") / &(&cx.int(2) * &nd.d)
}

/// The upper sum of H.16 at a node: (H.16.1) at n (for h < 3), the 72-rule
/// for 3 <= h <= 9, the geometric tail from h = 10, with e0 = H_J/(2d).
/// (1 + x/n)^(-n/2) is evaluated as exp(-(n/2) log1p(x/n)), the same real.
pub fn mass_node(cx: &Ctx, nd: &Node, p: i64, extra: &I, start: i64) -> I {
    let pi = cx.pi();
    let pi2 = pi.sqr();
    let one = cx.int(1);
    let e0 = e0(cx, nd);
    let den = &cx.dec("4.001").sqr() * &nd.n;
    let half_n = &nd.n / &cx.int(2);
    let rate = extra + &e0;
    let mut sum = cx.int(0);
    for h in start..=9 {
        let b = &cx.int(2 * h + 1) * &pi;
        let x = &cx.int(4 * h * (h + 1)) * &pi2;
        let w = if h < 3 {
            (-(&half_n * &(&x / &den).log1p())).exp()
        } else {
            (-(&x / &cx.int(72))).exp()
        };
        sum = &sum + &(&(&b.powi(p) * &w) * &(&rate * &b.sqr()).exp());
    }
    let e_geo = &(&cx.rat(1, 72) - extra) - &e0;
    let ratio = &cx.rat(23, 21).powi(p) * &(-(&(&cx.int(88) * &pi2) * &e_geo)).exp();
    let b10 = &cx.int(21) * &pi;
    let t10 = &b10.powi(p) * &(&(-(&e_geo * &b10.sqr())) + &(&pi2 / &cx.int(72))).exp();
    &sum + &(&t10 / &(&one - &ratio))
}

fn phase(cx: &Ctx, nd: &Node) -> I {
    let pi = cx.pi();
    let hj = cx.dec(".09");
    let corr = &(&(&cx.dec(".5") * &cx.int(8)) * &hj) / &nd.d.sqrt();
    &(&pi * &(&cx.dec(".25") + &corr)) + &(&(&hj * &pi.sqr()) / &nd.d)
}

fn e1(cx: &Ctx, nd: &Node) -> I {
    let pi = cx.pi();
    let two = cx.int(2);
    let e_in = &(&nd.d / &cx.int(10)) - &cx.int(14);
    let x006 = cx.dec(".006");
    let s0 = mass_node(cx, nd, 0, &x006, 0);
    let s1 = mass_node(cx, nd, 1, &x006, 0);
    let q = &cx.int(18) * &cx.dec(".09");
    &two.sqrt() * &(&(&(&(&p_lin(cx, nd) * &s1) * &(&pi / &e_in).sqrt()) / &two) + &(&(&q * &s0) / &(&two * &e_in)))
}

fn margin(cx: &Ctx, nd: &Node) -> I {
    let pi = cx.pi();
    let two = cx.int(2);
    let lmin = (&pi / &(&two * &cx.e())).sqrt();
    let soth = mass_node(cx, nd, 0, &cx.int(0), 1);
    let br = &(&phase(cx, nd).cos() * &(-(&e0(cx, nd) * &pi.sqr())).exp()) - &soth;
    &(&lmin * &br) - &e1(cx, nd)
}

fn e_out(cx: &Ctx, nd: &Node) -> I {
    &(&(&nd.d * &g_decay(cx, &cx.int(2))) / &cx.int(4)) - &cx.int(14)
}

fn e2(cx: &Ctx, nd: &Node) -> I {
    let two = cx.int(2);
    let eo = e_out(cx, nd);
    let x006 = cx.dec(".006");
    let s0 = mass_node(cx, nd, 0, &x006, 0);
    let s1 = mass_node(cx, nd, 1, &x006, 0);
    let q = &cx.int(18) * &cx.dec(".09");
    let br = &(&(&p_lin(cx, nd) * &s1) / &(&(&two * &eo) * &nd.c)) + &(&(&q * &s0) / &(&two * &eo));
    &(&two.sqrt() * &(-(&nd.c.sqr() * &eo)).exp()) * &br
}

fn qs(cx: &Ctx) -> Vec<Q> {
    vec![
        Q { name: "hcur(6 sqrt5/sqrt d)  [density6 7]", rel: "<", thr: cx.dec(".09"),
            f: Box::new(|cx, nd, lg| hcur(cx, lg, &rho_loc(cx, nd), "probe", "probe").unwrap_or_else(|_| I::undefined(cx.prec))) },
        Q { name: "P = .5 + 10 H_J/sqrt d  [density6 9]", rel: "<", thr: cx.dec(".531"),
            f: Box::new(|cx, nd, _| p_lin(cx, nd)) },
        Q { name: "c (3/8 - 4(.512)/sqrt d)^2  [density6 10]", rel: ">", thr: cx.dec(".501"),
            f: Box::new(|cx, nd, _| {
                let k = &cx.rat(3, 8) - &(&(&cx.int(4) * &cx.dec(".512")) / &nd.d.sqrt());
                &nd.c * &k.sqr()
            }) },
        Q { name: "ph(d)  [density6 11, 26]", rel: "<", thr: cx.dec(".82409"),
            f: Box::new(|cx, nd, _| phase(cx, nd)) },
        Q { name: "S_0 bound at (n, d)  [density6 16-22, 26]", rel: "<", thr: cx.dec("1.237768"),
            f: Box::new(|cx, nd, _| mass_node(cx, nd, 0, &cx.dec(".006"), 0)) },
        Q { name: "S_1 bound at (n, d)", rel: "<", thr: cx.dec("5.381968"),
            f: Box::new(|cx, nd, _| mass_node(cx, nd, 1, &cx.dec(".006"), 0)) },
        Q { name: "S_oth bound at (n, d)", rel: "<", thr: cx.dec(".087358"),
            f: Box::new(|cx, nd, _| mass_node(cx, nd, 0, &cx.int(0), 1)) },
        Q { name: "E_1 with rate d/10 - 14  [density6 24-26]", rel: "<", thr: cx.dec(".42875"),
            f: Box::new(|cx, nd, _| e1(cx, nd)) },
        Q { name: "margin (H.18.2) at the node", rel: ">", thr: cx.dec(".02093"),
            f: Box::new(|cx, nd, _| margin(cx, nd)) },
        Q { name: "least band gap at d  [density6 30]", rel: ">", thr: cx.dec(".005"),
            f: Box::new(|cx, nd, lg| {
                let mut least: Option<I> = None;
                for i in 4..=11i64 {
                    let rho = &(&cx.dec("4.001") * &(&cx.int(1) + &cx.rat(i + 1, 2).sqr()).sqrt()) / &nd.d.sqrt();
                    let gap = match maj(cx, lg, &rho, "probe", "probe") {
                        Ok(m) => &g_decay(cx, &cx.rat(i, 2)) - &m,
                        Err(_) => I::undefined(cx.prec),
                    };
                    least = Some(match least { None => gap, Some(l) => l.min(&gap) });
                }
                least.unwrap()
            }) },
        Q { name: "floor 2/sqrt d + 16/(24 d)  [tail 12]", rel: "<", thr: cx.dec(".068"),
            f: Box::new(|cx, nd, _| &(&cx.int(2) / &nd.d.sqrt()) + &(&cx.int(16) / &(&cx.int(24) * &nd.d))) },
        Q { name: "rate_T at (n, d)  [tail 13]", rel: "<", thr: cx.dec("-.19468"),
            f: Box::new(|cx, nd, lg| match maj(cx, lg, &cx.int(1), "probe", "probe") {
                Ok(m) => &m + &(&(&cx.int(1) - &(&cx.int(1) / &nd.n)) * &rho_loc(cx, nd).log()),
                Err(_) => I::undefined(cx.prec),
            }) },
        Q { name: "rate_E at d  [tail 14]", rel: "<", thr: cx.dec("-.10526"),
            f: Box::new(|cx, nd, lg| match maj(cx, lg, &rho_loc(cx, nd), "probe", "probe") {
                Ok(m) => &m + &(&cx.dec("4.001") / &cx.int(6)).log(),
                Err(_) => I::undefined(cx.prec),
            }) },
        Q { name: "rate_F at d (m_fac/c <= 2.51)  [tail 15]", rel: "<", thr: cx.dec("-.1"),
            f: Box::new(|cx, nd, lg| {
                let rho = &(&cx.dec("4.001") * &cx.int(37).sqrt()) / &nd.d.sqrt();
                match maj(cx, lg, &rho, "probe", "probe") {
                    Ok(m) => &m + &(&cx.dec("2.51") / &cx.int(6)).log(),
                    Err(_) => I::undefined(cx.prec),
                }
            }) },
        Q { name: "e^(1+ent(1/c)) (1/c + (1+1/n)/2)  [tail 16-18]", rel: "<", thr: cx.dec("2.51"),
            f: Box::new(|cx, nd, _| {
                let one = cx.int(1);
                let rho = &one / &nd.c;
                &(&one + &ent(cx, &rho)).exp() * &(&rho + &(&(&one + &(&one / &nd.n)) / &cx.int(2)))
            }) },
        Q { name: "rate d G(2)/4 - 14  [tail 21-22]", rel: ">", thr: cx.int(47),
            f: Box::new(|cx, nd, _| e_out(cx, nd)) },
        Q { name: "E_2 at (c, n, d)  [tail 23-24]", rel: "<", thr: cx.dec("1e-75"),
            f: Box::new(|cx, nd, _| e2(cx, nd)) },
        Q { name: "1000 n^3 e^(-.001 n)  [tail 25]", rel: "<", thr: cx.dec(".0001"),
            f: Box::new(|cx, nd, _| &(&cx.int(1000) * &nd.n.powi(3)) * &(-(&cx.dec(".001") * &nd.n)).exp()) },
        Q { name: "M upper at (c, n, d)  [tail 26]", rel: "<", thr: cx.int(6),
            f: Box::new(|cx, nd, _| {
                let pi = cx.pi();
                let soth = mass_node(cx, nd, 0, &cx.int(0), 1);
                let ez = (&e0(cx, nd) * &pi.sqr()).exp();
                &(&(&(&(&pi * &cx.int(2).sqrt()) * &(&ez + &soth)) + &e1(cx, nd)) + &e2(cx, nd)) + &cx.dec(".0001")
            }) },
        Q { name: "qt(c) = log(1+2c^2)/(c-1/2)  [tail 27]", rel: "<", thr: cx.dec(".66"),
            f: Box::new(|cx, nd, _| &(&cx.int(1) + &(&cx.int(2) * &nd.c.sqr())).log() / &(&nd.c - &cx.rat(1, 2))) },
        Q { name: ".34 - 2/(dc) - 4(.512)/sqrt d  [tail 28]", rel: ">", thr: cx.int(0),
            f: Box::new(|cx, nd, _| &(&cx.dec(".34") - &(&cx.int(2) / &(&nd.d * &nd.c))) - &(&(&cx.int(4) * &cx.dec(".512")) / &nd.d.sqrt())) },
        Q { name: "d/90  [tail 29]", rel: ">", thr: cx.dec("1.44"),
            f: Box::new(|cx, nd, _| &nd.d / &cx.int(90)) },
        Q { name: "(1 + 8/(3c))^2  [tail 30]", rel: "<", thr: cx.dec("1.8"),
            f: Box::new(|cx, nd, _| (&cx.int(1) + &(&cx.int(8) / &(&cx.int(3) * &nd.c))).sqr()) },
        Q { name: ".001 n  [tail 30]", rel: ">", thr: cx.int(1),
            f: Box::new(|cx, nd, _| &cx.dec(".001") * &nd.n) },
        Q { name: ".008001 n - pi^2  [tail 31]", rel: ">", thr: cx.int(0),
            f: Box::new(|cx, nd, _| &(&cx.dec(".008001") * &nd.n) - &cx.pi().sqr()) },
        Q { name: "e^(e0 pi^2) + S_oth  [tail 33]", rel: "<", thr: cx.dec("1.1"),
            f: Box::new(|cx, nd, _| &(&e0(cx, nd) * &cx.pi().sqr()).exp() + &mass_node(cx, nd, 0, &cx.int(0), 1)) },
        Q { name: "margin - E_2 - .0001  [tail 34]", rel: ">", thr: cx.dec(".019"),
            f: Box::new(|cx, nd, _| &(&margin(cx, nd) - &e2(cx, nd)) - &cx.dec(".0001")) },
        Q { name: "prefactor/n^2 with c = sqrt(n/d)  [tail 35]", rel: "<", thr: cx.int(3),
            f: Box::new(|cx, nd, _| {
                // The text bounds c <= sqrt(n)/30; at a node c = sqrt(n/d). Use the
                // node's own c: [2c 3n (3 + 1.5 sqrt n) + 10c 3n (1 + 4.001 sqrt(n)/4)]/n^2.
                let sn = nd.n.sqrt();
                let t1 = &(&(&cx.int(2) * &nd.c) * &(&cx.int(3) * &nd.n)) * &(&cx.int(3) + &(&cx.dec("1.5") * &sn));
                let t2 = &(&(&cx.int(10) * &nd.c) * &(&cx.int(3) * &nd.n)) * &(&cx.int(1) + &(&(&cx.dec("4.001") * &sn) / &cx.int(4)));
                &(&t1 + &t2) / &nd.n.sqr()
            }) },
    ]
}

pub fn run(cx: &Ctx) -> Vec<String> {
    let cs: [(i64, i64); 6] = [(8, 1), (81, 10), (9, 1), (12, 1), (22, 1), (50, 1)];
    let ds: [(i64, i64); 5] = [(900, 1), (9001, 10), (1000, 1), (4000, 1), (100000, 1)];
    let mut nodes = Vec::new();
    for (cp, cq) in cs.iter() {
        for (dp, dq) in ds.iter() {
            let c = cx.rat(*cp, *cq);
            let d = cx.rat(*dp, *dq);
            let n = &d * &c.sqr();
            nodes.push(Node { c, d, n, label: format!("c={}/{}, d={}/{}", cp, cq, dp, dq) });
        }
    }
    let mut out = vec![
        "probe-directions: NOT A CERTIFICATE. Numerical test of the monotone directions of H.24.".to_string(),
        format!(
            "grid: c in {{8, 8.1, 9, 12, 22, 50}} x d in {{900, 900.1, 1000, 4000, 100000}}, n = d c^2 ({} nodes); precision {} bits",
            nodes.len(),
            cx.prec
        ),
        "per quantity: value at the corner (c,d) = (8,900); 'holds' = the gate's inequality certified at every grid node;"
            .to_string(),
        "'corner adverse' = no grid value is definitely more adverse than the corner value (definite interval comparisons)."
            .to_string(),
    ];
    let mut all_ok = true;
    for q in qs(cx) {
        let mut lg = Log::new("probe");
        let corner = (q.f)(cx, &nodes[0], &mut lg);
        let mut holds = true;
        let mut corner_adverse = true;
        let mut worst_label = nodes[0].label.clone();
        let mut worst = corner.clone();
        for nd in &nodes {
            let v = (q.f)(cx, nd, &mut lg);
            let ok = if q.rel == "<" { v.lt(&q.thr) } else { v.gt(&q.thr) };
            if !ok {
                holds = false;
            }
            let more_adverse = if q.rel == "<" { v.gt(&corner) } else { v.lt(&corner) };
            if more_adverse {
                corner_adverse = false;
                let worse_than_worst = if q.rel == "<" { v.gt(&worst) } else { v.lt(&worst) };
                if worse_than_worst {
                    worst = v.clone();
                    worst_label = nd.label.clone();
                }
            }
        }
        all_ok &= holds && corner_adverse;
        out.push(format!(
            "{:<52} {} thr | corner {} | holds: {} | corner adverse: {}{}",
            q.name,
            q.rel,
            show(&corner),
            holds,
            corner_adverse,
            if corner_adverse { String::new() } else { format!(" (more adverse at {}: {})", worst_label, show(&worst)) }
        ));
    }
    out.push(format!("all quantities hold on the grid with the corner adverse: {}", all_ok));
    out
}
