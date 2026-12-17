//! copy-values: NOT a certificate. Checks the hand numbers that Part H of the
//! copy prints for this unit (H.4 to H.23) against this program's enclosures.
//! Each printed number carries the copy's own claim:
//!   Up     "rounded up" / an upper bound        -> need mine <= printed
//!   Down   "rounded down" / a lower bound       -> need mine >= printed
//!   Approx a plain value                        -> need |mine - printed| <= one
//!                                                  unit of the printed last digit
//!   Exact  a rational the copy says is exact    -> need mine to contain it
//! Verdicts: OK (certified), TOUCH (undecided at this precision: the
//! enclosure meets the printed value), WRONG (certified false).

use crate::funcs::{ent, g_decay, hcur, jabs, maj, Ctx};
use crate::gates::{show, Log};
use ivl::Interval as I;

#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Up,
    Down,
    Approx,
}

struct Item {
    step: &'static str,
    label: &'static str,
    mine: I,
    printed: &'static str,
    kind: Kind,
}

/// One unit in the last printed place of a decimal string such as ".0849186",
/// "6.1276e-4", "-1.9468" (exponent honoured).
fn ulp_of(s: &str, prec: u32) -> I {
    let t = s.trim_start_matches('-');
    let (mant, exp) = match t.find(|ch| ch == 'e' || ch == 'E') {
        Some(k) => (&t[..k], t[k + 1..].parse::<i64>().unwrap()),
        None => (t, 0i64),
    };
    let frac = match mant.find('.') {
        Some(k) => (mant.len() - k - 1) as i64,
        None => 0,
    };
    I::from_decimal(&format!("1e{}", exp - frac), prec).unwrap()
}

fn verdict(cx: &Ctx, it: &Item) -> (&'static str, String) {
    let p = I::from_decimal(it.printed, cx.prec).unwrap();
    match it.kind {
        Kind::Up => {
            if it.mine.lt(&p) {
                ("OK", String::new())
            } else if it.mine.gt(&p) {
                ("WRONG", "the true value is ABOVE the printed upper value".to_string())
            } else {
                ("TOUCH", "undecided".to_string())
            }
        }
        Kind::Down => {
            if it.mine.gt(&p) {
                ("OK", String::new())
            } else if it.mine.lt(&p) {
                ("WRONG", "the true value is BELOW the printed lower value".to_string())
            } else {
                ("TOUCH", "undecided".to_string())
            }
        }
        Kind::Approx => {
            let u = ulp_of(it.printed, cx.prec);
            let dev = (&it.mine - &p).abs();
            if dev.lt(&u) {
                ("OK", String::new())
            } else if dev.gt(&u) {
                ("WRONG", format!("off by more than one unit of the last printed digit ({})", dev.upper().to_decimal_string(3)))
            } else {
                ("TOUCH", "about one unit of the last digit".to_string())
            }
        }
    }
}

pub fn run(cx: &Ctx) -> Vec<String> {
    let mut lg = Log::new("copy-values");
    let pi = cx.pi();
    let one = cx.int(1);
    let two = cx.int(2);
    let hj = cx.dec(".09");
    let e0 = &hj / &cx.int(1800);
    let rho_loc = &(&cx.int(6) * &cx.int(5).sqrt()) / &cx.int(30);
    let sqrt2 = two.sqrt();
    let mut v: Vec<Item> = Vec::new();
    macro_rules! it {
        ($s:expr, $l:expr, $m:expr, $p:expr, $k:expr) => {
            v.push(Item { step: $s, label: $l, mine: $m, printed: $p, kind: $k })
        };
    }
    use Kind::*;

    // H.4
    let hc = hcur(cx, &mut lg, &rho_loc, "cv.rho_loc", "rho_loc").unwrap();
    it!("H.4", "hcur(6 sqrt5/30) (= 2715/32041)", hc.clone(), ".0847352", Approx);
    let exact = cx.rat(2715, 32041);
    // H.3 (used through H.4's gate): hcur(4/30)
    let hc430 = hcur(cx, &mut lg, &cx.rat(4, 30), "cv.r430", "4/30").unwrap();
    it!("H.3", "hcur(4/30) = 2026*2025/(12*2024^2)", hc430, ".0834569", Approx);
    // H.5
    let qt8 = &cx.int(129).log() / &cx.dec("7.5");
    it!("H.5", "qt(8) = log(129)/7.5", qt8.clone(), ".647975", Approx);
    it!("H.5", "1 - qt(8) (copy: .352025, a lower bound for sigma_test cm)", &one - &qt8, ".352025", Down);
    it!("H.5", "2/(8*900) (copy: .000278, rounded up)", cx.rat(2, 7200), ".000278", Up);
    let res_term = &cx.dec("2.048") / &cx.int(30);
    it!("H.5", "4(.512)/30 (copy: .0682667, rounded up)", res_term.clone(), ".0682667", Up);
    it!("H.5", "chain 1 - qt(8) - 2/7200 - 2.048/30 (copy .283480)", &(&(&one - &qt8) - &cx.rat(2, 7200)) - &res_term, ".283480", Down);
    it!("H.5", "rounded chain .34 - 2/7200 - 2.048/30 (copy .2714555...)", &(&cx.dec(".34") - &cx.rat(2, 7200)) - &res_term, ".2714555", Approx);
    // H.8, H.9
    let lmin = (&pi / &(&two * &cx.e())).sqrt();
    let lmax = &pi * &sqrt2;
    it!("H.8", "L_min = sqrt(pi/(2e)) (copy: rounded down)", lmin.clone(), ".7601734", Down);
    it!("H.8", "pi/(2e)", &pi / &(&two * &cx.e()), ".5778637", Approx);
    it!("H.9", "L_max = pi sqrt2 (copy: rounded up)", lmax.clone(), "4.442883", Up);
    // H.10
    let kappa = &cx.rat(3, 8) - &res_term;
    it!("H.10", "3/8 - 2.048/30 (copy .3067333, lower)", kappa.clone(), ".3067333", Down);
    it!("H.10", "(.3067333)^2 (copy >= .0940853)", cx.dec(".3067333").sqr(), ".0940853", Down);
    it!("H.10", "8 kappa^2 (copy .7526827)", &cx.int(8) * &kappa.sqr(), ".7526827", Approx);
    // H.12
    it!("H.12", "pi^2/.008001 (copy: n >= 1233.55)", &pi.sqr() / &cx.dec(".008001"), "1233.55", Approx);
    // H.14
    let p_lin = &cx.dec(".5") + &(&cx.dec(".9") / &cx.int(30));
    let q_quad = &cx.int(18) * &hj;
    it!("H.14", "Q + P^2/.024 (copy 13.324167)", &q_quad + &(&p_lin.sqr() / &cx.dec(".024")), "13.324167", Up);
    // H.15
    let phase = &(&pi * &cx.dec(".262")) + &(&(&hj * &pi.sqr()) / &cx.int(900));
    it!("H.15", "pi(.25+.012) (copy <= .8230973)", &pi * &cx.dec(".262"), ".8230973", Up);
    it!("H.15", ".09 pi^2/900 (copy <= .0009870)", &(&hj * &pi.sqr()) / &cx.int(900), ".0009870", Up);
    it!("H.15", "ph^up (copy <= .8240843)", phase.clone(), ".8240843", Up);
    // H.16
    let den = &cx.dec("4.001").sqr() * &cx.int(57600);
    let w1 = (&one + &(&(&cx.int(8) * &pi.sqr()) / &den)).powi(-28800);
    let w2 = (&one + &(&(&cx.int(24) * &pi.sqr()) / &den)).powi(-28800);
    let w3 = (-(&(&cx.int(2) * &pi.sqr()) / &cx.int(3))).exp();
    it!("H.16", "8 pi^2/(4.001^2 * 57600) (copy 8.56308...e-5)", &(&cx.int(8) * &pi.sqr()) / &den, "8.56308e-5", Down);
    it!("H.16", "W_1 bound (H.16.1) (copy <= .0849186)", w1, ".0849186", Up);
    it!("H.16", "24 pi^2/(4.001^2 * 57600) (copy 2.56892...e-4)", &(&cx.int(24) * &pi.sqr()) / &den, "2.56892e-4", Down);
    it!("H.16", "W_2 bound (H.16.1) (copy <= 6.1276e-4)", w2, "6.1276e-4", Up);
    it!("H.16", "W_3 bound e^(-2 pi^2/3) (copy <= .0013883)", w3, ".0013883", Up);
    let eg1 = &(&cx.rat(1, 72) - &cx.dec(".006")) - &e0;
    let eg0 = &cx.rat(1, 72) - &e0;
    it!("H.16", "e_geo with extra .006 (copy .0078388...)", eg1.clone(), ".0078388", Down);
    it!("H.16", "e_geo with extra 0 (copy .0138388...)", eg0.clone(), ".0138388", Down);
    let x88 = &cx.int(88) * &pi.sqr();
    it!("H.16", "88 pi^2 e_geo (.006) (copy 6.808272)", &x88 * &eg1, "6.808272", Approx);
    it!("H.16", "88 pi^2 e_geo (0) (copy 12.019423)", &x88 * &eg0, "12.019423", Approx);
    it!("H.16", "ratio p=0 (copy .0011046, rounded up)", (-(&x88 * &eg1)).exp(), ".0011046", Up);
    it!("H.16", "ratio p=1 (copy .0012098, rounded up)", &cx.rat(23, 21) * &(-(&x88 * &eg1)).exp(), ".0012098", Up);
    it!("H.16", "ratio S_oth (copy 6.03e-6, rounded up)", (-(&x88 * &eg0)).exp(), "6.03e-6", Up);
    // Wave sums and the chain, from the certificate's own code.
    let mut dl = Log::new("copy-values/density");
    let db = match crate::density::run(cx, &mut dl) {
        Ok(db) => db,
        Err(r) => return vec![format!("copy-values: the density chain refused, nothing to compare: {}", r)],
    };
    let mut tl = Log::new("copy-values/tail");
    let tb = match crate::tail::run(cx, &mut tl, &db) {
        Ok(tb) => tb,
        Err(r) => return vec![format!("copy-values: the tail chain refused, nothing to compare: {}", r)],
    };
    it!("H.16", "S_0^up (copy 1.23776732655499...)", db.m0.clone(), "1.23776732655499", Down);
    it!("H.16", "S_0^up rounded up to 12 decimals (copy 1.237767326555)", db.m0.clone(), "1.237767326555", Up);
    it!("H.16", "S_1^up (copy 5.38196750537572...)", db.m1.clone(), "5.38196750537572", Down);
    it!("H.16", "S_1^up rounded up to 12 decimals (copy 5.381967505376)", db.m1.clone(), "5.381967505376", Up);
    it!("H.16", "S_oth^up (copy .0873571817398292...)", db.tail.clone(), ".0873571817398292", Down);
    // H.17
    it!("H.17", "sqrt(pi/76)", (&pi / &cx.int(76)).sqrt(), ".2033144", Approx);
    let t1 = &(&(&(&sqrt2 * &p_lin) * &db.m1) * &(&pi / &cx.int(76)).sqrt()) / &two;
    let t2 = &(&(&sqrt2 * &q_quad) * &db.m0) / &cx.int(152);
    it!("H.17", "first term of E_1^up", t1, ".4100814", Approx);
    it!("H.17", "second term of E_1^up", t2, ".0186563", Approx);
    it!("H.17", "E_1^up (copy .428737707769...)", db.err.clone(), ".428737707769", Down);
    it!("H.17", "E_1 with printed S_0, S_1 (copy <= .4287378)",
        &sqrt2 * &(&(&(&(&p_lin * &cx.dec("5.381968")) * &(&pi / &cx.int(76)).sqrt()) / &two) + &(&(&q_quad * &cx.dec("1.237768")) / &cx.int(152))),
        ".4287378", Up);
    let g1 = g_decay(cx, &one);
    it!("H.17", "G(1) = log(14/9)/4 (copy >= .1104581)", g1, ".1104581", Down);
    // H.18
    let g2 = g_decay(cx, &two);
    let e_out = &(&(&cx.int(900) * &g2) / &cx.int(4)) - &cx.int(14);
    it!("H.18", "G(2) = log(29/9)/4 (copy .2925178, rounded down)", g2.clone(), ".2925178", Down);
    it!("H.18", "E_out (copy >= 51.81650)", e_out.clone(), "51.81650", Down);
    it!("H.18", "64 E_out (copy 3316.2565)", &cx.int(64) * &e_out, "3316.2565", Approx);
    let brk = &(&(&p_lin * &db.m1) / &(&(&two * &e_out) * &cx.int(8))) + &(&(&q_quad * &db.m0) / &(&two * &e_out));
    it!("H.18", "bracket of (H.18.1) (copy .0227895, rounded up)", brk, ".0227895", Up);
    let cost = &(&sqrt2 * &(-(&cx.int(64) * &e_out)).exp()) * &(&(&(&p_lin * &db.m1) / &(&(&two * &e_out) * &cx.int(8))) + &(&(&q_quad * &db.m0) / &(&two * &e_out)));
    it!("H.18", "E_2^up (copy 1.89e-1442)", cost.clone(), "1.89e-1442", Approx);
    let cph = db.phase.cos();
    let ez_m = (-(&e0 * &pi.sqr())).exp();
    it!("H.18", "cos(ph^up)", cph.clone(), ".6792293537", Approx);
    it!("H.18", "e^(-e0 pi^2)", ez_m.clone(), ".9995066415", Approx);
    it!("H.18", "cos(ph^up) e^(-e0 pi^2)", &cph * &ez_m, ".6788942501", Approx);
    let brk2 = &(&cph * &ez_m) - &db.tail;
    it!("H.18", "bracket of (H.18.2)", brk2.clone(), ".5915370684", Approx);
    it!("H.18", "L_min", lmin.clone(), ".7601734505", Approx);
    it!("H.18", "L_min * bracket", &lmin * &brk2, ".4496707744", Approx);
    it!("H.18", "margin (copy .0209330666)", db.margin.clone(), ".0209330666", Approx);
    let cph_r = cx.dec(".82409").cos();
    it!("H.18", "cos(.82409)", cph_r.clone(), ".6792251231", Approx);
    let rchain = &(&lmin * &(&(&cph_r * &ez_m) - &cx.dec(".087358"))) - &cx.dec(".42875");
    it!("H.18", "rounded chain (copy .0209169379)", rchain, ".0209169379", Approx);
    let ez_p = (&e0 * &pi.sqr()).exp();
    it!("H.18", "e^(e0 pi^2)", ez_p.clone(), "1.0004936020", Approx);
    it!("H.18", "e^(e0 pi^2) + S_oth^up", &ez_p + &db.tail, "1.0878507837", Approx);
    it!("H.18", "L_max", lmax.clone(), "4.4428829382", Approx);
    it!("H.18", "L_max (e^(e0 pi^2) + S_oth^up)", &lmax * &(&ez_p + &db.tail), "4.8331936864", Approx);
    let mu0 = &(&lmax * &(&ez_p + &db.tail)) + &db.err;
    it!("H.18", "L_max(...) + E_1^up (copy 5.2619313942, rounded up)", mu0.clone(), "5.2619313942", Up);
    it!("H.18", "... + .0001 (copy 5.2620313942)", &mu0 + &cx.dec(".0001"), "5.2620313942", Up);
    // The two final bounds of the tail certificate itself (H.1, H.18, H.23:
    // "M > .0208330 and M < 5.262032"). The final lower
    // bound was in no comparison; it is checked here both as a value (to the
    // last printed digit) and in its printed direction.
    it!("H.23", "final lower bound margin - E_2 - .0001 (copy: M > .0208330)", tb.lower_final.clone(), ".0208330", Approx);
    it!("H.23", "final lower bound, as a lower bound (copy .0208330)", tb.lower_final.clone(), ".0208330", Down);
    it!("H.23", "M upper of the tail certificate (copy: M < 5.262032)", tb.m_upper.clone(), "5.262032", Up);
    it!("H.18", "M upper of the tail certificate (copy 5.2620313942, rounded up)", tb.m_upper.clone(), "5.2620313942", Up);
    let mu_pr = &(&(&lmax * &(&ez_p + &cx.dec(".087358"))) + &cx.dec(".42875")) + &cx.dec(".0001");
    it!("H.18", "upper bound from printed constants (copy 5.2620473218)", mu_pr, "5.2620473218", Approx);
    // H.19
    let floor = &(&two / &cx.int(30)) + &cx.rat(16, 21600);
    it!("H.19", "-(2/30 + 16/21600) (copy -.0674075, rounded down)", -(&floor), "-.0674075", Down);
    it!("H.19", "2/30 + 16/21600 (MACHINE: = .0674074)", floor.clone(), ".0674074", Approx);
    // H.20
    let j1 = jabs(cx, &mut lg, &one, "cv.r1", "1").unwrap();
    it!("H.20", "sin(1/2)", cx.rat(1, 2).sin(), ".4794255386", Approx);
    it!("H.20", "jabs(1)", j1.clone(), ".0420195058", Approx);
    let m1v = maj(cx, &mut lg, &one, "cv.r1", "1").unwrap();
    it!("H.20", "maj(1)", m1v.clone(), ".6100195058", Approx);
    it!("H.20", "log rho_loc = -log(5)/2", rho_loc.log(), "-.8047189562", Approx);
    it!("H.20", "(1 - 1/57600) log rho_loc", &(&one - &cx.rat(1, 57600)) * &rho_loc.log(), "-.8047049854", Approx);
    it!("H.20", "rate_T", &m1v + &(&(&one - &cx.rat(1, 57600)) * &rho_loc.log()), "-.1946854796", Approx);
    it!("H.20", "rho_loc/2", &rho_loc / &two, ".2236067977", Approx);
    it!("H.20", "sin(rho_loc/2)", (&rho_loc / &two).sin(), ".2217480607", Approx);
    it!("H.20", "jabs(rho_loc)", jabs(cx, &mut lg, &rho_loc, "cv.rho_loc", "rho_loc").unwrap(), ".0083472665", Approx);
    let mloc = maj(cx, &mut lg, &rho_loc, "cv.rho_loc", "rho_loc").unwrap();
    it!("H.20", "maj(rho_loc)", mloc.clone(), ".2999540642", Approx);
    it!("H.20", "log(4.001/6)", (&cx.dec("4.001") / &cx.int(6)).log(), "-.4052151394", Approx);
    it!("H.20", "rate_E", &mloc + &(&cx.dec("4.001") / &cx.int(6)).log(), "-.1052610751", Approx);
    // H.21 table (rho_band, G, maj approximate; gaps "rounded down")
    let table: [(i64, &str, &str, &str, &str); 8] = [
        (4, ".3591007", ".2925178", ".2529292", ".0395886"),
        (5, ".4217424", ".3744714", ".2862933", ".0881780"),
        (6, ".4854620", ".4479399", ".3205701", ".1273697"),
        (7, ".5498849", ".5137089", ".3555732", ".1581357"),
        (8, ".6147900", ".5728529", ".3911935", ".1816594"),
        (9, ".6800392", ".6263815", ".4273633", ".1990181"),
        (10, ".7455423", ".6751538", ".4640391", ".2111146"),
        (11, ".8112378", ".7198776", ".5011920", ".2186856"),
    ];
    let labels_r = ["rho_band v_lo=2", "rho_band v_lo=2.5", "rho_band v_lo=3", "rho_band v_lo=3.5", "rho_band v_lo=4", "rho_band v_lo=4.5", "rho_band v_lo=5", "rho_band v_lo=5.5"];
    let labels_g = ["G(2)", "G(2.5)", "G(3)", "G(3.5)", "G(4)", "G(4.5)", "G(5)", "G(5.5)"];
    let labels_m = ["maj(rho_band) v_lo=2", "maj v_lo=2.5", "maj v_lo=3", "maj v_lo=3.5", "maj v_lo=4", "maj v_lo=4.5", "maj v_lo=5", "maj v_lo=5.5"];
    let labels_x = ["gap v_lo=2 (rounded down)", "gap v_lo=2.5", "gap v_lo=3", "gap v_lo=3.5", "gap v_lo=4", "gap v_lo=4.5", "gap v_lo=5", "gap v_lo=5.5"];
    for (k, (i, r, g, m, gap)) in table.iter().enumerate() {
        let b = match db.bands.iter().find(|bb| bb.0 == *i) {
            Some(b) => b,
            None => return vec![format!("copy-values: band {} is missing from the density chain", i)],
        };
        let mj = maj(cx, &mut lg, &b.2, "cv.band", "band").unwrap();
        it!("H.21", labels_r[k], b.2.clone(), r, Approx);
        it!("H.21", labels_g[k], b.3.clone(), g, Approx);
        it!("H.21", labels_m[k], mj, m, Approx);
        it!("H.21", labels_x[k], b.4.clone(), gap, Down);
    }
    it!("H.21", "sqrt(7.25)", cx.dec("7.25").sqrt(), "2.6925824", Approx);
    it!("H.21", "log(29/9)", cx.rat(29, 9).log(), "1.1700713", Approx);
    it!("H.21", "jabs(.3591007...)", jabs(cx, &mut lg, &db.bands[0].2, "cv.band", "band").unwrap(), ".0053788", Approx);
    // H.22
    let en = ent(cx, &cx.dec(".125"));
    it!("H.22", "ent(1/8)", en.clone(), ".3767702", Approx);
    it!("H.22", "e^(1+ent(1/8))", (&one + &en).exp(), "3.9620841", Approx);
    let mf = &(&one + &en).exp() * &(&cx.dec(".125") + &(&(&one + &cx.rat(1, 57600)) / &two));
    it!("H.22", "m_fac/c bound (copy 2.4763370, rounded up)", mf, "2.4763370", Up);
    let rho_y = &(&cx.dec("4.001") * &cx.int(37).sqrt()) / &cx.int(30);
    it!("H.22", "rho_Y", rho_y.clone(), ".8112378", Approx);
    it!("H.22", "rho_Y/2", &rho_y / &two, ".4056189", Approx);
    it!("H.22", "jabs(rho_Y)", jabs(cx, &mut lg, &rho_y, "cv.rho_Y", "rho_Y").unwrap(), ".0275731", Approx);
    let my = maj(cx, &mut lg, &rho_y, "cv.rho_Y", "rho_Y").unwrap();
    it!("H.22", "maj(rho_Y)", my.clone(), ".5011920", Approx);
    it!("H.22", "log(2.51/6)", (&cx.dec("2.51") / &cx.int(6)).log(), "-.8714767", Approx);
    it!("H.22", "rate_F (copy <= -.3702847)", &my + &(&cx.dec("2.51") / &cx.int(6)).log(), "-.3702847", Up);
    // H.23
    it!("H.23", "e^(e0 pi^2) + S_oth^up (copy 1.0878508, rounded up)", &ez_p + &db.tail, "1.0878508", Up);
    it!("H.23", "v G'(v) at 2 = 4/11.6", &cx.int(4) / &cx.dec("11.6"), ".3448276", Approx);
    it!("H.23", "1.1 sqrt2/.01", &(&cx.dec("1.1") * &sqrt2) / &cx.dec(".01"), "155.5635", Approx);
    let pf = &(&cx.rat(6, 30) * &(&cx.rat(3, 240) + &cx.dec("1.5"))) + &(&one * &(&cx.rat(1, 240) + &cx.dec("1.00025")));
    it!("H.23", "prefactor / n^2 at n = 57600 (copy 1.3069167)", pf, "1.3069167", Up);
    it!("H.23", "1000 * 57600^3", &cx.int(1000) * &cx.int(57600).powi(3), "1.9110e17", Approx);
    it!("H.23", "e^(-57.6)", (-cx.dec("57.6")).exp(), "9.6525e-26", Approx);
    it!("H.23", "1000 n^3 e^(-.001n) at 57600 (copy 1.8447e-8, rounded up)",
        &(&cx.int(1000) * &cx.int(57600).powi(3)) * &(-cx.dec("57.6")).exp(), "1.8447e-8", Up);

    let mut out = vec![
        "copy-values: NOT A CERTIFICATE. The hand numbers that Part H prints for this unit, against this program's enclosures."
            .to_string(),
        format!("precision {} bits. Verdicts: OK, TOUCH (undecided), WRONG (certified false).", cx.prec),
        format!(
            "H.4 exactness: hcur(6 sqrt5/30) encloses 2715/32041: {}",
            hc.encloses(&exact) || (!hc.lt(&exact) && !hc.gt(&exact))
        ),
    ];
    let mut n_ok = 0;
    let mut bad = Vec::new();
    for it in &v {
        let (vd, why) = verdict(cx, it);
        if vd == "OK" {
            n_ok += 1;
        } else {
            bad.push(format!("{} {}: printed {} vs mine {}: {} {}", it.step, it.label, it.printed, show(&it.mine), vd, why));
        }
        let kind = match it.kind {
            Up => "upper",
            Down => "lower",
            Approx => "value",
        };
        out.push(format!("{:<5} {:<6} {:<62} printed {:<18} mine {}  -> {}", it.step, kind, it.label, it.printed, show(&it.mine), vd));
    }
    out.push(format!("{} of {} printed numbers OK", n_ok, v.len()));
    if bad.is_empty() {
        out.push("no printed number of Part H (this unit) is contradicted".to_string());
    } else {
        out.push("NOT OK:".to_string());
        out.extend(bad);
    }
    out
}
