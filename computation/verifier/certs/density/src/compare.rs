//! Comparison with the author's transcripts, as the copy prints them
//! (part-H.md, the two `[out/density-5.txt ...]` and `[out/density-tail-5.txt
//! ...]` blocks). Nothing here is part of a certificate: the transcript balls
//! are read only to print differences and to say whether each of the author's
//! balls and this program's enclosure intersect (two enclosures of the same
//! real number must intersect; a disjoint pair would mean a different formula
//! or an error on one side).

use crate::gates::show;
use ivl::Interval as I;

/// (label, the transcript's midpoint as printed, the transcript's radius).
pub const DENSITY5: [(&str, &str, &str); 6] = [
    ("M0 (S_0^up)", "1.237767326554990329859809620", "8.13e-28"),
    ("M1 (S_1^up)", "5.38196750537572287684907453", "6.48e-27"),
    ("other (S_oth^up)", "0.087357181739829219063384080", "5.65e-28"),
    ("phase (ph^up)", "0.824084235680634764339096015519", "3.58e-31"),
    ("local error (E_1^up)", "0.428737707769336901409156211", "6.29e-28"),
    ("margin before remote terms", "0.020933066598111669343044206", "9.30e-28"),
];

pub const DENSITY_TAIL5: [(&str, &str, &str); 3] = [
    ("rate_T (Taylor)", "-0.194685479576469124008829539873", "7.80e-31"),
    ("rate_E (exterior)", "-0.10526107512303027267913337382", "5.32e-30"),
    ("rate_F (reciprocal)", "-0.37028474780672435505326753837", "1.52e-30"),
];

pub struct Row {
    pub label: String,
    pub mine: String,
    pub theirs: String,
    pub diff: String,
    pub intersect: bool,
    pub mine_inside_theirs: bool,
    pub my_width: String,
}

/// Compare one enclosure `mine` with the ball mid +/- rad.
pub fn row(label: &str, mine: &I, mid: &str, rad: &str) -> Row {
    let p = mine.prec().max(256);
    let m = I::from_decimal(mid, p).expect("transcript midpoint");
    let r = I::from_decimal(rad, p).expect("transcript radius");
    let theirs = (&m - &r).hull(&(&m + &r));
    // Intersect iff not (mine entirely below) and not (mine entirely above).
    let intersect = !mine.lt(&theirs) && !mine.gt(&theirs) && mine.is_finite();
    let inside = theirs.encloses(mine);
    let diff = mine - &m;
    let width = &mine.upper() - &mine.lower();
    Row {
        label: label.to_string(),
        mine: show(mine),
        theirs: format!("{} +/- {}", mid, rad),
        diff: diff.to_decimal_string(4),
        intersect,
        mine_inside_theirs: inside,
        my_width: width.upper().to_decimal_string(3),
    }
}

pub fn render(rows: &[Row]) -> Vec<String> {
    rows.iter()
        .map(|r| {
            format!(
                "{}\n    mine    {}\n    theirs  {}\n    mine - their midpoint = {}   my width <= {}   intersect: {}   mine inside their ball: {}",
                r.label, r.mine, r.theirs, r.diff, r.my_width, r.intersect, r.mine_inside_theirs
            )
        })
        .collect()
}
