//! The ratio slabs of F.12, in exact integer arithmetic.
//!
//! Every c that occurs is a multiple of 1/100, kept as the integer N = 100 c.
//! The rule of F.12 is c0 = 22; while c0 < 10^6: c1 = min(10^6, ceil(103 c0)/100),
//! then c0 <- c1. With c0 = N0/100: 103 c0 = 103 N0 / 100, so
//! ceil(103 c0) = ceil(103 N0 / 100) and c1 = ceil(103 N0 / 100) / 100, i.e.
//! N1 = ceil(103 N0 / 100), capped at 10^8 (= 100 * 10^6).

/// One closed ratio slab [c0, c1] = [n0/100, n1/100].
#[derive(Clone, Copy, Debug)]
pub struct Slab {
    pub index: usize,
    pub n0: u64,
    pub n1: u64,
}

pub const C_START_HUNDREDTHS: u64 = 2200; // c = 22
pub const C_END_HUNDREDTHS: u64 = 100_000_000; // c = 10^6

pub fn ratio_slabs() -> Vec<Slab> {
    let mut v = Vec::new();
    let mut n0 = C_START_HUNDREDTHS;
    while n0 < C_END_HUNDREDTHS {
        let n1 = ((103 * n0 + 99) / 100).min(C_END_HUNDREDTHS);
        assert!(n1 > n0, "slab rule must advance");
        v.push(Slab { index: v.len(), n0, n1 });
        n0 = n1;
    }
    v
}

/// "12345.67" from hundredths.
pub fn hundredths(n: u64) -> String {
    format!("{}.{:02}", n / 100, n % 100)
}
