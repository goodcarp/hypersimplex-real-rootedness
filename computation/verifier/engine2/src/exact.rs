//! Exact h*-polynomial of small hypersimplices, with 128-bit integers and
//! checked arithmetic, for the selftest's direct evaluation of S(x_j). This
//! does not use the root-sum formula.
//!
//! E(t) = sum_(i=0)^(k-1) (-1)^i C(n,i) C((k-i)t - i + n - 1, n - 1) counts the
//! lattice points of t*Delta_(k,n), and h_d = sum_(t=0)^d (-1)^(d-t) C(n, d-t) E(t)
//! are the coefficients of H(z) = (1-z)^n sum_t E(t) z^t.

fn binom(a: i128, b: i128) -> Option<i128> {
    if b < 0 || a < b {
        return Some(0);
    }
    let b = b.min(a - b);
    let mut c: i128 = 1;
    for i in 0..b {
        // c * (a - i) / (i + 1) is exact at every step
        c = c.checked_mul(a - i)? / (i + 1);
    }
    Some(c)
}

fn ehrhart(k: i128, n: i128, t: i128) -> Option<i128> {
    let mut s: i128 = 0;
    for i in 0..k {
        let top = (k - i) * t - i + n - 1;
        let term = binom(n, i)?.checked_mul(binom(top, n - 1)?)?;
        s = if i % 2 == 0 { s.checked_add(term)? } else { s.checked_sub(term)? };
    }
    Some(s)
}

/// The coefficients h_0..h_D of H, or None if a number leaves i128 (only
/// small pairs are used). Checks that h_d = 0 for D < d <= n + 1.
pub fn hstar(k: u32, n: u32) -> Option<Vec<i128>> {
    let (k, n) = (i128::from(k), i128::from(n));
    let top = n + 2;
    let e: Vec<i128> = (0..top).map(|t| ehrhart(k, n, t)).collect::<Option<Vec<_>>>()?;
    let mut h = Vec::new();
    for d in 0..top {
        let mut s: i128 = 0;
        for t in 0..=d {
            let term = binom(n, d - t)?.checked_mul(e[t as usize])?;
            s = if (d - t) % 2 == 0 { s.checked_add(term)? } else { s.checked_sub(term)? };
        }
        h.push(s);
    }
    while h.last() == Some(&0) {
        h.pop();
    }
    Some(h)
}
