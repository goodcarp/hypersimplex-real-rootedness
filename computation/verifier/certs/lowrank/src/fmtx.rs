//! Printing helpers. Nothing here enters a certified quantity: these functions
//! only turn intervals into text, using the layer's outward printing
//! (lower end printed rounded down, upper end printed rounded up).

use ivl::Interval;

/// "[lo,hi]" with `n` significant digits, outward.
pub fn iv(x: &Interval, n: usize) -> String {
    x.to_decimal_string(n)
}

/// Split the layer's "[a,b]" into (a, b); "UNDEFINED" gives two copies of it.
fn ends(x: &Interval, n: usize) -> (String, String) {
    let s = x.to_decimal_string(n);
    if let Some(inner) = s.strip_prefix('[').and_then(|t| t.strip_suffix(']')) {
        if let Some((a, b)) = inner.split_once(',') {
            return (a.to_string(), b.to_string());
        }
    }
    (s.clone(), s)
}

/// The upper end of `x`, printed rounded up with `n` digits. Used for costs.
pub fn up(x: &Interval, n: usize) -> String {
    ends(x, n).1
}

/// The lower end of `x`, printed rounded down with `n` digits. Used for margins.
pub fn lo(x: &Interval, n: usize) -> String {
    ends(x, n).0
}

/// A dyadic number a/2^d printed in lowest terms.
pub fn dyadic(a: u64, d: u32) -> String {
    if a == 0 {
        return "0".to_string();
    }
    let mut a = a;
    let mut d = d;
    while d > 0 && a % 2 == 0 {
        a /= 2;
        d -= 1;
    }
    if d == 0 {
        format!("{}", a)
    } else {
        format!("{}/{}", a, 1u64 << d)
    }
}

/// The layer's scientific notation ("d.ddd...e+E", "-d.ddde-E" or "0")
/// written as a plain decimal ("0.00ddd", "ddd.dd"), exactly: only the
/// decimal point moves, no digit changes. Trailing zeros after the point
/// are kept. A string not in that form is returned unchanged.
pub fn plain(s: &str) -> String {
    if s == "0" {
        return "0".to_string();
    }
    let (neg, body) = match s.strip_prefix('-') {
        Some(b) => (true, b),
        None => (false, s),
    };
    let (mant, exp) = match body.split_once('e') {
        Some((m, e)) => match e.parse::<i64>() {
            Ok(v) => (m, v),
            Err(_) => return s.to_string(),
        },
        None => return s.to_string(),
    };
    let (ip, fp) = match mant.split_once('.') {
        Some((i, f)) => (i, f),
        None => (mant, ""),
    };
    if ip.len() != 1 || !ip.bytes().all(|c| c.is_ascii_digit()) || !fp.bytes().all(|c| c.is_ascii_digit()) {
        return s.to_string();
    }
    let digits: String = format!("{}{}", ip, fp);
    // the decimal point sits after `pos` digits
    let pos = 1 + exp;
    let n = digits.len() as i64;
    let out = if pos <= 0 {
        format!("0.{}{}", "0".repeat((-pos) as usize), digits)
    } else if pos >= n {
        format!("{}{}", digits, "0".repeat((pos - n) as usize))
    } else {
        format!("{}.{}", &digits[..pos as usize], &digits[pos as usize..])
    };
    if neg {
        format!("-{}", out)
    } else {
        out
    }
}

/// The lower end of `x`, rounded down to `n` significant digits, as a plain
/// decimal. Used for the `least=` field of the RESULT line.
pub fn plain_lo(x: &Interval, n: usize) -> String {
    plain(&lo(x, n))
}
