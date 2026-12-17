//! ivl-eval: evaluate one interval operation per input line, for differential
//! testing of the `ivl` crate against an independent implementation.
//!
//! Input (stdin), one request per line:
//!     PREC OP [ARG1 [ARG2]]
//! PREC is the precision in bits (MIN_PREC..=MAX_PREC). An interval ARG is
//! either a decimal string, read as the exact point it denotes (lo rounded
//! down, hi rounded up), or "[lo,hi]" with decimal endpoints (lo read rounded
//! down, hi read rounded up). Inside the brackets, blanks are allowed only
//! next to '[', ',' and ']' (never inside a number), and a ']' must be
//! followed by a blank or the end of the line.
//!
//! Output (stdout): exactly one line per input line:
//!     "[lo,hi]"    digits(PREC) significant digits, lo rounded down, hi
//!                  rounded up; digits(PREC) = max(50, floor(PREC*0.30103)+3),
//!                  which is at least ceil(PREC*log10(2))+2, so the printing
//!                  slack is below a tenth of an ulp at any precision
//!     "UNDEFINED"  no enclosure exists
//!     "true" / "false"   for lt, gt, isfinite, has0, nonzero
//!     "ERROR <reason>"   malformed request (never a panic)

#![forbid(unsafe_code)]

use ivl::{Interval, FACTORIAL_MAX, MAX_PREC, MIN_PREC};
use std::io::{self, BufRead, Write};

/// Significant digits printed at precision `prec`: max(50, floor(prec *
/// 0.30103) + 3) >= ceil(prec * log10(2)) + 2.
fn digits_for(prec: u32) -> usize {
    ((prec as usize) * 30103 / 100000 + 3).max(50)
}

const USAGE: &str = "usage: ivl-eval [--help | --version]  (requests on stdin)

One request per line:  PREC OP [ARG1 [ARG2]]
  PREC   precision in bits, 2..=1048576
  ARG    decimal (an exact point, e.g. .999 12.01 -.19468 1e-75)
         or [lo,hi] with decimal endpoints (lo rounded down, hi rounded up);
         blanks only next to '[', ',' and ']', and a blank or end of line
         after ']'
OPs
  one interval:   neg abs sqr sqrt exp log log1p expm1 sin cos sinh cosh
                  asinh atan lgamma lower upper mid
  two intervals:  add sub mul div powr max min hull
  powi A N        N an integer (i64)
  fac N           N an integer, 0..=1048576
  pi              no argument
  int N           Interval::from_i64(N), N an i64
  uint N          Interval::from_u64(N), N a u64
  ratio P Q       Interval::from_ratio(P, Q), P and Q i64
  lt A B, gt A B  definite comparison, prints true or false
  isfinite A      prints true or false (false only for UNDEFINED)
  has0 A          contains_zero: prints true or false (TRUE on UNDEFINED)
  nonzero A       excludes_zero: prints true or false (false on UNDEFINED)
Output, one line per request: [lo,hi] with max(50, floor(PREC*0.30103)+3)
significant digits (lo rounded down, hi rounded up), or UNDEFINED, or
true/false, or ERROR <reason>.
";

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if let Some(a) = args.first() {
        match a.as_str() {
            "--help" | "-h" => {
                print!("{}", USAGE);
                return;
            }
            "--version" | "-V" => {
                println!("ivl-eval {} (MPFR {})", env!("CARGO_PKG_VERSION"), ivl::mpfr_version());
                return;
            }
            _ => {
                eprint!("{}", USAGE);
                std::process::exit(2);
            }
        }
    }
    let stdin = io::stdin();
    let mut input = stdin.lock();
    let stdout = io::stdout();
    let mut out = stdout.lock();
    let mut buf: Vec<u8> = Vec::new();
    loop {
        buf.clear();
        match input.read_until(b'\n', &mut buf) {
            Ok(0) => break,
            Ok(_) => {}
            Err(e) => {
                let _ = writeln!(out, "ERROR read failure: {}", e);
                break;
            }
        }
        let reply = match std::str::from_utf8(&buf) {
            Ok(s) => {
                let line = s.trim_end_matches(['\n', '\r']);
                match std::panic::catch_unwind(|| eval_line(line)) {
                    Ok(Ok(r)) => r,
                    Ok(Err(e)) => format!("ERROR {}", e),
                    Err(_) => "ERROR internal panic".to_string(),
                }
            }
            Err(_) => "ERROR input line is not valid UTF-8".to_string(),
        };
        if writeln!(out, "{}", reply).is_err() || out.flush().is_err() {
            break;
        }
    }
}

/// A blank inside a bracket group is allowed only right after '[' or ',' or
/// right before ',' or ']', so that it can never join two pieces of a number.
fn blank_ok(prev: char, next: char) -> bool {
    prev == '[' || prev == ',' || next == ',' || next == ']'
}

/// Split on blanks, keeping each "[...]" group as one token (the allowed
/// blanks inside a bracket group, see `blank_ok`, are dropped; any other
/// blank there is an error). Brackets do not nest, and a ']' must be followed
/// by a blank or the end of the line.
fn tokenize(line: &str) -> Result<Vec<String>, String> {
    let mut toks = Vec::new();
    let mut chars = line.chars().peekable();
    loop {
        while matches!(chars.peek(), Some(c) if c.is_whitespace()) {
            chars.next();
        }
        let first = match chars.peek() {
            Some(&c) => c,
            None => break,
        };
        let mut tok = String::new();
        if first == '[' {
            let mut closed = false;
            let mut prev = ' ';
            let mut blank = false;
            for c in chars.by_ref() {
                if c.is_whitespace() {
                    blank = true;
                    continue;
                }
                if blank && !blank_ok(prev, c) {
                    return Err(format!("blank between {:?} and {:?} inside an interval", prev, c));
                }
                blank = false;
                if c == '[' && !tok.is_empty() {
                    return Err("nested '['".to_string());
                }
                tok.push(c);
                prev = c;
                if c == ']' {
                    closed = true;
                    break;
                }
            }
            if !closed {
                return Err("unclosed '['".to_string());
            }
            if let Some(&c) = chars.peek() {
                if !c.is_whitespace() {
                    return Err(format!("unexpected {:?} after ']'", c));
                }
            }
        } else {
            while let Some(&c) = chars.peek() {
                if c.is_whitespace() {
                    break;
                }
                if c == '[' || c == ']' {
                    return Err(format!("unexpected '{}'", c));
                }
                tok.push(c);
                chars.next();
            }
        }
        toks.push(tok);
    }
    Ok(toks)
}

fn parse_interval(tok: &str, prec: u32) -> Result<Interval, String> {
    if let Some(inner) = tok.strip_prefix('[') {
        let inner = inner.strip_suffix(']').ok_or_else(|| format!("bad interval {:?}", tok))?;
        let parts: Vec<&str> = inner.split(',').collect();
        if parts.len() != 2 {
            return Err(format!("interval {:?} needs exactly two endpoints", tok));
        }
        Interval::from_decimal_bounds(parts[0], parts[1], prec).map_err(|e| e.to_string())
    } else {
        Interval::from_decimal(tok, prec).map_err(|e| e.to_string())
    }
}

/// A plain integer: [+-]?digits, no point, no exponent.
fn parse_int_text(tok: &str) -> Result<(), String> {
    let digits = tok.strip_prefix(['+', '-']).unwrap_or(tok);
    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
        return Err(format!("bad integer {:?}", tok));
    }
    Ok(())
}

fn parse_i64(tok: &str) -> Result<i64, String> {
    parse_int_text(tok)?;
    tok.parse::<i64>().map_err(|_| format!("integer {:?} out of range", tok))
}

fn parse_u64(tok: &str) -> Result<u64, String> {
    parse_int_text(tok)?;
    if tok.starts_with('-') {
        return Err(format!("integer {:?} must be nonnegative", tok));
    }
    tok.parse::<u64>().map_err(|_| format!("integer {:?} out of range", tok))
}

fn arity(op: &str, args: &[String], n: usize) -> Result<(), String> {
    if args.len() == n {
        Ok(())
    } else {
        Err(format!("{} takes {} argument(s), got {}", op, n, args.len()))
    }
}

fn eval_line(line: &str) -> Result<String, String> {
    let toks = tokenize(line)?;
    if toks.is_empty() {
        return Err("empty request".to_string());
    }
    let prec: u32 = {
        parse_int_text(&toks[0]).map_err(|_| format!("bad precision {:?}", toks[0]))?;
        let p: u64 = toks[0].parse().map_err(|_| format!("bad precision {:?}", toks[0]))?;
        if p < u64::from(MIN_PREC) || p > u64::from(MAX_PREC) {
            return Err(format!("precision {} outside {}..={}", p, MIN_PREC, MAX_PREC));
        }
        p as u32
    };
    let op = toks.get(1).ok_or_else(|| "missing OP".to_string())?.as_str();
    let args = &toks[2..];
    let one = |args: &[String]| -> Result<Interval, String> {
        arity(op, args, 1)?;
        parse_interval(&args[0], prec)
    };
    let two = |args: &[String]| -> Result<(Interval, Interval), String> {
        arity(op, args, 2)?;
        Ok((parse_interval(&args[0], prec)?, parse_interval(&args[1], prec)?))
    };
    let r: Interval = match op {
        "neg" => -one(args)?,
        "abs" => one(args)?.abs(),
        "sqr" => one(args)?.sqr(),
        "sqrt" => one(args)?.sqrt(),
        "exp" => one(args)?.exp(),
        "log" => one(args)?.log(),
        "log1p" => one(args)?.log1p(),
        "expm1" => one(args)?.expm1(),
        "sin" => one(args)?.sin(),
        "cos" => one(args)?.cos(),
        "sinh" => one(args)?.sinh(),
        "cosh" => one(args)?.cosh(),
        "asinh" => one(args)?.asinh(),
        "atan" => one(args)?.atan(),
        "lgamma" => one(args)?.lgamma(),
        "lower" => one(args)?.lower(),
        "upper" => one(args)?.upper(),
        "mid" => one(args)?.midpoint(),
        "add" => {
            let (a, b) = two(args)?;
            &a + &b
        }
        "sub" => {
            let (a, b) = two(args)?;
            &a - &b
        }
        "mul" => {
            let (a, b) = two(args)?;
            &a * &b
        }
        "div" => {
            let (a, b) = two(args)?;
            &a / &b
        }
        "powr" => {
            let (a, b) = two(args)?;
            a.powr(&b)
        }
        "max" => {
            let (a, b) = two(args)?;
            a.max(&b)
        }
        "min" => {
            let (a, b) = two(args)?;
            a.min(&b)
        }
        "hull" => {
            let (a, b) = two(args)?;
            a.hull(&b)
        }
        "powi" => {
            arity(op, args, 2)?;
            let a = parse_interval(&args[0], prec)?;
            let n = parse_i64(&args[1])?;
            a.powi(n)
        }
        "fac" => {
            arity(op, args, 1)?;
            let n = parse_u64(&args[0])?;
            if n > FACTORIAL_MAX {
                return Err(format!("fac argument {} above the cap {}", n, FACTORIAL_MAX));
            }
            Interval::factorial(n, prec)
        }
        "pi" => {
            arity(op, args, 0)?;
            Interval::pi(prec)
        }
        "int" => {
            arity(op, args, 1)?;
            Interval::from_i64(parse_i64(&args[0])?, prec)
        }
        "uint" => {
            arity(op, args, 1)?;
            Interval::from_u64(parse_u64(&args[0])?, prec)
        }
        "ratio" => {
            arity(op, args, 2)?;
            Interval::from_ratio(parse_i64(&args[0])?, parse_i64(&args[1])?, prec)
        }
        "lt" => {
            let (a, b) = two(args)?;
            return Ok(a.lt(&b).to_string());
        }
        "gt" => {
            let (a, b) = two(args)?;
            return Ok(a.gt(&b).to_string());
        }
        "isfinite" => return Ok(one(args)?.is_finite().to_string()),
        "has0" => return Ok(one(args)?.contains_zero().to_string()),
        "nonzero" => return Ok(one(args)?.excludes_zero().to_string()),
        _ => return Err(format!("unknown OP {:?}", op)),
    };
    Ok(r.to_decimal_string(digits_for(prec)))
}
