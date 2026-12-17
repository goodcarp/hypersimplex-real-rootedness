//! Hand-written binding to MPFR 4.2.x (built against GMP), and one safe owned
//! number type, `Float`.
//!
//! This is the ONLY module of the crate that contains `unsafe` code (the crate
//! root denies `unsafe_code`; this module alone opts back in).
//!
//! Facts relied on (checked against /usr/local/include/mpfr.h of MPFR 4.2.2
//! on x86_64 macOS, an LP64 platform):
//!   * `__mpfr_struct` is { mpfr_prec_t _mpfr_prec (long); mpfr_sign_t
//!     _mpfr_sign (int); mpfr_exp_t _mpfr_exp (long); mp_limb_t *_mpfr_d },
//!     32 bytes. The struct holds no pointer to itself, so a Rust move (a
//!     byte copy) of an initialised struct is fine; the limbs live on the heap.
//!   * `mpfr_rnd_t` is a C enum: MPFR_RNDN = 0, MPFR_RNDZ = 1, MPFR_RNDU = 2,
//!     MPFR_RNDD = 3, MPFR_RNDA = 4. Only RNDU and RNDD are used here.
//!   * Several names (mpfr_set, mpfr_sgn, mpfr_nan_p, mpfr_cmp, mpfr_set_si,
//!     mpfr_get_prec, ...) are also C macros in the header, but the library
//!     exports a real function of the same name and signature (checked with
//!     nm), which is what an `extern "C"` declaration links to.
//!   * Every MPFR function used here is correctly rounded in the requested
//!     direction (the MPFR contract): the returned number is the nearest
//!     representable number at the target precision below (RNDD) or above
//!     (RNDU) the exact real result. On overflow, RNDU gives +Inf for a
//!     positive result and RNDD gives -Inf for a negative one; on underflow
//!     the directed result is still on the correct side. The interval layer
//!     treats any non-finite endpoint as UNDEFINED.

#![allow(unsafe_code)]
#![allow(non_camel_case_types)]

use std::cmp::Ordering;
use std::ffi::{CStr, CString};
use std::fmt;
use std::os::raw::{c_char, c_int, c_long, c_ulong};

/// Smallest precision in bits accepted by this crate.
pub const MIN_PREC: u32 = 2;
/// Largest precision in bits accepted by this crate (about 315,000 digits).
pub const MAX_PREC: u32 = 1 << 20;

/// The two directed rounding modes. Round-to-nearest is deliberately absent:
/// every rounding in this crate is directed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rnd {
    /// Toward minus infinity (MPFR_RNDD).
    Down,
    /// Toward plus infinity (MPFR_RNDU).
    Up,
}

const MPFR_RNDU: c_int = 2;
const MPFR_RNDD: c_int = 3;

impl Rnd {
    fn raw(self) -> mpfr_rnd_t {
        match self {
            Rnd::Down => MPFR_RNDD,
            Rnd::Up => MPFR_RNDU,
        }
    }
}

type mpfr_prec_t = c_long;
type mpfr_exp_t = c_long;
type mpfr_rnd_t = c_int;

#[repr(C)]
struct mpfr_struct {
    _mpfr_prec: mpfr_prec_t,
    _mpfr_sign: c_int,
    _mpfr_exp: mpfr_exp_t,
    _mpfr_d: *mut c_ulong,
}

type mpfr_ptr = *mut mpfr_struct;
type mpfr_srcptr = *const mpfr_struct;

// Exactly the MPFR functions this crate calls. Linking (mpfr, gmp) is set up
// by build.rs.
extern "C" {
    fn mpfr_get_version() -> *const c_char;

    fn mpfr_init2(x: mpfr_ptr, prec: mpfr_prec_t);
    fn mpfr_clear(x: mpfr_ptr);
    fn mpfr_get_prec(x: mpfr_srcptr) -> mpfr_prec_t;

    fn mpfr_set(rop: mpfr_ptr, op: mpfr_srcptr, rnd: mpfr_rnd_t) -> c_int;
    fn mpfr_set_si(rop: mpfr_ptr, op: c_long, rnd: mpfr_rnd_t) -> c_int;
    fn mpfr_set_ui(rop: mpfr_ptr, op: c_ulong, rnd: mpfr_rnd_t) -> c_int;
    fn mpfr_set_str(rop: mpfr_ptr, s: *const c_char, base: c_int, rnd: mpfr_rnd_t) -> c_int;

    fn mpfr_get_str(
        s: *mut c_char,
        e: *mut mpfr_exp_t,
        base: c_int,
        n: usize,
        op: mpfr_srcptr,
        rnd: mpfr_rnd_t,
    ) -> *mut c_char;
    fn mpfr_free_str(s: *mut c_char);
    fn mpfr_fits_slong_p(op: mpfr_srcptr, rnd: mpfr_rnd_t) -> c_int;
    fn mpfr_get_si(op: mpfr_srcptr, rnd: mpfr_rnd_t) -> c_long;

    fn mpfr_nan_p(op: mpfr_srcptr) -> c_int;
    fn mpfr_inf_p(op: mpfr_srcptr) -> c_int;
    fn mpfr_zero_p(op: mpfr_srcptr) -> c_int;
    fn mpfr_number_p(op: mpfr_srcptr) -> c_int;
    fn mpfr_sgn(op: mpfr_srcptr) -> c_int;
    fn mpfr_cmp(a: mpfr_srcptr, b: mpfr_srcptr) -> c_int;

    fn mpfr_add(rop: mpfr_ptr, a: mpfr_srcptr, b: mpfr_srcptr, rnd: mpfr_rnd_t) -> c_int;
    fn mpfr_sub(rop: mpfr_ptr, a: mpfr_srcptr, b: mpfr_srcptr, rnd: mpfr_rnd_t) -> c_int;
    fn mpfr_mul(rop: mpfr_ptr, a: mpfr_srcptr, b: mpfr_srcptr, rnd: mpfr_rnd_t) -> c_int;
    fn mpfr_div(rop: mpfr_ptr, a: mpfr_srcptr, b: mpfr_srcptr, rnd: mpfr_rnd_t) -> c_int;
    fn mpfr_pow(rop: mpfr_ptr, a: mpfr_srcptr, b: mpfr_srcptr, rnd: mpfr_rnd_t) -> c_int;
    fn mpfr_pow_si(rop: mpfr_ptr, a: mpfr_srcptr, n: c_long, rnd: mpfr_rnd_t) -> c_int;

    fn mpfr_neg(rop: mpfr_ptr, op: mpfr_srcptr, rnd: mpfr_rnd_t) -> c_int;
    fn mpfr_sqrt(rop: mpfr_ptr, op: mpfr_srcptr, rnd: mpfr_rnd_t) -> c_int;
    fn mpfr_exp(rop: mpfr_ptr, op: mpfr_srcptr, rnd: mpfr_rnd_t) -> c_int;
    fn mpfr_log(rop: mpfr_ptr, op: mpfr_srcptr, rnd: mpfr_rnd_t) -> c_int;
    fn mpfr_log1p(rop: mpfr_ptr, op: mpfr_srcptr, rnd: mpfr_rnd_t) -> c_int;
    fn mpfr_expm1(rop: mpfr_ptr, op: mpfr_srcptr, rnd: mpfr_rnd_t) -> c_int;
    fn mpfr_sin(rop: mpfr_ptr, op: mpfr_srcptr, rnd: mpfr_rnd_t) -> c_int;
    fn mpfr_cos(rop: mpfr_ptr, op: mpfr_srcptr, rnd: mpfr_rnd_t) -> c_int;
    fn mpfr_sinh(rop: mpfr_ptr, op: mpfr_srcptr, rnd: mpfr_rnd_t) -> c_int;
    fn mpfr_cosh(rop: mpfr_ptr, op: mpfr_srcptr, rnd: mpfr_rnd_t) -> c_int;
    fn mpfr_asinh(rop: mpfr_ptr, op: mpfr_srcptr, rnd: mpfr_rnd_t) -> c_int;
    fn mpfr_atan(rop: mpfr_ptr, op: mpfr_srcptr, rnd: mpfr_rnd_t) -> c_int;
    fn mpfr_lngamma(rop: mpfr_ptr, op: mpfr_srcptr, rnd: mpfr_rnd_t) -> c_int;
    fn mpfr_digamma(rop: mpfr_ptr, op: mpfr_srcptr, rnd: mpfr_rnd_t) -> c_int;

    fn mpfr_fac_ui(rop: mpfr_ptr, n: c_ulong, rnd: mpfr_rnd_t) -> c_int;
    fn mpfr_const_pi(rop: mpfr_ptr, rnd: mpfr_rnd_t) -> c_int;
}

/// The version string of the MPFR library actually loaded at run time.
pub fn mpfr_version() -> String {
    // SAFETY: mpfr_get_version returns a pointer to a static NUL-terminated
    // string owned by the library.
    unsafe { CStr::from_ptr(mpfr_get_version()) }
        .to_string_lossy()
        .into_owned()
}

/// One-argument MPFR functions, each correctly rounded.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fn1 {
    Neg,
    Sqrt,
    Exp,
    Log,
    Log1p,
    Expm1,
    Sin,
    Cos,
    Sinh,
    Cosh,
    Asinh,
    /// arctangent, values in (-pi/2, pi/2) (mpfr_atan).
    Atan,
    /// log(Gamma(x)); NaN where Gamma(x) < 0, +Inf at poles.
    Lngamma,
    /// digamma(x) = Gamma'(x) / Gamma(x), the derivative of log Gamma.
    Digamma,
}

/// Two-argument MPFR functions, each correctly rounded.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fn2 {
    Add,
    Sub,
    Mul,
    Div,
    /// x^y (mpfr_pow).
    Pow,
}

type RawFn1 = unsafe extern "C" fn(mpfr_ptr, mpfr_srcptr, mpfr_rnd_t) -> c_int;
type RawFn2 = unsafe extern "C" fn(mpfr_ptr, mpfr_srcptr, mpfr_srcptr, mpfr_rnd_t) -> c_int;

/// One MPFR number with a fixed precision, owned: initialised by mpfr_init2,
/// released by mpfr_clear on Drop. Values may be NaN or +-Inf at this level;
/// the interval layer never stores such values.
pub struct Float {
    raw: mpfr_struct,
}

impl Drop for Float {
    fn drop(&mut self) {
        // SAFETY: self.raw was initialised by mpfr_init2 in Float::new and is
        // cleared exactly once, here.
        unsafe { mpfr_clear(&mut self.raw) }
    }
}

impl Clone for Float {
    fn clone(&self) -> Float {
        // Same precision, so the copy is exact (the rounding mode is moot).
        self.round_to(self.prec(), Rnd::Down)
    }
}

fn check_prec(prec: u32) {
    assert!(
        (MIN_PREC..=MAX_PREC).contains(&prec),
        "precision {} outside [{}, {}]",
        prec,
        MIN_PREC,
        MAX_PREC
    );
}

impl Float {
    /// A new number of `prec` bits whose value is NaN.
    ///
    /// Panics if `prec` is outside [MIN_PREC, MAX_PREC] (a programming error;
    /// mpfr_init2 would abort the process instead).
    pub fn new(prec: u32) -> Float {
        check_prec(prec);
        let mut raw = mpfr_struct {
            _mpfr_prec: 0,
            _mpfr_sign: 0,
            _mpfr_exp: 0,
            _mpfr_d: std::ptr::null_mut(),
        };
        // SAFETY: raw is writable storage of the exact C layout; prec is in
        // MPFR's valid range (MPFR_PREC_MIN = 1 <= 2 <= prec <= 2^20).
        unsafe { mpfr_init2(&mut raw, prec as mpfr_prec_t) };
        Float { raw }
    }

    /// The precision in bits.
    pub fn prec(&self) -> u32 {
        // SAFETY: self.raw is initialised.
        let p = unsafe { mpfr_get_prec(&self.raw) };
        p as u32
    }

    /// `v` rounded to `prec` bits in direction `rnd` (exact when `prec` >= 64).
    pub fn from_i64(v: i64, prec: u32, rnd: Rnd) -> Float {
        let mut r = Float::new(prec);
        match c_long::try_from(v) {
            // SAFETY: r is initialised; mpfr_set_si reads only its arguments.
            Ok(w) => unsafe {
                mpfr_set_si(&mut r.raw, w, rnd.raw());
            },
            // Not reachable on LP64; fall back to the exact decimal text.
            Err(_) => {
                r = Float::from_str_radix10(&v.to_string(), prec, rnd).unwrap_or(r);
            }
        }
        r
    }

    /// `v` rounded to `prec` bits in direction `rnd` (exact when `prec` >= 64).
    pub fn from_u64(v: u64, prec: u32, rnd: Rnd) -> Float {
        let mut r = Float::new(prec);
        match c_ulong::try_from(v) {
            // SAFETY: r is initialised.
            Ok(w) => unsafe {
                mpfr_set_ui(&mut r.raw, w, rnd.raw());
            },
            Err(_) => {
                r = Float::from_str_radix10(&v.to_string(), prec, rnd).unwrap_or(r);
            }
        }
        r
    }

    /// The decimal string `s` read by mpfr_set_str (base 10), rounded to
    /// `prec` bits in direction `rnd`. Returns None when MPFR does not accept
    /// the whole string. NOTE: MPFR also accepts "inf", "nan", "@inf@" and
    /// leading blanks; the interval layer validates a strict grammar first.
    pub fn from_str_radix10(s: &str, prec: u32, rnd: Rnd) -> Option<Float> {
        let c = CString::new(s).ok()?;
        let mut r = Float::new(prec);
        // SAFETY: r is initialised; c is a valid NUL-terminated string that
        // outlives the call.
        let ret = unsafe { mpfr_set_str(&mut r.raw, c.as_ptr(), 10, rnd.raw()) };
        if ret == 0 {
            Some(r)
        } else {
            None
        }
    }

    /// This value rounded to `prec` bits in direction `rnd` (exact when
    /// `prec` >= self.prec()).
    pub fn round_to(&self, prec: u32, rnd: Rnd) -> Float {
        let mut r = Float::new(prec);
        // SAFETY: both initialised; r and self are distinct objects.
        unsafe { mpfr_set(&mut r.raw, &self.raw, rnd.raw()) };
        r
    }

    /// pi rounded to `prec` bits in direction `rnd`.
    pub fn pi(prec: u32, rnd: Rnd) -> Float {
        let mut r = Float::new(prec);
        // SAFETY: r is initialised.
        unsafe { mpfr_const_pi(&mut r.raw, rnd.raw()) };
        r
    }

    /// n! rounded to `prec` bits in direction `rnd`, or None if `n` does not
    /// fit the C `unsigned long` (never on LP64).
    pub fn factorial(n: u64, prec: u32, rnd: Rnd) -> Option<Float> {
        let w = c_ulong::try_from(n).ok()?;
        let mut r = Float::new(prec);
        // SAFETY: r is initialised.
        unsafe { mpfr_fac_ui(&mut r.raw, w, rnd.raw()) };
        Some(r)
    }

    /// f(x) correctly rounded to `prec` bits in direction `rnd`.
    pub fn apply1(f: Fn1, x: &Float, prec: u32, rnd: Rnd) -> Float {
        let g: RawFn1 = match f {
            Fn1::Neg => mpfr_neg,
            Fn1::Sqrt => mpfr_sqrt,
            Fn1::Exp => mpfr_exp,
            Fn1::Log => mpfr_log,
            Fn1::Log1p => mpfr_log1p,
            Fn1::Expm1 => mpfr_expm1,
            Fn1::Sin => mpfr_sin,
            Fn1::Cos => mpfr_cos,
            Fn1::Sinh => mpfr_sinh,
            Fn1::Cosh => mpfr_cosh,
            Fn1::Asinh => mpfr_asinh,
            Fn1::Atan => mpfr_atan,
            Fn1::Lngamma => mpfr_lngamma,
            Fn1::Digamma => mpfr_digamma,
        };
        let mut r = Float::new(prec);
        // SAFETY: r and x initialised and distinct (r is fresh).
        unsafe { g(&mut r.raw, &x.raw, rnd.raw()) };
        r
    }

    /// f(x, y) correctly rounded to `prec` bits in direction `rnd`.
    pub fn apply2(f: Fn2, x: &Float, y: &Float, prec: u32, rnd: Rnd) -> Float {
        let g: RawFn2 = match f {
            Fn2::Add => mpfr_add,
            Fn2::Sub => mpfr_sub,
            Fn2::Mul => mpfr_mul,
            Fn2::Div => mpfr_div,
            Fn2::Pow => mpfr_pow,
        };
        let mut r = Float::new(prec);
        // SAFETY: all initialised; r is fresh, so not aliased with x or y.
        unsafe { g(&mut r.raw, &x.raw, &y.raw, rnd.raw()) };
        r
    }

    /// x^n for an integer n, correctly rounded (mpfr_pow_si), or None if `n`
    /// does not fit the C `long` (never on LP64).
    pub fn pow_si(x: &Float, n: i64, prec: u32, rnd: Rnd) -> Option<Float> {
        let w = c_long::try_from(n).ok()?;
        let mut r = Float::new(prec);
        // SAFETY: r and x initialised and distinct.
        unsafe { mpfr_pow_si(&mut r.raw, &x.raw, w, rnd.raw()) };
        Some(r)
    }

    pub fn is_nan(&self) -> bool {
        // SAFETY: initialised.
        unsafe { mpfr_nan_p(&self.raw) != 0 }
    }

    pub fn is_inf(&self) -> bool {
        // SAFETY: initialised.
        unsafe { mpfr_inf_p(&self.raw) != 0 }
    }

    /// True for +0 and -0.
    pub fn is_zero(&self) -> bool {
        // SAFETY: initialised.
        unsafe { mpfr_zero_p(&self.raw) != 0 }
    }

    /// Neither NaN nor infinite.
    pub fn is_finite(&self) -> bool {
        // SAFETY: initialised.
        unsafe { mpfr_number_p(&self.raw) != 0 }
    }

    /// Sign as an ordering against 0 (both zeros give Equal); None for NaN.
    pub fn sign(&self) -> Option<Ordering> {
        if self.is_nan() {
            return None;
        }
        // SAFETY: initialised and not NaN.
        let s = unsafe { mpfr_sgn(&self.raw) };
        Some(s.cmp(&0))
    }

    /// Exact comparison of the two values (any precisions); None if either is
    /// NaN. +0 and -0 compare Equal.
    pub fn cmp_f(&self, other: &Float) -> Option<Ordering> {
        if self.is_nan() || other.is_nan() {
            return None;
        }
        // SAFETY: both initialised and not NaN.
        let c = unsafe { mpfr_cmp(&self.raw, &other.raw) };
        Some(c.cmp(&0))
    }

    /// The value rounded to an integer in direction `rnd` (Down = floor,
    /// Up = ceil), or None if not finite or if that integer does not fit i64.
    pub fn to_i64(&self, rnd: Rnd) -> Option<i64> {
        if !self.is_finite() {
            return None;
        }
        // SAFETY: initialised and finite.
        let fits = unsafe { mpfr_fits_slong_p(&self.raw, rnd.raw()) } != 0;
        if !fits {
            return None;
        }
        // SAFETY: initialised, finite, and the rounded value fits a long.
        let v = unsafe { mpfr_get_si(&self.raw, rnd.raw()) };
        i64::try_from(v).ok()
    }

    /// mpfr_get_str in base 10 with `n` significant digits (n >= 2 enforced)
    /// rounded in direction `rnd`: returns (negative, digits, e) with
    /// |value rounded| = 0.DIGITS * 10^e. None for NaN, Inf.
    pub fn to_decimal_parts(&self, n: usize, rnd: Rnd) -> Option<(bool, String, i64)> {
        if !self.is_finite() {
            return None;
        }
        let n = n.max(2);
        let mut e: mpfr_exp_t = 0;
        // SAFETY: with a NULL buffer MPFR allocates the result string, which
        // is released with mpfr_free_str below after being copied.
        let p = unsafe { mpfr_get_str(std::ptr::null_mut(), &mut e, 10, n, &self.raw, rnd.raw()) };
        if p.is_null() {
            return None;
        }
        // SAFETY: p is a NUL-terminated string allocated by MPFR.
        let s = unsafe { CStr::from_ptr(p) }.to_string_lossy().into_owned();
        // SAFETY: p came from mpfr_get_str and is freed exactly once.
        unsafe { mpfr_free_str(p) };
        let (neg, digits) = match s.strip_prefix('-') {
            Some(d) => (true, d.to_string()),
            None => (false, s),
        };
        if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
            return None;
        }
        Some((neg, digits, e as i64))
    }

    /// Scientific notation "d.ddd...e+E" with `n` significant digits, rounded
    /// in direction `rnd` (so the printed number is <= the value for Down and
    /// >= the value for Up). Zero prints as "0". None for NaN, Inf.
    pub fn to_sci(&self, n: usize, rnd: Rnd) -> Option<String> {
        if !self.is_finite() {
            return None;
        }
        if self.is_zero() {
            return Some("0".to_string());
        }
        let (neg, digits, e) = self.to_decimal_parts(n, rnd)?;
        // A rounded nonzero value can become zero only by underflow, which
        // the default MPFR exponent range makes unreachable in base 10 here;
        // all-zero digits are nevertheless handled as "0".
        if digits.bytes().all(|b| b == b'0') {
            return Some("0".to_string());
        }
        let (first, rest) = digits.split_at(1);
        let mut out = String::new();
        if neg {
            out.push('-');
        }
        out.push_str(first);
        if !rest.is_empty() {
            out.push('.');
            out.push_str(rest);
        }
        out.push_str(&format!("e{:+}", e - 1));
        Some(out)
    }
}

impl fmt::Debug for Float {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_nan() {
            return write!(f, "Float(NaN, prec={})", self.prec());
        }
        if self.is_inf() {
            let s = if self.sign() == Some(Ordering::Less) { "-Inf" } else { "+Inf" };
            return write!(f, "Float({}, prec={})", s, self.prec());
        }
        let lo = self.to_sci(25, Rnd::Down).unwrap_or_default();
        write!(f, "Float({} (rounded down), prec={})", lo, self.prec())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn struct_layout_matches_c() {
        // long + int (+4 padding) + long + pointer on LP64.
        assert_eq!(std::mem::size_of::<mpfr_struct>(), 32);
        assert_eq!(std::mem::align_of::<mpfr_struct>(), 8);
        let x = Float::new(77);
        assert_eq!(x.raw._mpfr_prec, 77);
        assert_eq!(x.prec(), 77);
        assert!(x.is_nan());
        // The size asserts above only restate the Rust declaration. These
        // read every field of values set by the C library, so a wrong field
        // order, width or offset would show: MPFR stores x = sign * 0.d *
        // 2^exp with the significand left-aligned in the limbs, the most
        // significant limb at index (prec-1)/64, and zero trailing bits.
        let one = Float::from_i64(1, 77, Rnd::Down);
        assert_eq!((one.raw._mpfr_prec, one.raw._mpfr_sign, one.raw._mpfr_exp), (77, 1, 1));
        let m = Float::from_str_radix10("-0.75", 77, Rnd::Down).unwrap();
        assert_eq!((m.raw._mpfr_sign, m.raw._mpfr_exp), (-1, 0));
        // SAFETY: a 77-bit number has two limbs, both initialised by MPFR.
        let (lo_limb, hi_limb) = unsafe { (*m.raw._mpfr_d, *m.raw._mpfr_d.add(1)) };
        assert_eq!((lo_limb, hi_limb), (0, 0xC000_0000_0000_0000)); // 0.11 binary
        let big = Float::from_i64(-(1i64 << 40) - 1, 77, Rnd::Down); // -(2^40 + 1)
        assert_eq!((big.raw._mpfr_sign, big.raw._mpfr_exp), (-1, 41));
        // SAFETY: as above.
        let hi_limb = unsafe { *big.raw._mpfr_d.add(1) };
        assert_eq!(hi_limb, 0x8000_0000_0080_0000); // 2^63 + 2^(63-40)
    }

    #[test]
    fn version_is_4() {
        assert!(mpfr_version().starts_with("4."), "{}", mpfr_version());
    }

    #[test]
    fn integers_exact_and_rounded() {
        let a = Float::from_i64(i64::MIN, 64, Rnd::Down);
        let b = Float::from_i64(i64::MIN, 64, Rnd::Up);
        assert_eq!(a.cmp_f(&b), Some(Ordering::Equal));
        // 7 at 2 bits: representable neighbours are 6 and 8.
        let d = Float::from_i64(7, 2, Rnd::Down);
        let u = Float::from_i64(7, 2, Rnd::Up);
        assert_eq!(d.cmp_f(&Float::from_i64(6, 64, Rnd::Down)), Some(Ordering::Equal));
        assert_eq!(u.cmp_f(&Float::from_i64(8, 64, Rnd::Down)), Some(Ordering::Equal));
        let m = Float::from_u64(u64::MAX, 64, Rnd::Down);
        assert_eq!(m.to_decimal_parts(20, Rnd::Down).unwrap().1, "18446744073709551615");
    }

    #[test]
    fn set_str_directed() {
        let d = Float::from_str_radix10("0.1", 53, Rnd::Down).unwrap();
        let u = Float::from_str_radix10("0.1", 53, Rnd::Up).unwrap();
        assert_eq!(d.cmp_f(&u), Some(Ordering::Less));
        let h = Float::from_str_radix10("0.5", 53, Rnd::Down).unwrap();
        let k = Float::from_str_radix10("0.5", 53, Rnd::Up).unwrap();
        assert_eq!(h.cmp_f(&k), Some(Ordering::Equal));
        assert!(Float::from_str_radix10("1e", 53, Rnd::Down).is_none());
        assert!(Float::from_str_radix10("3 ", 53, Rnd::Down).is_none());
    }

    #[test]
    fn pi_both_ways() {
        let d = Float::pi(128, Rnd::Down);
        let u = Float::pi(128, Rnd::Up);
        assert_eq!(d.cmp_f(&u), Some(Ordering::Less));
        assert!(d.to_sci(30, Rnd::Down).unwrap().starts_with("3.14159265358979323846264338"));
    }

    #[test]
    fn get_str_directed_and_format() {
        let third_d = Float::apply2(
            Fn2::Div,
            &Float::from_i64(1, 64, Rnd::Down),
            &Float::from_i64(3, 64, Rnd::Down),
            128,
            Rnd::Down,
        );
        assert_eq!(third_d.to_sci(5, Rnd::Down).unwrap(), "3.3333e-1");
        assert_eq!(third_d.to_sci(5, Rnd::Up).unwrap(), "3.3334e-1");
        let m = Float::from_i64(-2, 64, Rnd::Down);
        assert_eq!(m.to_sci(3, Rnd::Down).unwrap(), "-2.00e+0");
        assert_eq!(Float::from_i64(0, 64, Rnd::Down).to_sci(5, Rnd::Up).unwrap(), "0");
        assert!(Float::new(64).to_sci(5, Rnd::Up).is_none());
    }

    #[test]
    fn floor_ceil() {
        let x = Float::from_str_radix10("-2.5", 64, Rnd::Down).unwrap();
        assert_eq!(x.to_i64(Rnd::Down), Some(-3));
        assert_eq!(x.to_i64(Rnd::Up), Some(-2));
        assert_eq!(Float::new(64).to_i64(Rnd::Down), None);
        let big = Float::from_str_radix10("1e30", 128, Rnd::Down).unwrap();
        assert_eq!(big.to_i64(Rnd::Down), None);
    }

    #[test]
    fn nan_and_inf_detection() {
        let zero = Float::from_i64(0, 64, Rnd::Down);
        let one = Float::from_i64(1, 64, Rnd::Down);
        let inf = Float::apply2(Fn2::Div, &one, &zero, 64, Rnd::Up);
        assert!(inf.is_inf() && !inf.is_finite() && !inf.is_nan());
        let nan = Float::apply1(Fn1::Log, &Float::from_i64(-1, 64, Rnd::Down), 64, Rnd::Down);
        assert!(nan.is_nan() && nan.sign().is_none() && nan.cmp_f(&one).is_none());
        assert!(zero.is_zero() && zero.sign() == Some(Ordering::Equal));
        let negzero = Float::apply1(Fn1::Neg, &zero, 64, Rnd::Down);
        assert!(negzero.is_zero() && negzero.cmp_f(&zero) == Some(Ordering::Equal));
    }
}
