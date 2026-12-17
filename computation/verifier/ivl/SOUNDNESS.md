# ivl: soundness statement

This file says what the crate promises, why each operation keeps the promise,
and what is not covered.

## 1. The contract

1. ENCLOSURE. Every operation returns an interval that contains the exact real
   result for every choice of reals in the input intervals, at any precision.
2. UNDEFINED. When no enclosure can be given (a function undefined or
   unbounded somewhere on the input, an MPFR overflow, a branch that cannot be
   decided), the result is UNDEFINED, never a guess. Every operation on an
   UNDEFINED input returns UNDEFINED.
3. DEFINITE PREDICATES. `a.lt(b)` is true iff a.hi < b.lo, `a.gt(b)` iff
   a.lo > b.hi, `x.excludes_zero()` iff x.lo > 0 or x.hi < 0. Each is false
   when either argument is UNDEFINED, and false both ways on intervals that
   overlap or touch. `is_finite()` is false exactly on UNDEFINED.
4. ONE EXCEPTION, BY DESIGN: `contains_zero()` is a possibility test ("might
   the value be 0?") and is TRUE on UNDEFINED, as in Arb. Use it only negated:
   `!x.contains_zero()` (equal to `x.excludes_zero()`) proves x != 0. A TRUE
   answer is never evidence (not that 0 is in a range, not that a root
   exists): it is true for every wide enclosure and for UNDEFINED.
5. INVARIANT. A defined interval has finite MPFR endpoints lo <= hi at exactly
   its precision. Every constructor and operation builds its result through
   one gate, `Interval::from_ends`, which rounds a lower bound Down and an
   upper bound Up to that precision and returns UNDEFINED for a missing, NaN
   or infinite bound or for lo > hi. So no NaN or infinity can become an
   endpoint.

What the argument rests on:

- MPFR 4.2.2: every function called is correctly rounded in the requested
  direction (RNDD = 3, RNDU = 2), including mpfr_set_str, mpfr_get_str,
  mpfr_digamma and mpfr_lngamma. MPFR is trusted, not re-verified.
- The hand-written binding (`src/mpfr.rs`, the only module with `unsafe`) on
  an LP64 platform. Its extern signatures follow mpfr.h, and the struct layout is checked
  at run time by reading every field of values set by the C library.
- The monotonicity or case analysis of each operation, below.

## 2. Each operation, and why it encloses

"D" is rounded down, "U" rounded up; each is one correctly rounded MPFR call
unless stated otherwise.

Construction

- `from_i64`, `from_u64`: [n D, n U] (mpfr_set_si / mpfr_set_ui). The
  directed roundings bracket n.
- `from_ratio(p, q)`: p and q are exact in 64-bit MPFR numbers; then
  [p/q D, p/q U] from one division each way. q = 0 gives UNDEFINED.
- `from_decimal(s)`: the strict grammar
  `[+-]? (D+ ('.' D*)? | '.' D+) ([eE] [+-]? 0* D{1,9})?` is checked first
  (MPFR accepts more), then [mpfr_set_str(s) D, mpfr_set_str(s) U]. Overflow
  of the exponent range gives UNDEFINED (via the gate); underflow gives
  [0, smallest positive] or [-smallest positive, 0], which still encloses.
- `from_decimal_bounds(lo, hi)`: [lo D, hi U]; lo > hi as exact decimals is
  rejected before any rounding.
- `pi`, `factorial(n)`: [c D, c U] from mpfr_const_pi and mpfr_fac_ui.

Arithmetic

- `add`: x + y is increasing in both: [a.lo + b.lo D, a.hi + b.hi U].
- `sub`: increasing in x, decreasing in y: [a.lo - b.hi D, a.hi - b.lo U].
- `mul`: for fixed y, x*y is linear in x, and vice versa, so for every (x, y)
  in the box the value lies between the least and greatest of the four corner
  products. lo = least corner product D, hi = greatest corner product U. No
  sign table, so every sign pattern and signed zero is covered.
- `div`: UNDEFINED if the divisor contains 0 (signed zeros included). Else
  1/y is monotone on the divisor, x/y is monotone in each variable, and the
  same four-corner argument applies.
- `neg`: [-hi D, -lo U] (exact).
- `abs`: lo >= 0 identity; hi <= 0 negation; otherwise [0, max(-lo, hi) U],
  since |x| decreases to 0 then increases.
- `sqr` = `powi(2)`.
- `powi(n)`: n = 0 gives [1, 1]. Odd n > 0: increasing on R. Even n > 0:
  x^n = |x|^n, increasing in |x| = [m, M] from `abs`. n < 0: UNDEFINED if 0
  is in x; otherwise even n is decreasing in |x| ([M^n D, m^n U]) and odd n is
  decreasing on each half-line ([hi^n D, lo^n U]).
- `powr(y)`: UNDEFINED if x.lo < 0; [1, 1] if y is the point 0; UNDEFINED if
  x.lo = 0 and not y.lo > 0. On what remains, x^y is monotone in x for each
  fixed y and monotone in y for each fixed x (exp(y log x), or constant 0 at
  x = 0), so the four corners, each D and U, give the extremes.
- `sqrt` (UNDEFINED if lo < 0), `exp`, `expm1`, `sinh`, `asinh`: increasing,
  [f(lo) D, f(hi) U].
- `atan`: increasing on R (derivative 1/(1+x^2) > 0), [atan(lo) D,
  atan(hi) U] with mpfr_atan. Defined for every finite input; its values lie
  in (-pi/2, pi/2), so no overflow.
- `log` (UNDEFINED if lo <= 0), `log1p` (UNDEFINED if lo <= -1): increasing.
- `cosh`: increasing for lo >= 0, decreasing for hi <= 0; if lo < 0 < hi the
  minimum is cosh(0) = 1 and the maximum is at the endpoint of larger |x|, so
  [1, max(cosh(lo) U, cosh(hi) U)].
- `sin`, `cos`: a point gives [f D, f U]. An endpoint of magnitude above 2^60
  gives [-1, 1]. Otherwise the range is attained at lo, at hi, or at a
  critical point m*pi/2 inside. U_lo and U_hi are interval enclosures of
  2 lo/pi and 2 hi/pi (computed with an ENCLOSURE of pi at 32 guard bits), so
  every integer m with lo <= m*pi/2 <= hi satisfies
  ceil(U_lo.lo) <= m <= floor(U_hi.hi): the candidate set is a superset at any
  number of guard bits. 4 or more candidates meet every residue mod 4 and give
  [-1, 1]; otherwise the result is the hull of the outward endpoint values and
  the +1 or -1 of each candidate.
- `lgamma`: UNDEFINED if lo <= 0. A point, or lo >= 2 (increasing there, since
  digamma(2) = 1 - gamma > 0 and digamma increases): [f(lo) D, f(hi) U]. For
  0 < lo < 2: if digamma(hi) U <= 0 it is decreasing, if digamma(lo) D >= 0 it
  is increasing (digamma is strictly increasing on (0, inf)). Otherwise, by
  CONVEXITY of log Gamma on (0, inf) ((log Gamma)'' = trigamma > 0): the
  maximum is at an endpoint, max(f(lo) U, f(hi) U); and every tangent line is
  below the graph, lgamma(x) >= lgamma(a) + digamma(a)(x - a) for a in
  {lo, hi}. Each tangent is evaluated over x in [lo, hi] in this interval
  arithmetic from point enclosures [g(a) D, g(a) U] of lgamma(a) and
  digamma(a), with x - a enclosed by [lo, hi] - [a, a]; the larger of the two
  lower endpoints is the lower bound.
- `max`, `min`: [max(a.lo, b.lo), max(a.hi, b.hi)] and
  [min(a.lo, b.lo), min(a.hi, b.hi)], exact copies, since x >= a.lo and
  y >= b.lo give max(x, y) >= max(a.lo, b.lo), and so on.
- `hull`: [min of the lo's, max of the hi's], exact.
- `lower`, `upper`: the endpoint as a point interval, exact.
- `midpoint`: (lower + upper) / 2 in this arithmetic, so an enclosure of the
  exact (lo + hi)/2.

Printing

- `to_decimal_string(n)`: lo printed with mpfr_get_str rounded Down, hi
  rounded Up, so the printed interval contains the binary one.
- `ivl-eval` prints max(50, floor(PREC*0.30103)+3) significant digits, which
  is at least ceil(PREC*log10(2))+2, so the printing slack is below a tenth of
  an ulp at every precision.

## 3. What is not covered

- MPFR is trusted, not verified: correct rounding of each function, and
  directed results near the overflow/underflow threshold (MPFR's BUGS file
  says exceptions "may be badly handled" there; that is near 2^(+-2^30),
  far from any certificate magnitude).
- Liveness: MPFR's BUGS file warns of possible infinite loops when an exact
  result is representable. None was seen in about 590,000 test
  requests; nothing in the crate guards against it.
- The unit tests use MPFR for the point values they compare against, so they
  check the range logic, not MPFR. Independence from MPFR comes only from a
  differential test against mpmath and Arb, which is not part of this archive
  (142,509 cases, no disagreement).
- sin and cos of a non-point interval with an endpoint above 2^60 give
  [-1, 1]: valid, but coarse (7 + 10 grossly loose cases at 128 bits).
- Overflow of MPFR's exponent range gives UNDEFINED, also where the function
  is bounded on the decimal input (exp, expm1, sinh, cosh of huge arguments).
- powr with a base containing 0 and y.lo <= 0 (other than y = 0 exactly) is
  UNDEFINED, although 0^0 = 1 by convention.
- `from_ratio` takes i64 numerator and denominator. Larger ratios:
  `from_decimal(p) / from_decimal(q)`.
- Platform: the binding assumes LP64 (C long = 64 bits), checked by a test.
- Precision is in [2, 2^20] bits; factorial is capped at n = 2^20.
- The certificate programs themselves are not part of this crate.
