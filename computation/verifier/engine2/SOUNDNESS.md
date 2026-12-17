# engine2: soundness statement

This file says what engine2 claims when it writes `certified = 1`, what the
claim rests on, where the direction of rounding matters and why it is right,
the proof of the skipping rules as implemented, and why several threads
cannot corrupt the output. Notation is that of `SPEC.md`. Code references
are to `src/eval.rs` (the evaluation), `src/fastcheck.rs` (one-sided skip
decisions), `src/output.rs` (the file) and `src/main.rs` (threads). It
describes version 0.2.0.

## 1. The claim

For a pair (k, n) with k >= 2 and n >= 2k, `certified = 1` means: for every
node j = 1, ..., D-1 the program computed an interval M_j that contains the
real number m_j = (-1)^j S(x_j)/ref_j, and the lower end of M_j is strictly
positive (`m.gt(&zero)`, a definite comparison: lo > 0). Hence m_j > 0 at
every node, which is condition (G) at the pair.

The row also states:

- `margin_lo`: the least lower end over the nodes, printed rounded down, so
  margin_lo <= min_j lo(M_j) <= min_j m_j. If some node's enclosure is
  UNDEFINED, no finite lower bound is known and `-inf` is printed.
- `margin_hi`: the least upper end over the nodes whose enclosure is
  defined, printed rounded up. Since min_j m_j <= m_j <= hi(M_j) for every
  such j, min_j m_j <= margin_hi. `inf` if no node has a defined enclosure.
- `margin_at_j`: the node with the least lower end (first one on ties), or
  the first node with an UNDEFINED enclosure.
- `max_prec_bits`, `terms`, `seconds`: bookkeeping, not part of the claim.

A pair with a node whose lower end is not positive at 4096 bits is written
with `certified = 0`. The program never turns "could not decide" into a
certificate: every failure (an UNDEFINED interval anywhere, a comparison that
cannot be decided) leaves the lower end of M_j not provably positive.
An UNDEFINED node enclosure is not certified (`gt` is false on UNDEFINED),
is escalated like any other, and in the end gives certified = 0 and
margin_lo = -inf (`eval::Margins`); it never stops the program. `output::row`
writes certified = 1 only together with a finite margin_lo, and a row
always has certified = 1 exactly when margin_lo > 0, a rule the resume check
enforces.

## 2. What the claim rests on

1. The mathematics of SPEC.md section 1, used as given:
   - the root-sum formula for every real x > 0
     (`lean/Hypersimplex/FormulaFAll.lean`, `rootSum_eq_S`, `rootSum_grid`);
   - the principal pair: for q = 0 the two roots v = r_j e^(+-i b) give
     (1/k)((1-v)^(-n) + (1-conj v)^(-n)) = (2/k)(-1)^j (sin(a_j+b)/sin b)^n
     = (-1)^j ref_j (`GridSign.lean`, `conj_pair_sum` with phi = a_j,
     alpha = b, n a_j = j pi; `grid_principal_pair`).
   The program's selftest checks the formulas numerically.
2. The interval layer `ivl` and its contract (`ivl/SOUNDNESS.md` section 1):
   every operation returns an enclosure or UNDEFINED; UNDEFINED propagates;
   `lt`, `gt` are definite (hi < lo); `encloses` and `min` are exact.
   The program uses: `from_i64`, `from_ratio`, `pi`, `zero`, `one`, `+ - * /`,
   `neg`, `sqr`, `powi`, `exp`, `log`, `atan` (added for this program), `sin`
   and `cos` of point intervals, `lower`, `upper`, `hull`, `min`, `lt`, `gt`.
3. MPFR 4.2.2: every function called is correctly rounded in the direction
   asked for (exp, log, sin, cos, atan, add, sub, mul, div, pow_si,
   const_pi, set_si, get_str). `fastcheck.rs` calls MPFR through
   `ivl::Float::apply1` and `apply2` directly (one correctly rounded call
   each, direction chosen by the caller); section 5 argues each direction.
4. MPFR built thread-safe (thread-local caches, flags and exponent range).
   The program asks MPFR (`mpfr_buildopt_tls_p`, `src/tls.rs`, the only
   `unsafe` code in the crate) and refuses `--threads` above 1 otherwise. The
   installed library answers 1.
5. MPFR's exponent range (about 2^(+-2^30)) is never left. If it were, ivl
   would return UNDEFINED (no certificate) and `fastcheck` would see a
   non-finite number (no skip). So leaving the range cannot cause a false
   certificate.
6. Rust's standard library: threads, `Mutex`, atomics, `File` in append mode,
   `File::try_lock`.

## 3. The evaluation, quantity by quantity

All of this is in `eval.rs`. Each line names the identity used; each
operation is an ivl operation, so each result encloses the exact value of the
formula applied to every choice of reals in its inputs.

Constants of the pair (`Tables::new`, at the working precision p):

- pi: `Interval::pi(p)`, [pi D, pi U].
- Rationals k/l, j/n, (jk+n)/(nk), (2h+1)/(2l), (2h+1)/l, (2(2h+1)q + n l)/(2l),
  2/k, n/2: `from_ratio` (numerator and denominator exact in 64 bits, one
  division each way). Every numerator is below 2^40 for n <= 2^20.
- Angles: the products pi * rational are outward; so a_j = j pi/n,
  a_j + b = (jk + n) pi/(nk), b = pi/k, theta_h/2, theta_h and
  phase0 = q theta_h + n pi/2 = pi (2(2h+1)q + n l)/(2l) are enclosed.
- sin of these intervals: `sin_lip`. For x in [lo, hi],
  |sin x - sin lo| <= |x - lo| <= hi - lo, so
  sin x is in sin(lo) + [-(hi - lo), hi - lo]. sin(lo) is ivl's sin of the
  point lo; hi - lo is enclosed by an outward subtraction of the endpoint
  points and its upper end W is used, so [-W, W] contains [-(hi-lo), hi-lo].
  `cos_lip` is the same with cos. (ivl's own sin and cos of an interval are
  also sound; the Lipschitz form is used because it is cheaper.)
- c_h = 1 - cos(theta_h) = 2 sin^2(theta_h/2): `s.sqr()` added to itself
  (doubling is exact). No cancellation for small theta. For the real root
  theta = pi, c = 2 exactly.
- Binomials: C(n,0) = 1 and C(n,q) = C(n,q-1) (n-q+1)/q. Each step multiplies
  an enclosure by the exact integer n-q+1 and divides by the exact integer q,
  both outward, so by induction the interval encloses C(n,q). Then
  w_q = log(enclosure of C(n,q)) - log(l) encloses log(C(n,q)/l).
- The reference: log ref_j = log(2/k) + n (log sin(a_j+b) - log sin b) is
  computed as log_ref0 + n * log sin(a_j+b) with
  log_ref0 = log(2/k) - n log sin b. log is UNDEFINED unless the lower end of
  its argument is positive, so a sine enclosure that touches 0 makes
  everything UNDEFINED (no certificate).
- tau = 2^-(p - 24 + ceil(log2 k) + 2): `powi` of the point 2 with a
  negative exponent, an exact power of two at every precision. log tau is
  enclosed by log(2) * (exponent).

Per node (`node_logs`): log r_j = log sin a_j - log sin(a_j + b); x_j < 1 is
recorded as proved only if the enclosure of log r_j lies below 0
(`lt(zero)`), x_j > 1 only if it lies above 0.

Per section q at the node (`sec_vals`):

- lambda = (k/l) log r_j encloses log rho with rho = r_j^(k/l).
- rho = exp(lambda); e1 = rho - 1; e1sq = e1.sqr() (never negative);
  g = w_q - log ref_j + q lambda encloses log(C(n,q)/l) + q log rho - log ref_j.

Per root group h (`log_t`, `pair_value`), with v = rho e^(i theta):

- |1 - v|^2 = 1 - 2 rho cos(theta) + rho^2 = (1 - rho)^2 + 2 rho (1 - cos theta)
  (expand (1 - rho)^2 = 1 - 2 rho + rho^2 and 2 rho (1 - cos theta)
  = 2 rho - 2 rho cos theta). Computed as e1sq + u + u with u = rho c_h. Every
  term is nonnegative, so there is no cancellation.
- log T = g - (n/2) log|1 - v|^2 encloses
  log(C(n,q)/l * rho^q * |1 - v|^(-n) / ref_j) = log T(theta).
- A = 1 - rho cos(theta) = (1 - rho) + rho (1 - cos theta) = u - e1;
  B = rho sin(theta). For 0 < theta < pi, B > 0, and the division A/B is
  defined (ivl returns UNDEFINED if the divisor enclosure touches 0).
- arg(1 - v): 1 - v = A - iB with B > 0, so arg(1 - v) = -atan2(B, A)
  = -(pi/2 - atan(A/B)) for every real A. Then
  v^q/(1 - v)^n = rho^q |1 - v|^(-n) e^(i phi) with
  phi = q theta + n (pi/2 - atan(A/B)) = phase0 - n atan(A/B), enclosed.
- The pair (v, conj v) contributes 2 Re to the section sum, so to m_j:
  (-1)^(q+j) * 2 T cos(phi). Computed as exp(log T + log 2) * cos_lip(phi),
  then added or subtracted according to the parity of q + j.
- The real root (l odd, theta = pi, v = -rho): (-1)^q C(n,q)/l (-rho)^q
  (1 + rho)^(-n) / ref_j times (-1)^j is (-1)^j T(pi), since (-1)^q (-1)^q = 1;
  and with c = 2, e1sq + 4 rho = (1 + rho)^2, so the same log T formula gives
  T(pi). Computed as exp(log T), added for even j, subtracted for odd j.

The node value (`eval_node_opts`): M_j = 1 + acc + [-R, R], where acc is the
sum of the evaluated contributions (every root except the principal pair),
1 is the principal pair exactly (section 2 item 1), and R = skips * tau
(an exact product of a small integer and a power of two). Section 4 proves
that the roots not evaluated contribute at most R in absolute value. So
M_j contains m_j.

Precision escalation (`eval_pair`): node j is first evaluated at 128 bits;
if its lower end is not proved positive it is evaluated again, from scratch
with tables built at the new precision, at 256, 512, 1024, 2048 and 4096
bits. Each evaluation is a valid enclosure on its own, so the node is
certified as soon as one of them has a positive lower end. The enclosure
reported is the last one computed for the node.

## 4. The skipping rules as implemented, with proofs

Fix a node j and a section q (l = k - q roots, all of modulus rho, angles
theta_h = (2h+1) pi/l, h = 0..l-1). Write T(theta) = C(n,q)/l rho^q
|1 - rho e^(i theta)|^(-n) / ref_j. Each root v of the section contributes a
complex number of modulus T(arg v) to the section's part of m_j (times a
sign), and the conjugate roots h and l-1-h together contribute a real number.

### Rule A (SPEC section 2): stopping a section

Lemma A. Let 0 <= h0 <= (l-1)/2. The roots with index h0 <= h <= l-1-h0
(there are l - 2 h0 of them) contribute together at most (l - 2 h0) T(theta_h0)
in absolute value.

Proof. |1 - rho e^(i theta)|^2 = 1 - 2 rho cos(theta) + rho^2 is unchanged
by theta -> 2 pi - theta and, for fixed rho > 0, nondecreasing in theta on
[0, pi], since cos is decreasing there. The angles theta_h for
h0 <= h <= l-1-h0 lie in [theta_h0, 2 pi - theta_h0], so each such root has
|1 - v| >= |1 - v_h0| and hence modulus T(theta_h) <= T(theta_h0). There are
l - 2 h0 of them; their sum is real (conjugate pairs plus possibly the real
root), so its absolute value is at most (l - 2 h0) T(theta_h0). QED.

Implementation. Before evaluating group h of section q (for q = 0, from
h = 1, since the principal pair h = 0 is the exact 1), the program computes
an enclosure L of log T(theta_h) and tests
`(L + log(l - 2h)).lt(log tau)`, which is true only if the upper end of the
left side is below the lower end of the enclosure of log tau. Then
(l - 2h) T(theta_h) < tau, so by Lemma A the roots not evaluated in this
section contribute less than tau, and the program adds tau to R and stops the
section. With h = 0 the whole section is skipped; the decision uses exp and
log only (c_h comes from a table), no atan and no cosine of phi.

For q >= 1 and h = 0 the same test is first made with a one-sided upper bound
of log T(theta_0) (`fastcheck::first_root`, section 5) instead of the interval
L. If that bound plus an upper bound of log l is below the lower end of
log tau, then (l) T(theta_0) < tau, which is exactly the hypothesis of Lemma A
with h0 = 0. If the one-sided test does not succeed, the interval path runs
as above.

### Rule B: skipping all remaining sections at once (the tail rule)

This rule is not in SPEC.md; it is proved here, as SPEC.md section 2
requires.

Setting. Section q' has l' = k - q' roots of modulus rho_q' = x^(1/l') with
x = x_j = r_j^k, at angles theta in [pi/l', 2 pi - pi/l']. Fix q with
1 <= q <= k-2 and put l = k - q, s = sin(pi/(2l)).

Lemma B1. For q' >= q and every root v of section q':
(a) |1 - v|^2 >= G(rho_q') where G(t) = (1 - t)^2 + 4 t s^2;
(b) |1 - v|^2 = rho_q'^2 |1 - sigma e^(i theta)|^2 >= rho_q'^2 G(sigma_q') with
    sigma_q' = 1/rho_q';
(c) G(t) >= sin^2(pi/l) for every t > 0.

Proof. |1 - t e^(i theta)|^2 = (1 - t)^2 + 4 t sin^2(theta/2), and
theta/2 lies in [pi/(2l'), pi - pi/(2l')] with pi/(2l') >= pi/(2l) because
l' <= l, so sin^2(theta/2) >= s^2. This gives (a), and (b) after writing
1 - rho e^(i theta) = rho e^(i theta) (sigma e^(-i theta) - 1) and taking
moduli (the conjugate angle gives the same value). For (c): with
4 s^2 = 2 (1 - cos(pi/l)), G(t) = t^2 - 2 t cos(pi/l) + 1, whose least value
over all real t is 1 - cos^2(pi/l) = sin^2(pi/l). QED.

Lemma B2. G is decreasing on (0, cos(pi/l)].

Proof. G'(t) = 2 (t - cos(pi/l)) <= 0 there. QED.

Lemma B3 (monotone radii). If x < 1, rho_q' = x^(1/l') decreases as q'
grows (1/l' grows). If x > 1, sigma_q' = x^(-1/l') decreases as q' grows.

Define psi(q') = log C(n,q') + q' log rho_q' = log C(n,q') + (q'/l') log x
when x < 1, and psi(q') = log C(n,q') + (n - q') log sigma_q'
= log C(n,q') - ((n - q')/l') log x when x > 1.

Lemma B4 (increments). For q <= q' <= k-2 (so l' >= 2):
- x < 1: psi(q'+1) - psi(q') = log((n-q')/(q'+1)) + log x * k/(l'(l'-1))
  <= delta := log((n-q)/(q+1)) + log x * k/(l(l-1));
- x > 1: psi(q'+1) - psi(q') = log((n-q')/(q'+1)) - log x * (n-k)/(l'(l'-1))
  <= delta := log((n-q)/(q+1)) - log x * (n-k)/(l(l-1)).

Proof. C(n,q'+1)/C(n,q') = (n-q')/(q'+1), which decreases in q'. For x < 1:
(q'+1)/(l'-1) - q'/l' = (l'(q'+1) - q'(l'-1))/(l'(l'-1)) = (l' + q')/(l'(l'-1))
= k/(l'(l'-1)); since log x < 0 and l'(l'-1) <= l(l-1), this term is at most
log x * k/(l(l-1)). For x > 1: (n-q'-1)/(l'-1) - (n-q')/l'
= (l'(n-q'-1) - (n-q')(l'-1))/(l'(l'-1)) = (n - q' - l')/(l'(l'-1))
= (n-k)/(l'(l'-1)) > 0. It is multiplied by -log x < 0, so the term is
largest when (n-k)/(l'(l'-1)) is smallest, that is at the largest
l'(l'-1), which is l(l-1) at q' = q. QED.

Theorem B. Suppose x < 1 or x > 1 is proved, delta < 0, and either
(c)  x < 1 and rho_q <= cos(pi/l), or x > 1 and rho_q cos(pi/l) >= 1
     (that is, sigma_q <= cos(pi/l)); then put
     U = (k - q) l T_q(theta_0); or
(c') put U = (k - q) e^(psi(q)) sin(pi/l)^(-n) / ref_j.
Then all roots of all sections q, q+1, ..., k-1 together contribute at most
U to m_j in absolute value.

Proof. By B4 and delta < 0, psi is nonincreasing on [q, k-1], so
sum_(q'=q)^(k-1) e^(psi(q')) <= (k - q) e^(psi(q)). For x < 1 each root of
section q' has modulus C(n,q')/l' rho_q'^q' |1 - v|^(-n)/ref_j; summing over
the l' roots of the section gives at most C(n,q') rho_q'^q' Gmin^(-n/2)/ref_j
= e^(psi(q')) Gmin^(-n/2)/ref_j, where Gmin is a lower bound of |1 - v|^2
valid for all these roots. Under (c), by B3 rho_q' <= rho_q <= cos(pi/l), so
by B1(a) and B2 Gmin = G(rho_q) = |1 - v_(q,0)|^2 works; then
(k-q) e^(psi(q)) G(rho_q)^(-n/2)/ref_j = (k-q) l T_q(theta_0). Under (c'),
Gmin = sin^2(pi/l) by B1(c). For x > 1 the same with B1(b): each root's
modulus is at most C(n,q')/l' rho_q'^(q'-n) G(sigma_q')^(-n/2)/ref_j
= C(n,q')/l' sigma_q'^(n-q') G(sigma_q')^(-n/2)/ref_j, and under (c),
sigma_q' <= sigma_q <= cos(pi/l), so G(sigma_q') >= G(sigma_q) and
|1 - v_(q,0)|^2 = rho_q^2 G(sigma_q) gives T_q(theta_0)
= e^(psi(q)) G(sigma_q)^(-n/2)/(l ref_j). QED.

Implementation (`eval::tail_below_tau`, interval form, and
`fastcheck::tail_below_tau`, one-sided form). The rule is tried only right
after section q (q >= 1) was skipped at h = 0 by Rule A. It needs x < 1 or
x > 1 proved at the node, a proof that delta < 0 (interval: `delta.lt(0)`;
one-sided: an upper bound of delta below 0), then either (c) proved and
log U computed as log T_q(theta_0) + log((k-q) l), or (c') with
log U = g + log((k-q) l) - n log sin(pi/l) (x < 1) or the same minus
n lambda (x > 1); here g + log l = psi(q) - log ref_j for x < 1 and
g + log l - n lambda = psi(q) - log ref_j for x > 1, by the definition of g
in section 3. The rule fires only if log U < log tau is proved; then the
program adds ONE tau to R (the one already counted for section q) and stops
the node's loop over sections. The tables log((n-q)/(q+1)), k/(l(l-1)),
(n-k)/(l(l-1)), log((k-q) l) are per pair; cos(pi/l) = 1 - c_0 and
n log sin(pi/l) are computed with the h = 0 angle data.

### The radius

Each skip event (Rule A, or Rule A followed by Rule B) adds exactly tau to
R and accounts for a set of roots whose total is below tau in absolute value;
the sets are disjoint (a skipped section is never evaluated afterwards, a
stopped section is left). There is at most one event per section, so
R <= k tau <= 2^-(p - 22): about 1.2e-32 at 128 bits, below every margin the
first engine certified at 128 bits (the least is 3.8e-24).

### The record of the decisions, and how the selftest uses it

`eval_node_opts` can record every decision (`SkipEvent`): the section q, the
first root h0 not evaluated, the count of roots used in the bound, the
number that was compared with log tau (an interval, or the one-sided upper
bound), and for Rule B the branch ((c) or (c')), the side of x and delta as
bounded. The record is made from the very values the decision used;
recording changes nothing in the evaluation, and the strip and pair commands
do not record. The selftest (check 8) recomputes the hypotheses of every
recorded decision at 256 bits with formulas that share nothing with
`eval.rs` or `fastcheck.rs` (x_j as an integer power of r_j, rho_q as a real
power of x_j, |1 - v|^2 = 1 - 2 rho cos theta + rho^2 with ivl's interval
cosine, C(n,q) from factorials, ref_j by an integer power): the count is
l - 2 h0; the compared number is a bound of log((l - 2 h0) T(theta_h0)) (for
Rule B, of log U); the bound is below tau again; for Rule B the side of x,
delta < 0, psi(q') <= psi(q) for every q' > q, and condition (c) where it
was used; the sum of the moduli of the dropped roots is not above tau; and
the number of skips added to the radius equals the number of Rule A
decisions. A decision taken without its hypothesis (a count too small, a
missing delta test, a missing condition (c), a wrong term in U, a log tau
that does not match tau) fails these checks at every decision it affects,
not only where the dropped roots happen to be large.

## 5. The one-sided skip decision (`fastcheck.rs`), line by line

Purpose: an upper bound of log T(theta_0) of section q >= 1 with fewer MPFR
calls than the interval path, used only to decide Rule A at h = 0 and Rule B.
Each line is one correctly rounded MPFR call at FP = 64 bits; "Down" gives a
number <= the exact result of the operation on its inputs, "Up" one >=.
Inputs are endpoints of ivl enclosures: log r in [lr_lo, lr_hi], log ref_j
>= logref_lo, k/l in [a_lo, a_hi] with a_lo > 0, c_0 = 1 - cos(pi/l) >= c_lo > 0,
w_q <= w_hi, n/2 exact, q exact. The sign of log r is known (x < 1 or x > 1
proved), otherwise nothing is skipped this way.

1. lambda = (k/l) log r. For log r < 0 the product is least at
   (a_hi, lr_lo) and greatest at (a_lo, lr_hi); for log r > 0 at
   (a_lo, lr_lo) and (a_hi, lr_hi). lam_lo = that least product Down,
   lam_hi = that greatest product Up.
2. rho_lo = exp(lam_lo) Down, rho_hi = exp(lam_hi) Up (exp increasing).
3. |1 - rho| >= e_lo: for x < 1, rho <= rho_hi < 1 and 1 - rho >= 1 - rho_hi,
   computed Down; for x > 1, rho - 1 >= rho_lo - 1, computed Down. A
   nonpositive result is replaced by 0, which is still a lower bound of
   |1 - rho| and makes the next square valid.
4. e2_lo = e_lo * e_lo Down <= (1 - rho)^2 (both factors >= 0).
5. u_lo = rho_lo * c_lo Down <= rho c_0 (both positive);
   g2_lo = e2_lo + (u_lo + u_lo Down) Down <= (1 - rho)^2 + 2 rho c_0
   = |1 - v_0|^2. If g2_lo is not positive nothing is skipped.
6. lg_lo = log(g2_lo) Down <= log|1 - v_0|^2 (log increasing);
   nl_lo = (n/2) * lg_lo Down <= (n/2) log|1 - v_0|^2 (n/2 exact, positive).
7. qlam_hi = q * lam_hi Up >= q lambda (q >= 0).
8. g_hi = (w_hi - logref_lo Up) + qlam_hi, Up >= w_q - log ref_j + q lambda.
9. lt_hi = g_hi - nl_lo Up >= log T(theta_0).

Rule A: skip if lt_hi + (upper end of log l) Up < lower end of log tau,
compared exactly (`cmp_f`, which returns no answer for a NaN, read as "do
not skip"). Rule B, one-sided: logx_b is k * lr_hi Up (x < 1, an upper
bound of log x, negative) or k * lr_lo Down (x > 1, a lower bound, positive).
delta_hi = log((n-q)/(q+1))_hi + logx_b * coef_lo Up for x < 1 (log x <=
logx_b < 0 and coef >= coef_lo > 0 give log x * coef <= logx_b * coef_lo), and
log((n-q)/(q+1))_hi - (logx_b * coef_lo Down) Up for x > 1. Condition (c):
rho_hi < cos_lo (x < 1) or 1 < rho_lo * cos_lo Down with cos_lo > 0 (x > 1).
Bound (c): lt_hi + log((k-q)l)_hi Up. Bound (c'): g_hi + log((k-q)l)_hi Up
minus the lower end of n log sin(pi/l), Up, and for x > 1 minus
n * lam_lo Down, Up. Each is compared strictly with the lower end of log tau.
Any non-finite intermediate, or a sign that is not proved, means no skip.

The selftest (check 7) compares the one-sided bound with the interval
enclosure of log T(theta_0) at 3,290 sections (the bound is never below the
enclosure's lower end) and evaluates every root wherever a rule fired.

## 6. Threads and the output file

- No MPFR number crosses a thread. `ivl::Float` holds a raw pointer, so it is
  neither `Send` nor `Sync`, and neither is `Interval`; the compiler rejects
  any program that moves or shares one between threads. Each worker builds
  its own tables for each pair.
- MPFR's own global state (the cache of pi, flags, exponent range) is
  thread-local in a TLS build, which the program checks before starting more
  than one thread (`src/tls.rs`).
- What the threads share: the work list (read only), an atomic counter, a
  second atomic counter for progress messages, and the output file inside a
  `Mutex`. `fetch_add` hands out each index once, so within a run each pair
  is computed by exactly one thread and written at most once.
- Each row is formatted completely in the worker, then written with one
  `write_all` of the whole line (with its newline) while the mutex is held,
  then flushed. The file is opened in append mode, so every write lands at
  the current end of the file. Rows are complete lines in any order.
- At start the file is locked with an exclusive advisory lock
  (`File::try_lock`; a second engine2 on the same file refuses to run).
  Every complete line is then checked strictly (`output::check_row`): the
  header only on line 1, ten fields, plain unsigned integers, certified 0 or
  1, margins as this program prints them (or -inf / inf), D = n - ceil(n/k),
  1 <= margin_at_j <= D-1, max_prec_bits a power of two from 128 to 4096,
  margin_lo <= margin_hi, certified = 1 exactly when margin_lo > 0, and the
  pair inside the strip being run. A bad line or a pair that appears twice
  stops the program with an error before anything is written. A partial last
  line (an interrupted write) is cut off after these checks pass. Pairs
  already present are removed from the work list, so a rerun never writes a
  second row for a pair.
- The run record FILE.csv.meta gets one line per start: the strip, the
  SHA-256 of the running binary (`src/sha256.rs`, checked against the FIPS
  180-4 vectors), its version, the MPFR version and the thread count. A
  start with another strip is refused; a start with a binary or MPFR
  version other than the last recorded one, or on a file with rows but no
  record, is refused unless `--allow-new-binary` is given, and then the
  start line says so. This keeps rows of two binaries from being mixed
  without a trace. The record is bookkeeping: it is not part of any
  certificate.
- A worker that cannot write panics; the scope then ends the run. Rows
  already written are complete and valid. An UNDEFINED node enclosure no
  longer leads to a panic (section 1).

## 7. What is not covered

- MPFR is trusted, not verified, as in ivl. Selftest check 10 checks the
  rounding direction of each operation engine2 uses, not MPFR's correct
  rounding itself.
- The formulas of SPEC.md section 1 are taken from the Lean statements; this
  program does not re-prove them. Its tests check them numerically.
- Rules A and B are proved above by hand; the selftest only tries to
  falsify them and checks their hypotheses at the decisions it records,
  at 312 node evaluations, not at every decision of the long run.
- The comparison with the first sign table (`../../check_rows.py`) covers
  every pair. The first table holds lower bounds only, so it does not check
  engine2 from above.
- Termination and running time are not guaranteed by anything here.
- The advisory file lock protects only against other processes that also
  lock (other engine2 runs); it does not stop another program from writing
  the file.
