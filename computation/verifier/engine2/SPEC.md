# The second sign program: specification

## 1. What is certified

Integers k >= 2 and n >= 2k. Put c = n/k, D = n - ceil(c).

The hypersimplex Delta_(k,n) = {x in [0,1]^n : x_1 + ... + x_n = k} has Ehrhart polynomial
E(t) = sum_(i=0)^(k-1) (-1)^i C(n,i) C((k-i)t - i + n - 1, n - 1), and sum_(t>=0) E(t) z^t = H(z)/(1-z)^n with H a
polynomial of degree D with integer coefficients (the h*-polynomial). Put S(x) = H(-x)/(1+x)^n for x > 0.

Root-sum formula, valid for every real x > 0 (kernel-checked: `lean/Hypersimplex/FormulaFAll.lean`):

    S(x) = sum_(q=0)^(k-1) (-1)^q * C(n,q)/(k-q) * sum over the k-q complex roots v of v^(k-q) = -x of v^q/(1-v)^n.

Grid: for j = 1, ..., D-1 put a_j = j*pi/n, b = pi/k, r_j = sin(a_j)/sin(a_j + b), x_j = r_j^k. (a_j + b < pi.)

Reference: ref_j = (2/k) * (sin(a_j + b)/sin(b))^n > 0. The two roots v = r_j e^(+-i b) of the section q = 0
contribute exactly (-1)^j * ref_j to S(x_j), because 1 - r_j e^(i b) = sin(b) e^(-i a_j)/sin(a_j + b)
(kernel-checked: `lean/Hypersimplex/GridSign.lean`).

Normalized value at node j:  m_j = (-1)^j * S(x_j) / ref_j.   So m_j = 1 + (everything else)/ref_j.

**The pair (k,n) is certified when a rigorous lower bound of m_j is positive for every j = 1, ..., D-1.**
That is the sign condition (G) of the proof at this pair.

The only pair with 2 <= k <= n/2 at which the condition is false is (k,n) = (2,4), where H = (1+x)^2 and
S(x_1) = 0. A correct program refuses it at every precision.

## 2. How a node is evaluated

Section q has l = k - q roots v = rho e^(i theta_h), rho = r_j^(k/l), theta_h = (2h+1) pi/l, h = 0, ..., l-1.
Roots h and l-1-h are complex conjugates; if l is odd, h = (l-1)/2 is the real root v = -rho.
For a root with 0 < theta < pi write A = 1 - rho cos(theta), B = rho sin(theta) > 0. Then
|1 - v|^2 = A^2 + B^2 = 1 - 2 rho cos(theta) + rho^2 and arg(1 - v) = -(pi/2 - atan(A/B)).
A conjugate pair contributes to m_j:

    (-1)^(q+j) * 2 * T * cos(phi),   T = C(n,q)/l * rho^q * |1 - v|^(-n) / ref_j,   phi = q*theta + n*(pi/2 - atan(A/B)).

The real root (l odd) contributes (-1)^(q+j) * C(n,q)/l * (-rho)^q * (1+rho)^(-n) / ref_j.
All of this is to be evaluated in interval arithmetic with outward rounding, working with logarithms of the
magnitudes where that avoids overflow (n is up to 4096 and C(n,q) is huge).

Skipping roots. For fixed rho, 1 - 2 rho cos(theta) + rho^2 increases with theta on [0, pi], so within a section
T decreases as the angle grows. Hence after the pairs h < h0 of a section have been evaluated, the roots not yet
evaluated (there are l - 2*h0 of them) contribute in absolute value at most (l - 2*h0) * T(theta_(h0)) to m_j.
A program may stop a section there and add that bound to the radius of m_j. It may skip a whole section the same
way (h0 = 0). No other way of skipping is allowed unless it is proved in the program's SOUNDNESS.md.

Precision. Start at 128 bits. A node whose lower bound is not positive is evaluated again at twice the
precision, up to 4096 bits. A pair with a node that is not certified at 4096 bits is reported as not certified.

## 3. Program

Rust, on the interval layer `verifier/ivl` (MPFR with directed rounding; no third-party crates; builds offline
with `cargo build --offline --release`).

    engine2 strip K0 K1 LO HI --out FILE.csv [--threads T]     every pair K0 <= k <= K1, LO*k <= n < HI*k
    engine2 pair k n [--verbose]                                one pair; --verbose prints the enclosure of every m_j
    engine2 selftest                                            built-in checks, exit 0 only if all pass

Output, one row per pair, appended as each pair finishes (a rerun skips pairs already present; a partial last
line is discarded):

    k,n,D,certified,margin_lo,margin_hi,margin_at_j,max_prec_bits,terms,seconds

`margin_lo` is a lower bound of min_j m_j rounded down; `margin_hi` is an upper bound of min_j m_j rounded up
(17 significant digits); `margin_at_j` is the node where the lower bound is least; `terms` counts the roots
evaluated. Rows of one file may be in any order; the program never writes two rows for one pair.
