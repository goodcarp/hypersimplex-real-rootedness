#!/usr/bin/env python3
"""Check the sine-grid signs for a single hypersimplex. Python 3.8+.

    python3 check_grid.py              # Delta(3,6)
    python3 check_grid.py 4 9
    python3 check_grid.py 128 256 --quiet

This example reads no certificate files. Its only inputs are integers.
Exit codes are 0 for success, 1 for a failed or inconclusive check, and
2 for invalid arguments. All enclosures use integer arithmetic.
"""
import argparse
from fractions import Fraction
from math import comb
import sys


def numerator(k, n):
    """Count bounded compositions and multiply their series by (1-t)^n."""
    if k == 0:  # A point has dimension zero.
        return [1]
    # For 0 < k < n the polytope has dimension n-1. Its Ehrhart
    # numerator has degree at most n-1, so n counts suffice.
    w = [(-1)**i * comb(n, i) for i in range(n)]
    counts = []
    for d in range(n):
        # [z^(kd)] ((1-z^(d+1))/(1-z))^n
        counts.append(sum(w[i] * comb(k*d - i*(d+1) + n-1, n-1)
                          for i in range(k*d // (d+1) + 1)))
    h = [sum(w[i] * counts[j-i] for i in range(j+1)) for j in range(n)]
    while h[-1] == 0:
        h.pop()
    return h


# Throughout, (L,U) encloses a real number between L/S and U/S.
# Python // rounds down even for negative integers.
def ceildiv(a, b):
    return -((-a) // b)


def atan_inverse(q, S):
    """Alternating series for atan(1/q). The next term bounds the tail."""
    L = U = i = 0
    power = q
    while True:
        den = (2*i + 1) * power
        if den >= S:
            return (L-1, U) if i % 2 else (L, U+1)
        sign = (-1)**i
        L += (sign*S) // den
        U += ceildiv(sign*S, den)
        i += 1
        power *= q*q


def machin(S):
    a, b = atan_inverse(5, S)
    c, d = atan_inverse(239, S)
    return 16*a - 4*d, 16*b - 4*c


def sine(p, q, pi, S):
    """Enclose sin(pi*p/q) for 0 < p < q, reflecting into [0,pi/2]."""
    p = min(p, q-p)
    if 2*p == q:
        return S, S
    if 6*p == q:
        return S//2, S//2
    a, b = p*pi[0] // q, ceildiv(p*pi[1], q)
    # a/S and b/S bound the angle. The next positive term magnitude
    # is the current one times angle^2 / ((2i+2)(2i+3)).
    lo = L = a
    hi = U = b
    i = 0
    while True:
        den = S*S * (2*i+2) * (2*i+3)
        lo, hi = lo*a*a // den, ceildiv(hi*b*b, den)
        i += 1
        if hi <= 1:  # The alternating terms decrease on [0,pi/2].
            return (L-hi, U) if i % 2 else (L, U+hi)
        if i % 2:
            L, U = L-hi, U-lo
        else:
            L, U = L+lo, U+hi


def horner(h, a, b, S):
    """Bound H(-y) given 0 <= a/S <= y <= b/S."""
    L = U = 0
    for c in reversed(h):
        low = L * (a if L >= 0 else b)
        high = U * (b if U >= 0 else a)
        L, U = c*S - ceildiv(high, S), c*S - low // S
    return L, U


def check_nodes(k, n, h, bits):
    D = len(h)-1
    S = 1 << bits
    pi = machin(S)
    rev = h[::-1]
    rows = []
    for j in range(1, D):
        # x_j = (sin(pi*j/n) / sin(pi*(j/n + 1/k)))^k.
        # With x_j > 1, evaluate the reversed polynomial at -1/x_j.
        # H(-x) = (-x)^D H_rev(-1/x), so only the parity of D matters.
        p, q = j*k, k*n
        reverse = 2*p + n > q
        if 2*p + n == q:
            a = b = S
        else:
            A, B = sine(p, q, pi, S), sine(p+n, q, pi, S)
            if reverse:
                A, B = B, A
            if min(A[0], B[0]) <= 0:
                return None, j
            a = (S * A[0]**k) // B[1]**k
            b = ceildiv(S * A[1]**k, B[0]**k)
        L, U = horner(rev if reverse else h, a, b, S)
        if reverse and D % 2:
            L, U = -U, -L
        if L <= 0 <= U:
            return None, j
        sign = 1 if L > 0 else -1
        if sign != (-1)**j:
            raise ArithmeticError(f"wrong sign at j={j}, certified {sign:+d}")
        detail = ""
        if a == b and L == U and a > 0 and n <= 16:
            x, value = Fraction(a, S), Fraction(L, S)
            if reverse:
                x = 1/x
                value *= x**D
            detail = f"    x = {x}, H(-x) = {value}"
        rows.append(f"{j:5d}   {'+' if sign > 0 else '-'}{detail}")
    return rows, None


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("k", type=int, nargs="?")
    parser.add_argument("n", type=int, nargs="?")
    parser.add_argument("--quiet", action="store_true", help="print only the verdict")
    parser.add_argument("--bits", type=int, help="use a fixed precision of at least 8 bits")
    args = parser.parse_args()
    k, n = args.k, args.n
    if k is None and n is None:
        k, n = 3, 6
    if k is None or n is None or n < 1 or not 0 <= k <= n:
        parser.error("supply k n with n >= 1 and 0 <= k <= n, or omit both")
    if args.bits is not None and args.bits < 8:
        parser.error("--bits must be at least 8")
    label = f"Delta({k},{n})"
    k = min(k, n-k)
    h = numerator(k, n)
    D = len(h)-1
    expected = n-ceildiv(n, k) if k else 0
    if D != expected or h[0] != 1 or h[-1] <= 0:
        raise ArithmeticError("degree, constant term, or leading coefficient failed")
    if not args.quiet:
        print(f"{label}    reduced rank {k}    degree {D}")
        if n <= 16:
            print("Coefficients in ascending order", h)
    if D == 0:
        print(f"PASS {label}    H = 1")
        return
    if (k, n) == (2, 4):
        if h != [1, 2, 1]:
            raise ArithmeticError("exceptional polynomial failed")
        print(f"PASS {label}    H = (1+t)^2, double root at -1, no strict alternation")
        return
    for bits in ([args.bits] if args.bits else [64, 128, 256, 512, 1024, 2048, 4096]):
        rows, unresolved = check_nodes(k, n, h, bits)
        if rows is not None:
            break
    else:
        raise ArithmeticError(f"inconclusive at j={unresolved} with {bits} bits. "
                              "Increase --bits.")
    if not args.quiet:
        print("    j   sign of H(-x)")
        print("    0   +    x = 0")
        for row in rows:
            print(row)
        print(f"{D:5d}   {'-' if D % 2 else '+'}    as x tends to infinity")
    print(f"PASS {label}    {D-1} interior signs at {bits} bits, "
          f"{D} simple negative roots")


if __name__ == "__main__":
    try:
        main()
    except ArithmeticError as error:
        print("CHECK FAILED:", error, file=sys.stderr)
        sys.exit(1)
