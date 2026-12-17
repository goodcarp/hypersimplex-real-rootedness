#!/usr/bin/env python3
"""Numerical checks for 'Locating the zeros of hypersimplex h*-polynomials'.

Run with Python 3.8 or later. No packages or data files are needed.
The default run checks the products in Section 3 and the constants
in Section 7 by exact arithmetic. With --archive REPO, also reproduce
the table on page 30 by reading the archived MPFR lower endpoints.
That option does not rerun either grid-sign program.

Adapted from Alexander Carpenter's counting and density checks, 2026.
SPDX-License-Identifier: MIT
"""
import argparse
import csv
from decimal import Decimal
from fractions import Fraction as Q
from math import factorial, prod
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def comparison(k, i, reverse):
    n, a, b = 22*k, k*i, k*(i+int(reverse))
    sine = 1 - Q(10, 6)*Q(22+i+int(reverse), n)**2
    p = sine**(-k)*prod(Q(b, b+h)*(1+Q(h-1, n+a)) for h in range(1, k+1))
    q = prod((1-Q(h-1, b))/(1-Q(h, n+a)) for h in range(1, k+1))
    if not reverse and (i == 1 or (i == 2 and k >= 65)):
        loss = prod(Q(n+h, n-h) for h in range(b))
    else:
        d = 22 if reverse else i+1
        loss = 1/(1-n*Q(b, n+b-1)**d)
    require(0 < sine < 1 and 0 < p < 1 and 0 < q < 1 and loss > 0,
            ("invalid factor", k, i, reverse))
    return loss*(p/(1-p)+q/(1-q))


def counting():
    low = [(k, i) for k in range(5, 65) for i in range(1, 2+int(k >= 10))]
    mid = [(k, i) for k in range(65, 129) for i in range(1, 11) if 12*i < k]
    for group, reverse, size, limit in (
            (low, False, 115, Q(".30")),
            (mid, False, 480, Q(".31")),
            (mid, True, 480, Q(".057"))):
        bound, k, i = max((comparison(k, i, reverse), k, i) for k, i in group)
        require(len(group) == size and bound < limit, ("Section 3", k, i, bound))
        side = "reverse" if reverse else "forward"
        print(f"PASS  {size} {side} products, max at {(k,i)}, strictly below {limit}")


def exp_bounds(x):
    """Enclose exp(x) by its positive series through degree 39 and a geometric tail."""
    x = Q(x)
    require(0 <= x < 41, "exponential argument")
    lower = sum(x**j/factorial(j) for j in range(40))
    return lower, lower + x**40/factorial(40)/(1-x/41)


def density():
    # Use 333/106 < pi < 355/113. All decimal inputs are exact rationals.
    lo, hi = Q(333, 106), Q(355, 113)
    n, root, e = 57600, 240, Q("2.719")
    j2, j1 = Q(".09"), Q(".506")
    def lower(x):
        return exp_bounds(x)[0]
    def upper(x):
        return exp_bounds(x)[1]
    def p(x):
        return Q(".034") + x/2 + x*x/20

    # Saddle, entropy, and reserved variance.
    require(lower(1) > 2 and upper(1) < e, "e")
    require((1+Q(1,900))/(12*(1-Q(1,900))**2) < j2, "curvature")
    require(Q(1,2)+j2/15 <= j1 and Q(1,30)+j2/450 < Q(".034"), "real axis")
    require(lower((1-Q(".34")-Q(1,3000))*Q(15,2)) > 129, "saddle sum")
    require(16 < Q(n,3000) and j1/15 < Q(".34"), "saddle errors")
    require(lo/(2*e) > Q(".75")**2, "mean density")
    require(8*(Q(3,8)-2*j1/30)**2 > Q(".9") and (1+Q(1,3))**2 < 2,
            "complementary variance")

    # Signed angular sum, with a geometric majorant for every retained frequency.
    eta = j2/1800
    require(eta == Q(".00005"), "vertical Taylor error")
    require(hi/2*(Q(1,2)+2*j2/15)+j2*hi**2/900 < Q(".81"), "phase")
    require(1-Q(".81")**2/2 > Q(".67") and 1-eta*hi**2 > Q(".999"), "cosine")
    require(upper(Q(".011")*hi**2) < Q("1.12"), "first weight")
    require(lower(8*lo**2*(Q(1,18)-Q(".011"))) > 32, "geometric ratio")
    require(Q("1.12")*32/31 < Q("1.2") and Q("1.12")*33*32*hi/31**2 < 4,
            "zeroth and first moments")
    require(Q("1.12")/31 < Q(".037"), "other frequencies")
    require(Q(".75")*(Q(".67")*Q(".999")-Q(".037")) > Q(".47"), "gain")

    # Difference estimate and the two Gaussian integrals.
    require(18*49 < 900 and j1+3*j2/30 < Q(".52") and 9*j2/2 < Q(".41"),
            "local disk and derivative")
    require(Q(".52")**2/Q(".04")+Q(".41") < Q("7.2"), "square completion")
    require(upper(Q(".4")) < Q("1.5"), "logarithmic decay")
    rt2 = Q("1.415")
    require(hi/80 < Q(".199")**2 and rt2**2 > 2, "square roots")
    error = rt2*(Q(".52")*4*Q(".199")/2+Q(".41")*Q("1.2")/160)
    require(error < Q(".30"), "local error")

    # Polynomial majorant, exterior frequencies and unbounded line integral.
    require(Q(1,24)/(1-Q(1,36)) < Q(1,20), "coefficient sum")
    require(upper((1+p(Q(1)))*Q(n,n-1)) < 7, "Taylor tail")
    require(4+hi**2/n < Q("2.1")**2 and upper(p(Q(1,7))+Q(".2"))*Q(".7") < 1,
            "exterior frequencies")
    require(p(Q(".07")*rt2)-Q(".1") < -Q(".01"), "middle rate at one")
    require(Q(".07")**2*37 < 1 and Q(".07")*Q(".6") <= Q(".042") < Q(3,38),
            "middle disk and derivative")
    require(2*e*(Q(1,8)+(1+Q(1,n))/2) < 4, "inverse slope product")
    require(Q("6.1")**2 > 37 and upper(p(Q(".07")*Q("6.1"))+Q(".1"))*Q(4,6) < 1,
            "far rate")
    require(Q(3,30)*(Q("2.2")/root+Q(".75")+11*(Q(1,root)+Q("2.1")/4)) < 100,
            "integration factor")
    require(Q("1.2")*rt2*6 < 11 and Q(100*n*n+11,2**576) < Q(".001"), "tails")
    require(Q(".47")-Q(".30")-Q(".001") > Q(".16"), "signed lower bound")
    print("PASS  Section 7 scalar inequalities for the 0.16 bound")


def read_table(repo):
    folder = repo / "computation" / "data" / "engine2"
    cases = [
        ("ranks_2_5_below_64k.csv", 3, 5, 2, 22, 240, 8700, ".0528"),
        ("ranks_6_64_below_64k.csv", 6, 64, 2, 22, 41300, 20875380, "1.49e-17"),
        ("ranks_65_128_below_13k.csv", 65, 128, 2, 13, 67936, 50325792, "1.31e-34"),
        ("ranks_65_128_13k_to_22k.csv", 65, 128, 13, 22, 55584, 96223968, ".000128"),
    ]
    minima = []
    for name, first, last, left, right, size, expected, low in cases:
        wanted = {(k,n) for k in range(first, last+1) for n in range(left*k, right*k)}
        require(len(wanted) == size, name)
        nodes = 0
        entries = []
        with (folder/name).open(encoding="ascii", newline="") as stream:
            for r in csv.DictReader(stream):
                k, n = int(r["k"]), int(r["n"])
                if not (first <= k <= last and left*k <= n < right*k):
                    continue
                require((k,n) in wanted, ("duplicate", k, n))
                wanted.remove((k,n))
                d, j = n-(n+k-1)//k, int(r["margin_at_j"])
                lower = Decimal(r["margin_lo"])
                require(int(r["D"]) == d and 1 <= j < d and r["certified"] == "1"
                        and lower.is_finite() and lower > Decimal(low), (name, k, n))
                entries.append((lower, k, n, j))
                nodes += d-1
        require(not wanted and nodes == expected, (name, "coverage"))
        minima.append(min(entries))
        print(f"PASS  {size:,} archived pairs, {nodes:,} signs, minimum lower endpoint {min(entries)[0]}")
    require(min(minima)[1:] == (128, 256, 127), "smallest lower endpoint")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, help="root of the repository")
    args = parser.parse_args()
    counting()
    density()
    if args.archive:
        read_table(args.archive)
