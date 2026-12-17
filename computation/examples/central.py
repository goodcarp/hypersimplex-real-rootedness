"""Check one central sign directly from the lattice counts, without the section sum.

Only the last step (the normalized size of the term) needs python-flint.
For n = 2k and j = k-1 the grid point is x_j = 1.  The two principal
roots contribute (up to sign) 2 / [k (2 sin(pi/n))**n] to S(1).
Thus m_j = (-1)**j (k / 2) H(-1) sin(pi/n)**n.
"""
from math import comb

k = 128
n = 2*k
j = k-1
D = n-2

# E(m) counts lattice points in the m-th dilate, by inclusion-exclusion.
# Products and sums are over integers.  Choosing too many items gives zero.
E = [sum((-1)**q * comb(n, q) * comb((k-q)*m+n-q-1, n-1)
         for q in range(k)) for m in range(D+1)]
# Multiply the count series by (1-z)**n through the known degree D.
H = [sum((-1)**q * comb(n, q) * E[m-q] for q in range(m+1))
     for m in range(D+1)]
h = sum(H[::2]) - sum(H[1::2])
if H != H[::-1] or (-1)**j*h <= 0:
    raise SystemExit("Central symmetry or sign check failed.")
print("The sign is correct.  H(-1) =", h)

try:
    from flint import arb, fmpq, ctx
except ImportError:
    print("Install python-flint to enclose the normalized magnitude as well.")
else:
    ctx.prec = 240
    m = (-1)**j * (k//2) * h * arb.sin_pi_fmpq(fmpq(1, n))**n
    print("m_127 =", m)
    if not (arb("1.3179996927871364e-34") < m < arb("1.3179996927871365e-34")):
        raise SystemExit("The enclosure is outside the recorded interval.")
