"""The exception, (k,n) = (2,4), by three ratios.

Lemma.  Let N = 2 * 3**6 * 5**19.  While one of

    7/1582031250,   11/1875,   13/5

times N is an integer, replace N by the first such product.
This stops after 4 steps, at N = 7 * 11**2 * 13.

The octahedron dilated by 0, 1 and 2 contains 1, 6 and 19 lattice points.
Its numerator is 1 + 2z + z**2, and its normalized volume is 4.
"""
from fractions import Fraction
from itertools import product

# Count the points with four coordinates from 0 to d and sum 2d.
a, b, c = [sum(sum(p) == 2*d for p in product(range(d+1), repeat=4))
           for d in range(3)]
N, steps = 2**a * 3**b * 5**c, 0
ratios = [Fraction(7, 1582031250), Fraction(11, 1875), Fraction(13, 5)]
while True:
    integers = [N*q for q in ratios if (N*q).denominator == 1]
    if not integers:
        break
    N, steps = integers[0], steps+1
if (N, steps) != (7 * 11**2 * 13, 4):
    raise SystemExit("The lemma fails.")
print("N =", N)
