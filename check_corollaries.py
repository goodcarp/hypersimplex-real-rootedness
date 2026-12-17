#!/usr/bin/env python3
"""Exact finite checks for Two limit laws for the hypersimplex.

Python 3.8+, no packages. Keep check_grid.py beside this script.
python3 -B check_corollaries.py
The defaults check every reduced pair through n=64 directly, all moment
bounds through n=256 by Eulerian numbers, and enumerate all words through n=9.
These are finite regression tests. They cannot certify a limit or priority.
"""
from fractions import Fraction as Q
from itertools import product
from math import comb
from collections import Counter
import argparse
from check_grid import numerator, check_nodes

def moments(h):
    total = sum(h)
    mean = Q(sum(j*x for j,x in enumerate(h)), total)
    return mean, Q(sum(j*j*x for j,x in enumerate(h)), total) - mean**2

def inserted(counts):
    # Use the factors of the barred-word polynomial in nondecreasing order.
    shifts = sorted(b for t in counts for b in range(t))[1:]
    h = [1]
    for r, b in enumerate(shifts, 1):
        a = [0]*(len(h)+1)
        for j, u in enumerate(h):
            assert r-b-j >= 0
            a[j] += (b+j)*u
            a[j+1] += (r-b-j)*u
        h = a if a[-1] else a[:-1]
    return h

def check_words(k, n, h):
    groups = {}
    # Fix the first letter at the maximum to remove the k choices of origin.
    for tail in product(range(k), repeat=n-1):
        w = (k-1,) + tail
        t = tuple(w.count(a) for a in range(k))
        groups.setdefault(t, Counter())[sum(x>y for x,y in zip(w,w[1:]))] += 1
    agg = [0]*n
    for t, dist in groups.items():
        f = inserted(t)
        assert max(dist) == len(f)-1
        assert all(dist[j]*sum(f) == z*sum(dist.values()) for j,z in enumerate(f))
        shifts = sorted(b for m in t for b in range(m))[1:]
        a = Q(sum(shifts),n-1)
        v = Q(n,12)-sum((b-a)**2 for b in shifts)/((n-1)*(n-2))
        assert moments(f) == (Q(n,2)-a,v)
        occ = [j for j,m in enumerate(t) if m]
        if all(t[a] > b-a for a,b in zip(occ,occ[1:]+[occ[0]+k])):
            for j,z in dist.items():
                agg[j] += z
    assert agg == h+[0]*(n-len(h))
    return len(groups), k**(n-1)

def main(direct, through, words):
    pairs = signs = tested = contents = allwords = 0
    # E(r,j) is the number of permutations of r letters with j descents.
    rows = [[1]]
    for r in range(1,through):
        prev = [0]+rows[-1]+[0]
        rows.append([(j+1)*prev[j+1]+(r-j)*prev[j] for j in range(r)])
    def E(r,j):
        return rows[r][j] if 0 <= j < r else 0
    for n in range(4,through+1):
        for k in range(2,n//2+1):
            pairs += 1
            S = E(n-1,k-1)
            U, B, C = E(n-2,k-2), E(n-3,k-2), E(n-3,k-3)
            assert U == (k-1)*B+(n-k)*C
            r1 = Q(E(n-2,k-1)-U,S)
            r2 = Q(E(n-3,k-1)-2*B+C,S)
            assert k*r1 == 1-Q(n*U,S)
            assert k*k*r2 == 1-Q(2*n*U+n*(B-n*C),S)
            assert 0 <= r1 <= Q(1,k) and r2 <= r1*r1
            assert 0 < Q((n-1)*U,S) <= Q(4*k*k,n*n)
            b = Q(n-2*k,2)
            mu, v = Q(n-2,2)-b*r1, Q(n,12)*(1-r2)+b*b*(r2-r1*r1)
            mu0,v0 = Q(n*(k-1),2*k), Q(n*(k*k-1),12*k*k)
            assert 0 <= mu-mu0 <= Q(1,3)
            assert -1 < v-v0 <= Q(1,n-1)
            if n <= direct:
                h = numerator(k,n)
                assert len(h)-1 == n-(n+k-1)//k
                assert sum(h) == S and moments(h) == (mu,v)
                if (k,n)==(2,4):
                    assert h == [1,2,1]
                else:
                    assert check_nodes(k,n,h,256)[1] is None
                    signs += len(h)-2
                tested += 1
                if n <= words:
                    a,c = check_words(k,n,h)
                    contents += a
                    allwords += c
    print(f'Integer Eulerian recurrence and rational bounds: {pairs} pairs through n={through}')
    print(f'Direct Ehrhart comparisons: {tested} pairs through n={direct}, {signs} strict signs plus the octahedron')
    print(f'Normalized words: {allwords} through n={words}, {contents} fixed-content comparisons')
    print('All checks passed.')

if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O so assertions are enabled.')
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--direct', type=int, default=64)
    p.add_argument('--through', type=int, default=256)
    p.add_argument('--words', type=int, default=9)
    a = p.parse_args()
    if not 4 <= a.words <= a.direct <= a.through:
        p.error('require 4 <= words <= direct <= through')
    main(a.direct, a.through, a.words)
