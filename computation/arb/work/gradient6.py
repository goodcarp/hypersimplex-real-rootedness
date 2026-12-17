"""Enclose the normalized entropy gradient on closed parameter rectangles."""
from rational6 import require
from fractions import Fraction as F
from functools import lru_cache
from flint import arb, ctx, fmpq

ctx.prec = 100


def A(x):
    x = F(x)
    return arb(fmpq(x.numerator,x.denominator))


def interval(lo, hi):
    return lo.union(hi)


def g(x):
    if x == 0:
        return A(F(1,2))
    # Use the removable value as a rigorous one-sided enclosure when
    # the input lies within a few ulps of zero. |g'| is a variance <=1.
    if abs(x) < A(F(1,10**9)):
        return A(F(1,2)) + arb(0,abs(x).upper())
    return 1/x-1/x.expm1()


def g_range(x):
    return interval(g(x.upper()),g(x.lower()))


def J(x):
    if x == 0:
        return A(F(1,2))
    if abs(x) < A(F(1,10**9)):
        return A(F(1,2)) + arb(0,abs(x).upper())
    return (x-x.log1p())/x**2


@lru_cache(maxsize=65536)
def _gp(r,precision):
    return g(A(r))


def gp(r):return _gp(r,ctx.prec)

def bound(c0,c1,d0,d1,reverse):
    c = interval(A(c0),A(c1))
    d = interval(A(d0),A(d1))
    B = c-1 if reverse else 1
    b = 1-1/c if reverse else 1/c
    inv_denom = 1/(1+B*d)
    t = interval(A(d0)/(1+(A(c1-1) if reverse else 1)*A(d0)),
                 A(d1)/(1+(A(c0-1) if reverse else 1)*A(d1)))

    def residual(p):
        return gp(p)-1/c+t*(b-g_range(A(p)*t))

    # Certified bounds for a root of a decreasing function. Each search
    # only uses the side whose sign is definite over the whole box.
    outer = F(32)
    require((residual(outer) < 0),'residual(outer) < 0')
    lo, hi = F(0), outer
    for _ in range(13):
        mid = (lo+hi)/2
        if residual(mid) > 0:
            lo = mid
        else:
            hi = mid
    pmin = lo
    hi = outer
    for _ in range(13):
        mid = (lo+hi)/2
        if residual(mid) < 0:
            hi = mid
        else:
            lo = mid
    p = interval(A(pmin), A(hi))
    x = c*d
    h = interval(J(A(c1*d1)),J(A(c0*d0)))
    return (1+x)*(c*h-B*inv_denom+p*(b-g_range(p*t))*inv_denom**2)


def cover(c0,c1,d0,d1,reverse,depth=0):
    val = bound(c0,c1,d0,d1,reverse)
    if abs(val) < A(F(19,100)):
        return 1
    require(not (depth >= 18),(c0,c1,d0,d1,reverse,str(val)))
    if (c1-c0)/8 > (d1-d0)*7:
        mid=(c0+c1)/2
        return cover(c0,mid,d0,d1,reverse,depth+1)+cover(mid,c1,d0,d1,reverse,depth+1)
    mid=(d0+d1)/2
    return cover(c0,c1,d0,mid,reverse,depth+1)+cover(c0,c1,mid,d1,reverse,depth+1)
