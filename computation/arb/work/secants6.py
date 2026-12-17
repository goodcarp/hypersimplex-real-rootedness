"""Finite index positive-count certificate, including the boundary residues."""
from rational6 import require
from fractions import Fraction as F
from functools import lru_cache
from flint import arb, ctx, fmpq

ctx.prec = 112


def A(x):
    x = F(x)
    return arb(fmpq(x.numerator,x.denominator))


@lru_cache(maxsize=180000)
def _entropy(L,beta,precision):
    if beta == 0:
        return arb(0)
    if 2*beta == L-1:
        return arb(L).log()
    require((0 < 2 * beta < L - 1),'0 < 2 * beta < L - 1')
    lo,hi = F(0),F(1)
    target = A(beta)
    for _ in range(38):
        m = (lo+hi)/2
        r=A(m)
        power = r**L
        val = r/(1-r)-L*power/(1-power)-target
        if val < 0:
            lo = m
        elif val > 0:
            hi = m
        else:
            exact = m/(1-m)-L*m**L/(1-m**L)-beta
            if exact == 0:
                lo=hi=m
                break
            if exact > 0:
                hi=m
            else:
                lo=m
    require((lo > 0),'lo > 0')

    def logz(x):
        if x == 1:
            return arb(L).log()
        return ((1-A(x)**L)/(1-A(x))).log()
    return (logz(lo)-target*A(hi).log()).union(logz(hi)-target*A(lo).log())


def entropy(L,beta):return _entropy(L,beta,ctx.prec)

def value(c0,c1,m,j,rev,lam=16):
    def params(t,c):
        return F(t)+(m-c if rev else 0)
    def ent(t):
        L = t+(m-1 if rev else 1)
        return entropy(L,params(t,c1)/c1).union(entropy(L,params(t,c0)/c0))
    u0,u1 = params(j,c1),params(j,c0)
    C = A(c0).union(A(c1))
    phi = ent(j)
    aLo = A(c0/u1).log1p()
    aHi = A(c1/u0).log1p()
    k0 = max(F(65),lam*u0*(1+u0/c1)) if j>=3 else F(65)
    k = A(k0)
    trig = arb.pi()**2 * A(1+2*u1/c0)/(4*k**2)
    up = aLo-trig-C*(ent(j+1)-phi)
    low = C*(phi-ent(j-1))-aHi
    z = C*(phi-ent(0))-j*aHi
    if not (up>0 and (j==1 or low>0) and z*k>1):
        return None
    r = (-k*up).exp()
    if not r<1:
        return None
    nonzero = r/(1-r)
    for h in range(1,j):
        v0 = params(j-h,c1)
        ratio = A(u1*(u1+c1)/(v0*(v0+c0))).sqrt()
        nonzero += ratio*(-h*k*low).exp()
    return 11*nonzero + 5*(k*A(u1*(1+u1/c0))).sqrt()*(-k*z).exp()


def cover(c0,c1,m,j,rev,depth=0,lam=16):
    result = value(c0,c1,m,j,rev,lam)
    if result is not None and result < A(F(99,100)):
        return 1
    require(not (depth >= 17),(c0,c1,j,rev,str(result)))
    mid=(c0+c1)/2
    return cover(c0,mid,m,j,rev,depth+1,lam)+cover(mid,c1,m,j,rev,depth+1,lam)
