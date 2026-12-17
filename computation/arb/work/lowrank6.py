"""Closed radius cells for the small-rank section sum and forward counting ends."""
from fractions import Fraction as F
from functools import lru_cache
from math import factorial
import sys
from flint import arb, ctx
from rational6 import A, require
ctx.prec = 96
pi = arb.pi()
C0 = 22

def first_count(k):
    return 2 if k >= 10 else (1 if k >= 5 else 0)

def count(k,j):
    n=C0*k
    M=k*j
    sinc=1-(pi*(1+A(j)/C0)/k)**2/6
    require(sinc>0,'sinc')
    up=down=A(1)
    for h in range(1,k+1):
        up*=A(M)/(M+h)*(1+A(h-1)/(n+M))/sinc
        down*=(1-A(h-1)/M)/(1-A(h)/(n+M))
    if j==1:
        inverse=A(1)
        for h in range(k): inverse*=A(n+h)/(n-h)
    else:
        lost=n*(A(M)/(n+M-1))**(j+1)
        require(lost<1,'central cap')
        inverse=1/(1-lost)
    require(up<1 and down<1,'geometric tails')
    return inverse*(up/(1-up)+down/(1-down))

@lru_cache(None)
def _angles(k,prec):
    return tuple((arb.pi()*A(h)/k).cos() for h in range(1,k+1,2))

def angles(k):return _angles(k,ctx.prec)

def power(x,e):
    if x.is_zero(): return A(1) if e.is_zero() else A(0)
    return x**e

def cell(k,rev,left,right,u0=None):
    # x = r^(1/(k-1)). The cache-free radius transformation resolves the infinite-ratio face.
    a,b=A(left),A(right)
    l,h=a**(k-1),b**(k-1)
    u=1 if rev else first_count(k)+1
    if u0 is not None:u=u0
    z=(C0*k*l).max(k*u*(1-h)).lower()
    ca=angles(k)[0]
    # R_k^2=(1-r)^2+2r(1-cos(alpha)).
    den=((1-l)**2+2*h*(1-ca)).upper()
    sums=[A(0),A(0)]
    for q in range(k):
        ell=k-q
        exponent=A((k-1)*q)/ell
        low=power(a,exponent);high=power(b,exponent)
        eta=C0-1 if rev else 1
        activity=power(b,A((k-1)*(eta*k-ell)*q)/ell)
        pref=A(k)/ell*activity/factorial(q)
        for j,ct in enumerate(angles(ell)):
            if not(q or j):continue
            # Difference of the two squared denominators divided by r.
            delta=(1-high)*(2-h*(1+high))+2*(low*(1-ct)-(1-ca))
            # Equivalent identity preserving an angular difference at high radii.
            coef=2*ca-h*(1+high)
            delta=delta.max(2*low*(ca-ct)+coef*(1-high if coef>=0 else 1-low))
            if not delta>0:return None
            d=(delta/den).lower()
            g=((h*d).log1p()/(2*h)).lower() if not h.is_zero() else d/2
            if not g>0:return None
            # Sup Z^q exp(-g Z) on Z>=z, including Z=infinity.
            best=z.max(A(q)/g)
            charge=pref*best**q*(-g*best).exp()
            if 2*j+1==ell:charge/=2
            sums[int(q>0)]+=charge
    return tuple(sums)

def cover(k,rev):
    stack=[(F(0),F(1),0)]
    worst=A(0);leaves=depth=0
    while stack:
        lo,hi,d=stack.pop()
        v=cell(k,rev,lo,hi)
        if v is not None and sum(v)<A('.999'):
            worst=worst.max(sum(v).upper());leaves+=1;depth=max(depth,d)
        else:
            require(d<22,('unclosed',k,rev,lo,hi,v))
            m=(lo+hi)/2;stack.extend(((m,hi,d+1),(lo,m,d+1)))
    return leaves,depth,worst

def main(a,b):
    for k in range(a,b+1):
        require(3<=k<=64,'rank')
        odd=max([count(k,j) for j in range(1,first_count(k)+1)] or [A(0)])
        require(odd<A('.99'),('count',k,odd))
        x=cover(k,False);y=cover(k,True)
        print('rank',k,'c>=',C0,'forward-count',first_count(k),'count-max',odd.str(8),
              'forward',x[0],x[1],x[2].str(8),'reverse',y[0],y[1],y[2].str(8),flush=True)

if __name__=='__main__':
    ctx.prec=96
    main(*map(int,sys.argv[1:]))
