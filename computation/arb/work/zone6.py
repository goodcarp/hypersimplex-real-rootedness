"""Signed binomial differences in both orientations; forward contour overlap at c<=7."""
from flint import ctx
from fractions import Fraction as F
from flint import arb
from rational6 import A,require
import newton6 as nw
import sys
def radial():
    for lo,hi,r in [(6,9,'.44'),(9,22,'.30')]:
        count=0;worst=A(0)
        for i in range(8*lo,8*hi):
            c=F(i,8);C=c+F(1,8)
            W=2*(A(C)/129).sqrt().asinh()
            for j in range(32,128):
                y=A(j)/128;Y=A(j+1)/128
                scale=(1/(1-y)).min(4)
                stack=[(A(0),W)]
                while stack:
                    l,h=stack.pop()
                    gap=(4*arb.pi()/129).cos()*((-h*scale).expm1()/(-h).expm1()).log()
                    base=A(C)/y*(1-l/(1-y)-A(c)*gap/Y).exp()
                    if base<A(r):worst=worst.max(base.upper());count+=1;continue
                    require(h-l>A('.0001'),'radial subdivision')
                    m=(l+h)/2;stack.extend([(l,m),(m,h)])
        print('radial',lo,hi,count,worst.str(10),flush=True)
def run(lo,hi,kmax,reverse_only=False):
    count=0;worst=A(1)
    for i in range(8*lo,8*hi):
        c=F(i,8);C=c+F(1,8);k=129
        while k<kmax:
            K=min(kmax,(k*108+99)//100)
            for rev in ((True,) if reverse_only else (False,True)):
                stack=[(F(0),F(1))]
                while stack:
                    l,h=stack.pop()
                    v=nw.prove(c,C,k,K,l,h,rev,lam=4)
                    if v is not None and v>0:count+=1;worst=worst.min(v.lower());continue
                    require(h-l>F(1,256),str((c,C,k,K,l,h,rev,v)))
                    m=(l+h)/2;stack.extend([(l,m),(m,h)])
            k=K
    print('signed boxes',lo,hi,129,kmax,'reverse only',reverse_only,'leaves',count,'minimum',worst.str(10),flush=True)
if __name__=='__main__':
    ctx.prec=96
    if sys.argv[1]=='radial':radial()
    else:run(*map(int,sys.argv[1:4]),reverse_only=sys.argv[4:]==['reverse'])
