"""Adaptive closed covers in c, a/sqrt(n), and inverse square root of rank."""
from flint import ctx
from rational6 import require
from fractions import Fraction as F
import sys
from rational6 import cert,A,top,bot,DomainError
def cover(cl,ch,kfloor,tmax=F(283,100),tmin=None):
    require((2<=cl<ch and kfloor>=65 and tmax>0 and (tmin is None or tmin<tmax)),"prism parameters")
    leaves=0;worst=A(10);largest=A(0);depthmax=0
    def cell(c,d,h,l,t,u,depth):
        nonlocal leaves,worst,largest,depthmax
        lo=bot(A(h)/(A(kfloor)*A(d)).sqrt())
        hi=top(A(l)/(A(kfloor)*A(c)).sqrt())
        try: v=cert(c,d,lo,hi,t,u,bounds=True)
        except (DomainError,ZeroDivisionError):v=None
        if v is not None and v[0]>0 and v[1].is_finite():
            leaves+=1;worst=worst.min(v[0].lower());largest=largest.max(v[1].upper());depthmax=max(depthmax,depth);return
        require(not (depth>=23),(c,d,h,l,t,u,v))
        dims=[(d-c)*5,(l-h),(u-t)/4]
        i=dims.index(max(dims))
        if i==0:
            m=(c+d)/2;cell(c,m,h,l,t,u,depth+1);cell(m,d,h,l,t,u,depth+1)
        elif i==1:
            m=(h+l)/2;cell(c,d,h,m,t,u,depth+1);cell(c,d,m,l,t,u,depth+1)
        else:
            m=(t+u)/2;cell(c,d,h,l,t,m,depth+1);cell(c,d,h,l,m,u,depth+1)
    for i in range(int(8*cl),int(8*ch)+1):
        c=max(cl,F(i,8));d=min(ch,F(i+1,8))
        if c<d:
            before=leaves
            cell(c,d,F(0),F(1),-tmax if tmin is None else tmin,tmax,0)
            print('ratio cell',c,d,'leaves',leaves-before,flush=True)
    print('ratio',cl,ch,'ranks >=',kfloor,'scaled radii',-tmax if tmin is None else tmin,tmax,'cells',leaves,'depth',depthmax,'least lower',worst.str(9),'greatest upper',largest.str(9),flush=True)
if __name__=='__main__':
    ctx.prec=104
    cover(F(sys.argv[1]),F(sys.argv[2]),int(sys.argv[3]),*(map(F,sys.argv[4:])))
