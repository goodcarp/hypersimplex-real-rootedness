"""The common odd-neighbor comparison, including integer endpoint alphabets."""
from flint import ctx
from fractions import Fraction as F
from flint import arb
from rational6 import A,require
import oddcount6 as odd, variance6 as four, gradient6 as gr, secants6 as sec
import sys
def upper():
    n=A(129*9);v=A(2)/3;z=129*v
    skew=(9+1/(A(1)/22*(1+A(1)/22))).sqrt()/v
    a=(A(23)/24)**2;X=A(3);total=A(0)
    for i in range(300):
        s=A(F(i+1,100));w=s*s/(2*n);ph=skew*s**3/(6*n.sqrt()*(1-w))
        require(w<1 and ph<arb.pi()/2,'positive core')
        total+=(1-w)**n*ph.cos()/100
    tail=(1+a*X*X/n)**(1-n/2)*n/(2*X*a*(n/2-1))
    d=4*A('.5').sin()**2
    require(z*(n-1)*d>n,'far monotone')
    far=z.sqrt()*(1+d*z/n)**(-n/2)
    low=(total-tail)/arb.pi()-far
    require(low>A('.39') and A('.425')/(low*v.sqrt())<A('1.4'),'high mean')
    print('9..22, mean lower and prefactor',low,A('.425')/(low*v.sqrt()),flush=True)
    four.larger('5.5','.115')
    for rev in (False,True):
        vs=sum(four.cover(four.variance,F(m-1),F(m),F(0),F(1),rev,None,F(1)) for m in range(10,23))
        gs=sum(four.cover(gr.bound,F(m-1),F(m),F(0),F(1,7),rev,'.115',F(1,7)) for m in (10,11))
        for i in range(11*32,22*32):
            c=A(F(i,32)).union(A(F(i+1,32)))
            bound=c*(c-1)/(c-2).expm1() if rev else c*c/(2*((1+(c-2)/7)**8-1))
            require(bound<A('.115'),'analytic gradient')
        ns=sum(odd.cover(F(m-1),F(m),m,j,rev,4,'1.4') for m in range(10,23) for j in range(3,8))
        print('variance, gradient and secant leaves',rev,vs,gs,ns,flush=True)
def lower():
    odd.prefactor();v=odd.large(2,8,'.19');require(v<A('.853'),'curvature eight');print('large-index fraction',v,flush=True)
    for r in (False,True):
        gs=sum(gr.cover(F(m,2),F(m+1,2),F(0),F(1,7),r) for m in range(4,8))
        cs=sum(odd.cover(a,b,m,j,r,8) for a,b,m in [(F(2),F(2),2),(F(2),F(3),3),(F(3),F(4),4)] for j in range(3,8))
        first=sum(sec.cover(a,b,m,j,r) for a,b,m in [(F(2),F(2),2)]+[(F(m-1),F(m),m) for m in range(3,23)] for j in (1,2))
        print('gradient, secants, first two',r,gs,cs,first,flush=True)
if __name__=='__main__':
    ctx.prec=100
    dict(high=upper,low=lower)[sys.argv[1]]()
