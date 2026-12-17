"""Closer count ratios on 6<=c<=9 via a variance enclosure and a mean Fourier lower bound."""
from flint import ctx
from rational6 import require
from fractions import Fraction as F
from flint import arb
from rational6 import A
import oddcount6 as cnt
import gradient6 as gradient
def variance(cl,ch,dl,dh,rev):
    c=A(cl).union(A(ch));d=A(dl).union(A(dh))
    B=c-1 if rev else A(1)
    r=1-1/c if rev else 1/c
    t=(A(dl)/(1+(A(ch-1) if rev else 1)*A(dl))).union(
        A(dh)/(1+(A(cl-1) if rev else 1)*A(dh)))
    def residual(p):
        return gradient.gp(p)-1/c+t*(r-gradient.g_range(A(p)*t))
    lo=F(0);hi=F(32)
    for _ in range(13):
        m=(lo+hi)/2
        if residual(m)>0:lo=m
        else:hi=m
    if lo==0:return A(-1000000)
    return 1-c*c*(1+B*d)*(1-2/c+(B-1)*d)/((1+c*d)*A(lo).expm1())
def cover(test,cl,ch,dl,dh,rev,limit,span):
    x=test(cl,ch,dl,dh,rev)
    if (x>A(2)/3 if test is variance else abs(x)<A(limit)):return 1
    if (ch-cl)/3>(dh-dl)/span:
        m=(cl+ch)/2
        return cover(test,cl,m,dl,dh,rev,limit,span)+cover(test,m,ch,dl,dh,rev,limit,span)
    require((dh - dl > F(1, 65536)),'dh - dl > F(1, 65536)')
    m=(dl+dh)/2
    return cover(test,cl,ch,dl,m,rev,limit,span)+cover(test,cl,ch,m,dh,rev,limit,span)
def constants(nmin=390):
    n=A(nmin);z=A(130)/3
    skew=A('1.5')*(9+1/(A(1)/9*(1+A(1)/9))).sqrt()
    total=A(0)
    for i in range(300):
        s=A(F(i+1,100));v=s*s/(2*n)
        ph=skew*s**3/(6*n.sqrt()*(1-v))
        require((v < 1 and ph < arb.pi() / 2),'v < 1 and ph < arb.pi() / 2')
        total+=(1-v)**n*ph.cos()/100
    a=(A(23)/24)**2
    tail=(1+9*a/n)**(1-n/2)*n/(6*a*(n/2-1))
    d=4*A('.5').sin()**2
    require(((n - 1) * d * z > n),'(n - 1) * d * z > n')
    far=z.sqrt()*(1+d*z/n)**(-n/2)
    lower=(total-tail)/arb.pi()-far
    require((lower > A('.388' if nmin == 390 else '.387')),"lower > A('.388' if nmin == 390 else '.387')")
    ratio=A('.425')/lower*A('1.5').sqrt()
    require((ratio < A('1.4')),"ratio < A('1.4')")
    print("mean probability lower in sd units",lower,"prefactor upper",ratio,flush=True)
def larger(c=6,epsilon='.095'):
    c=A(c);l=A(4);eps=A(epsilon)
    # Sharper sinc loss by integrating (1/t-cot t)<=t/2 directly.
    # (a0-a)/lambda <= pi^2/(4 lambda k) * (1+2u/c).
    # u/k <= 1/(lambda*(1+u/c)) <= 1/lambda.
    # If u>=8 then 2u/(ck)<=2/(lambda*(8+c)).
    trig=arb.pi()**2/(4*l)*(1/A(65)+2/(l*(8+c)))
    U=(A('.5')-eps)*(A(8)/A('8.5'))*(8+c)/(A('8.5')+c)-trig
    V=A('.5')-eps*(1+A(8)/7*(8+c)/(7+c))/2
    r=(-l*U).exp();t=(-l*V).exp()
    require((r < 1 and t < 1 and (U > 0) and (V > 0)),'r < 1 and t < 1 and (U > 0) and (V > 0)')
    require(arb.pi()*(1/(c*l)+1/A(65))<1,"sine loss domain")
    tails=A('1.4')*(r/(1-r*r)+A(8)/7*t+4*t**3/(1-t*t)+2*t**5/(1-t*t)**2)
    zero=5*l.sqrt()*8*(1+A(8)/c)*(-7*l*V).exp()
    require((7 * V > 1 / (2 * l) and l * V > 1 / A(8) + 1 / A(8 + c)),'7 * V > 1 / (2 * l) and l * V > 1 / A(8) + 1 / A(8 + c)')
    require((tails + zero < A('.778' if c == 6 else '.866')),"tails + zero < A('.778' if c == 6 else '.866')")
    print("large-index fraction",tails+zero)
if __name__=='__main__':
    ctx.prec=100
    import sys
    if sys.argv[1:]==['extend']:
        constants(357);larger('5.5','.115')
        for rev in (False,True):
            print("variance extension",rev,cover(variance,F(11,2),F(6),F(0),F(1),rev,None,F(1)),flush=True)
            print("gradient extension",rev,cover(gradient.bound,F(11,2),F(6),F(0),F(1,7),rev,'.115',F(1,7)),flush=True)
            print("secant extension",rev,sum(cnt.cover(F(11,2),F(6),6,j,rev,4,pref='1.4') for j in range(3,8)),flush=True)
        sys.exit(0)
    constants();larger()
    for rev in (False,True):
        print("variance rectangles",rev,cover(variance,F(6),F(9),F(0),F(1),rev,None,F(1)),flush=True)
        print("gradient rectangles",rev,cover(gradient.bound,F(6),F(9),F(0),F(1,7),rev,'.095',F(1,7)),flush=True)
    for rev in (False,True):
        ct=sum(cnt.cover(F(m-1),F(m),m,j,rev,4,pref='1.4') for m in (7,8,9) for j in range(3,8))
        ct+=sum(cnt.cover(F(6),F(6),6,j,rev,4,pref='1.4') for j in range(3,8))
        print("secants",rev,ct)
    require((variance(F(3), F(3), F(1), F(1), False) < A(2) / 3),'variance(F(3), F(3), F(1), F(1), False) < A(2) / 3')
