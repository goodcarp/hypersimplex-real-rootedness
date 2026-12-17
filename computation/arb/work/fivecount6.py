"""Counting below c=5.5 with a relaxed variance floor."""
from flint import ctx
from rational6 import require
from fractions import Fraction as F
from flint import arb
from rational6 import A
import variance6 as four,oddcount6 as cnt
def variance(cl,ch,dl,dh,r):
    if four.variance(cl,ch,dl,dh,r)>A('.54'):return 1
    if (ch-cl)/2>dh-dl:
        m=(cl+ch)/2
        return variance(cl,m,dl,dh,r)+variance(m,ch,dl,dh,r)
    require((dh - dl > F(1, 8192)),'dh - dl > F(1, 8192)')
    m=(dl+dh)/2
    return variance(cl,ch,dl,m,r)+variance(cl,ch,m,dh,r)
def constants():
    v=A('.54');n=A(260);z=65*v;b=A(2)/11*(1+A(2)/11)
    skew=(9+1/b).sqrt()/v
    total=A(0)
    for i in range(260):
        s=A(F(i+1,100));w=s*s/(2*n)
        require(w<1,"positive Fourier real part")
        ph=skew*s**3/(6*n.sqrt()*(1-w))
        require((ph < arb.pi() / 2),'ph < arb.pi() / 2')
        total+=(1-w)**n*ph.cos()/100
    a=(A(23)/24)**2;X=A('2.6')
    tail=(1+a*X*X/n)**(1-n/2)*n/(2*X*a*(n/2-1))
    d=4*A('.5').sin()**2
    require((z * (n - 1) * d > n),'z * (n - 1) * d > n')
    far=z.sqrt()*(1+d*z/n)**(-n/2)
    low=(total-tail)/arb.pi()-far
    pref=A('.425')/(low*v.sqrt())
    print('mean lower',low,'ratio upper',pref,flush=True)
    require((low > A('.37') and pref < A('1.57')),"low > A('.37') and pref < A('1.57')")
def large(c0,L,eps):
    c,l,e=A(c0),A(L),A(eps)
    trig=arb.pi()**2/(4*l)*(1/A(65)+2/(l*(8+c)))
    U=(A('.5')-e)*8/A('8.5')*(8+c)/(A('8.5')+c)-trig
    V=A('.5')-e*(1+A(8)/7*(8+c)/(7+c))/2
    require((U > 0 and V > 0 and (arb.pi() * (1 / (c * l) + 1 / A(65)) < 1)),'U > 0 and V > 0 and (arb.pi() * (1 / (c * l) + 1 / A(65)) < 1)')
    r=(-l*U).exp();t=(-l*V).exp()
    require(r<1 and t<1,'geometric ratios')
    val=A('1.57')*(r/(1-r*r)+A(8)/7*t+4*t**3/(1-t*t)+2*t**5/(1-t*t)**2)
    require((7 * V > 1 / (2 * l) and l * V > 1 / A(8) + 1 / (8 + c)),'7 * V > 1 / (2 * l) and l * V > 1 / A(8) + 1 / (8 + c)')
    return val+5*l.sqrt()*8*(1+8/c)*(-7*l*V).exp()
def main():
    constants()
    c0=F(4);c1=F(11,2);lam=F(5);eps='.165'
    val=large(c0,lam,eps);print('large budget',val,flush=True)
    require((val < A('.852')),'large budget >= .852')
    for rev in (False,True):
        print('variance rectangles',rev,variance(c0,c1,F(0),F(1),rev),flush=True)
        print('gradient rectangles',rev,four.cover(four.gradient.bound,c0,c1,F(0),F(1,7),rev,eps,F(1,7)),flush=True)
        tot=sum(cnt.cover(a,b,m,j,rev,lam,pref='1.57') for a,b,m in [(c0,c0,4),(c0,F(5),5),(F(5),c1,6)] for j in range(3,8))
        print('small-index secants',rev,tot,flush=True)
    require((large(4, 3, eps) > 1),'large(4, 3, eps) > 1')
    print('control curvature three fails the large-index budget')
if __name__=='__main__':
    ctx.prec=100
    main()
