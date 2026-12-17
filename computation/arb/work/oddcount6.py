"""Fourier prefactor, opposing tails, and certified entropy secants."""
from rational6 import require
from fractions import Fraction as F
from flint import arb
from rational6 import A
import secants6 as secants,gradient6 as gradient
def prefactor():
    pi=arb.pi(); n=132; z=A(65)/3
    a=4*A('.5').sin()**2
    core=A(n).sqrt()*(A('65.5').lgamma()-A(66).lgamma()).exp()/(2*pi.sqrt()*(A(23)/24))
    far=z.sqrt()*(1+a*z/n)**(-66)
    require(((n - 1) * a * z > n),'(n - 1) * a * z > n')
    ratio=(core+far)*(6*pi*A(1).exp()*(1+1/A(780))).sqrt()
    require((core + far < A('.425') and ratio < A('3.05')),"core + far < A('.425') and ratio < A('3.05')")
    print("point-mass upper in sd units",core+far,"count ratio prefactor",ratio)
def large(c0,L,eps):
    c=A(c0); l=A(L); e=A(eps)
    U=(A('.5')-e)*8/A('8.5')*(8+c)/(A('8.5')+c)-5/(2*l)*(2/(c*l)+1/A(65))
    V=A('.5')-e*(1+A(8)/7*(8+c)/(7+c))/2
    require((arb.pi() * (1 / (c * l) + 1 / A(65)) < 1 and U > 0 and (V > 0)),'arb.pi() * (1 / (c * l) + 1 / A(65)) < 1 and U > 0 and (V > 0)')
    r=(-l*U).exp();t=(-l*V).exp()
    require((r < 1 and t < 1),'r < 1 and t < 1')
    # For odd h>=3 use h+1. First lower step <=8/7.
    odd=4*t**3/(1-t*t)+2*t**5/(1-t*t)**2
    tail=A('3.05')*(r/(1-r*r)+A(8)/7*t+odd)
    zero=5*l.sqrt()*8*(1+8/c)*(-7*l*V).exp()
    require((7 * V > 1 / (2 * l) and l * V > 1 / A(8) + 1 / (8 + c)),'7 * V > 1 / (2 * l) and l * V > 1 / A(8) + 1 / (8 + c)')
    return tail+zero
def val(cl,ch,m,j,rev,lam,pref='3.05'):
    # Same entropy brackets as secants.py, retaining only odd offsets.
    def u(j,c):return F(j)+(m-c if rev else 0)
    def ent(j):
        L=j+(m-1 if rev else 1)
        return secants.entropy(L,u(j,ch)/ch).union(secants.entropy(L,u(j,cl)/cl))
    a,b=u(j,ch),u(j,cl)
    C=A(cl).union(A(ch));p=ent(j)
    alo=A(cl/b).log1p();ahi=A(ch/a).log1p()
    k=A(max(F(65),lam*a*(1+a/ch)))
    U=alo-arb.pi()**2*A(1+2*b/cl)/(4*k*k)-C*(ent(j+1)-p)
    V=C*(p-ent(j-1))-ahi;Z=C*(p-ent(0))-j*ahi
    if not (U>0 and V>0 and k*Z>1):return None
    r=(-k*U).exp()
    if not r<1:return None
    hsum=r/(1-r*r)
    for h in range(1,j,2):
        v=u(j-h,ch);hsum+=A(b*(b+ch)/(v*(v+cl))).sqrt()*(-h*k*V).exp()
    return A(pref)*hsum+5*(k*A(b*(1+b/cl))).sqrt()*(-k*Z).exp()
def cover(cl,ch,m,j,r,lam,pref='3.05'):
    v=val(cl,ch,m,j,r,lam,pref)
    if v is not None and v<A('.99'):return 1
    require((ch - cl > F(1, 65536)),'ch - cl > F(1, 65536)')
    mid=(cl+ch)/2
    return cover(cl,mid,m,j,r,lam,pref)+cover(mid,ch,m,j,r,lam,pref)
