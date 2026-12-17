"""High-ratio continuation of the curvature-four Fourier count, k>=129."""
from flint import ctx
from rational6 import A,require
from flint import arb
def main():
    n=A(22*129);v=A('.75');z=129*v;X=A(3)
    # K/sqrt(n) <= sqrt((9/22+1)/129)/v.
    scaled=((A(9)/22+1)/129).sqrt()/v
    total=A(0)
    for i in range(300):
        s=A(i+1)/100;w=s*s/(2*n);ph=scaled*s**3/(6*(1-w))
        require(w<1 and ph<arb.pi()/2,'Fourier phase')
        total+=(1-w)**n*ph.cos()/100
    a=(A(23)/24)**2
    tail=(1+a*X*X/n)**(1-n/2)*n/(2*X*a*(n/2-1))
    d=4*A('.5').sin()**2
    require(z*(n-1)*d>n,'far decrease')
    low=(total-tail)/arb.pi()-z.sqrt()*(1+d*z/n)**(-n/2)
    require(low>A('.39') and A('.425')/(low*v.sqrt())<A('1.4'),'Fourier odds')
    # At counting indices 1..7, u<8, lambda>11. Original or reversed.
    l=A(11);c=A(22);k=A(129);gam=(1-2/c)**2/2
    eps=A('.105');trig=A(5)/(2*l)*(2/(c*l)+1/k)
    require(trig<A('.005') and arb.pi()*(1/(c*l)+1/k)<1,'trig at 11')
    require(k/(8*(1+8/c))>l and k/(8*(1+8/c))<12,'small-index curvature floor')
    # u_11 > 8. If 2<=u<=u_11, G decreases to that endpoint.
    require(gam*(A(2)/3*24/25)**2>eps,'gap derivative')
    U=l*(gam*A(8)/9*30/31-eps)
    U=U.min(k/(2*(1+2/c))*(gam/2*23/24-eps))
    V=l*(gam-eps)
    r=(-U).exp();t=(-V).exp()
    require(U>0 and V>0 and r<1 and t<1,"geometric ratios")
    # Charge odds only. At h=1 the factor is <=2 even if u is small.
    odds=7*(r/(1-r*r)+2*t/(1-t*t)+2*t**3/(1-t*t)**2)
    # T=lambda*u, use T>=90 when k>=129 and lambda*c>=242.
    require(90+A(90)**2/(l*c)<129 and 2/A(90)<(gam-eps)/2,'zero term monotonicity')
    zero=5*k/l.sqrt()*(-(gam-eps)*90/2).exp()
    require(odds+zero<A('.921'),'small high-ratio indices')
    print('mean lower, odds prefactor, small-index full budget',low,A('.425')/(low*v.sqrt()),odds+zero)
if __name__=='__main__':
    ctx.prec=104
    main()
