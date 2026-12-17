"""Finite-difference majorants for the smaller ranks, with actual wave parameters."""
from fractions import Fraction as F
from flint import arb,arb_series,ctx
from rational6 import A,require
ctx.prec=96
pi=arb.pi()
def f(w):
    if w.is_zero():return A(1)
    require(w>0,"positive real argument")
    return w/w.expm1()
def correction(v):
    x=v*v/36
    require((x < 1),'x < 1')
    return v**4*(10/(1-x)+4*x/(1-x)**2)/1440
def norm2(cinv,rev,nlo,wlo,whi,imax,yreal,ydisk):
    # Center v at the midpoint of the real w interval.
    mid=(wlo+whi)/2
    t=abs(yreal)+ydisk
    require((t < 1),'t < 1')
    # Complex disk about the interval of y samples. Enclose xi/(1-y).
    dev=((whi-wlo)/2+imax+mid*t)/(1-t)
    v=mid+dev
    b=2*cinv-1 if rev else 1-2*cinv
    N=abs(1-b*mid+mid*mid/4)+1/nlo+dev*(abs(b-mid/2)+dev/4)+correction(v)
    return N/(1-t)**2
def prove(cl,ch,kl,kh,ul,uh,rev,lam=4,details=False):
    require(6<=cl<=ch<=22 and 129<=kl<=kh<=19800 and 0<=ul<=uh<=1 and lam==4,"signed rectangle domain")
    C=A(ch); c=A(cl); K=A(kl); n=c*K
    cinv=(1/C).union(1/c)
    W=2*(A(lam)*C/(4*K)).sqrt().asinh()
    lo=A(ul)*W; hi=A(uh)*W
    # Since W is an upper bound only, cover w=0..W by fractional slabs.
    H=3 if kl<250 else (4 if cl<9 and kl<400 else 6)
    im=(2*H+1)*pi/K
    X=(hi*hi+im*im).sqrt()
    # f'' from partial fractions; 1/6 bounds the leading sum.
    require((X < 3),'X < 3')
    ax=X*X/36
    ff=(1+3*ax)/(6*(1-ax)**3)
    bmin=c-1 if rev else A(1)
    pp=(-c*f(hi)-bmin*lo+1/K+C*ff*im**2/2).exp()
    if not 0<pp<1: return None
    amp=pp/(1-pp)
    L=C*kh*amp; T=K/C
    # Individual discarded q beyond floor(k/4) get their own radial bound below.
    # Derivative expansion only used when all its integer samples are unpadded.
    # Concavity only needed up to truncation, supplied separately per physical ray.
    # Use the derivative bound only through the padded cutoff.
    M=int((5*L+10).upper().ceil().unique_fmpz())
    if M>=kl//4: M=kl//4
    a=A(M+1)
    if not 2*L/(a+1)<1: return None
    big=(2*L)**(M+1)/arb(M+1).fac()/(1-2*L/(a+1))
    # |F|<=1 at supported real q. Smaller real subintervals tighten curvature.
    for segment in range(8):
        yl=A(segment)/32; yr=A(segment+1)/32
        # bound v-wmid on this real interval via the true endpoints of Re v.
        vl=lo/(1-yl); vh=hi/(1-yr); vi=im/(1-yr)
        mid=(vl+vh)/2; d=(vh-vl)/2+vi
        b=2*cinv-1 if rev else 1-2*cinv
        if not -(1-b*mid+mid*mid/4)+1/n+d*(abs(b-mid/2)+d/4)+correction(mid+d)<0: return None
    # Log(F)' on real x from local sup of log(F)''. Coefficients of degree >=2
    # from Cauchy on log(F)'' with radius R. Use m-th derivative cube.
    err=arb(0)
    chosen=[]
    for m in range(1,M+1):
        u=A(m)/K
        R=K/7
        norm=norm2(cinv,rev,n,lo,hi,im,u,R/K)
        nr=norm2(cinv,rev,n,lo,hi,im,u,A(0))
        a1=nr*m/T
        # exp( a1*t + (norm/T)* sum_{d>=2} t^d/(d(d-1)R^(d-2)) )
        # evaluate already scaled by L to avoid multiplying by L^m at the end.
        if m==1:
            bound=nr*L/(2*T) # |F(1)-1| <= |log F(1)| as Re log F<=0.
        else:
            aa=a1*L; b2=norm*L*L/T; s=L/R
            # O(m^2) but m small. Use truncated Arb series exponentiation.
            der=[aa]+[b2*s**(i-2)/(i-1) for i in range(2,m+1)]
            ctx.cap=max(ctx.cap,m+1)
            bound=arb_series([A(0)]+[g.upper()/i for i,g in enumerate(der,1)],prec=m+1).exp()[m]
        inc=bound.min((2*L)**m/arb(m).fac())
        err+=inc
        chosen.append(inc)
        if err>1: return None
    # Variations along xi, including the nearest phase.
    step=2*pi*C*C*amp*(A('.5')+ff*X)
    phase=step/2
    # Use raw q=0 angular ratio with known lambda bound.
    cap=A(lam).min(4*A(kh)/c*(hi/2).sinh()**2)
    V=cap+pi*pi/n
    hsum=arb(0)
    for h in range(1,H+1):
        trig=(1-(pi*(h+1)/K)**2/6)**2
        d=4*pi*pi*h*(h+1)*trig
        hsum+=(h*step-(n/2)*(d/(n*V)).log1p()).exp()
    margin=1-phase*phase/2-(err+big)-(1+err+big)*hsum
    # Unretained angles at q<=k/4. Count at most k of them per section.
    ell=3*K/4
    h=H+1
    Vq=cap*(hi/3).exp()+pi*pi/n
    sn=(1-(pi*(h+1)/ell)**2/6)
    require((sn > 0 and 2 * (2 * H + 1) < 3 * kl // 4),'sn > 0 and 2 * (2 * H + 1) < 3 * kl // 4')
    d=4*pi*pi*h*(h+1)*sn**2
    decay=(n/2)*(d/(n*Vq)).log1p()
    outer=A(kh)*(2*L-decay).exp()
    # All q>k/4 and all their angles. Radial base .44 below ratio 9 and .30 above, by zone radial.
    base=A('.44') if cl<9 else A('.30')
    high=A(kh)/2*base**(kl//4+1)/(1-base)*L.exp()
    margin-=outer+high
    if details:return margin,L,chosen,big,outer,high,step,hsum
    return margin
