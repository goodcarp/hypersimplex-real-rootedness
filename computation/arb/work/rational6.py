"""Interval bounds for the single rational contour at the real saddle."""
from fractions import Fraction as F
from flint import arb,acb,ctx
from functools import lru_cache
class DomainError(ValueError):
    pass
def require(ok,code):
    if not ok: raise DomainError(code)
ctx.prec=104
@lru_cache(8192)
def scalar(x,precision):
    x=F(x)
    return arb(x.numerator)/x.denominator
def A(x):
    if isinstance(x,arb):return x
    if isinstance(x,int):return arb(x)
    return scalar(str(x) if isinstance(x,float) else x,ctx.prec)
def iv(a,b):return A(a).union(A(b))
def top(a):return a.upper()
def bot(a):return a.lower()
def least(*bounds):
    # Each alternative is an upper bound. Compare point upper endpoints
    # before taking a minimum; broad midpoint-radius balls can lose digits.
    require(all(not b.is_nan() for b in bounds),"undefined upper bound")
    good=[top(b) for b in bounds if b.is_finite()]
    return min(good) if good else arb.pos_inf()
pi=arb.pi()
def hp(x):
    # h'=-x/12+x^3/720-... use geometric tail of the sinh product.
    m=abs(x).upper(); u=m*m/36
    require(u<1,'u<1')
    er=2*m**5/(1440*36*(1-u))
    return -x/12+x*x*x/720+arb(0,er.upper())
def hcur(r):
    e=r*r/36
    require(e<1,'e<1')
    return (1+e)/(12*(1-e)**2)
def jabs(r):
    require(r>0 and r<2*pi,'r>0 and r<2*pi')
    return (r/(2*(r/2).sin())).log()
@lru_cache(None)
def _circle_data(rr,precision):
    r=A(rr)
    out=[]
    for i in range(24):
        l=A(i)/24;u=A(i+1)/24
        # cosh is increasing and cos need not be monotone beyond pi.
        y=r*(1-iv(l,u)**2).nonnegative_part().sqrt()
        den=2*((r*l).cosh()-y.cos().upper())
        if den>0: out.append((u,(r/den.sqrt()).log()))
        else: out.append((u,jabs(r)))
    return out

def circle_data(rr):return _circle_data(rr,ctx.prec)

def hreal_lower(r):
    # -log(sinh(r/2)/(r/2)) >= -r^2/24 for real r.
    return -r*r/24

def saddle(rho,N,t):
    alpha=A('.5')-rho
    def at(z):
        E=z.expm1()
        d=1/(1+rho*E)
        s=E*d
        xn=rho/d;xp=(1-rho)/(d*z.exp())
        if z.is_zero(): mean=alpha
        else:
            # Exact integral is a quadratic in rho; expand at the box midpoint.
            b=rho.mid()+1/E
            dr=rho-rho.mid()
            mean=b-z*b*b+(1-2*z*b)*dr-z*dr*dr
        rel=mean-t*N*(alpha+hp(t*N*s))
        # Composite trapezoid error by monotonicity of the first derivative.
        dp=d*z.exp()
        er=abs(1/d**2-1/dp**2)*N**4/8
        mid=rel+(xp-xn)*N*N/2
        return bot(mid-er).max(bot(rel-xn*N*N)),top(mid+er).min(top(rel+xp*N*N))
    left=A(-2);right=A(10)
    for _ in range(8):
        if at(left)[0]>0:break
        left-=4
    for _ in range(8):
        if at(right)[1]<0:break
        right+=4
    require(at(left)[0]>0 and at(right)[1]<0,'finite logit expansion refused')
    l=left;r=right
    for i in range(24):
        m=(l+r)/2
        if at(m)[0]>0:l=m
        else:r=m
    l0=l;l=left;r=right
    for i in range(24):
        m=(l+r)/2
        if at(m)[1]<0:r=m
        else:l=m
    require(l0<=r,'l0<=r')
    z=l0.union(r)
    # Monotone endpoint evaluation avoids artificial loss near c.
    def geom(r,z):
        e=z.expm1();d=1/(1+r*e)
        return e*d,d,d*z.exp()
    corners=[geom(r,z0) for r in (rho.lower(),rho.upper()) for z0 in (z.lower(),z.upper())]
    def hull(i):
        a=corners[0][i]
        for q in corners[1:]:a=a.union(q[i])
        return a
    return tuple(hull(i) for i in range(3))

def i2(d):
    if abs(d-1)<A('.0001'):
        return iv(1/(3*d.max(1)**2),1/(3*d.min(1)**2))
    return (d-2*d.log()-1/d)/(d-1)**3

def weights(rho,N,dn,dp):
    parts=[]; vlo=A(0);vhi=A(0);M=A(0);fourth=A(0)
    for width,d in ((rho,dn),(1-rho,dp)):
        wl,wu=bot(width),top(width)
        dl,du=bot(d),top(d)
        require(dl>0 and wl>0,'dl>0 and wl>0')
        nlo=bot(N).max(0);nhi=top(N)
        M=M.max(top(wu/dl))
        correction=(nlo*wl/du)**2/2 if du<A('1.5') else A(0)
        vlo+=bot(wl**3*i2(du)+correction)
        excess=(nhi*wu/dl)**2
        if du<A('1.5'):
            excess=least(excess,excess/2+nhi**4*wu/(4*dl**3))
        vhi+=top(wu**3*i2(dl)+excess)
        fourth+=top(nhi**2*(wu/dl)**4)
        parts.append((wl,du,logmean(acb(du))))
        for j in range(32):
            u=1-(1-A(j)/32)**3
            u1=1-(1-A(j+1)/32)**3
            fourth+=top(wu*(u1-u)*(wu*u1/(1-u1+u1*dl))**4)
    return vlo,vhi,M,parts,fourth

def logmean(z):
    q=z-1
    if abs(q)<A('.001'):
        return q.real/2+arb(0,top(abs(q)**2/(6*(1-abs(q)))))
    return ((z*z.log()-q)/q).real
def rate(parts,y):
    # Integral of log modulus on each side is elementary.
    return sum(w*(logmean(acb(d,w*y))-base) for w,d,base in parts).lower()

def scaled(rate,n,p):
    # Upper n^p exp(rate*n) for all real sizes above the slab floor.
    rate=top(rate)
    if not rate<0:return arb.pos_inf()
    if not rate*n < -p:return (A(p)/(-rate*A(1).exp()))**p
    return n**p*(rate*n).exp()

def cert(cl,ch,Nlo,Nhi,tl,th,verbose=False,bounds=False):
    require(cl>=2 and ch>=cl and A(Nlo)>=0 and A(Nlo)<=A(Nhi) and A(Nhi)>0 and th>=tl,"parameter domain")
    c=iv(cl,ch);rho=1/c;alpha=A('.5')-rho;N=iv(Nlo,Nhi)
    n=bot(1/top(A(Nhi))**2)  # lower bound on n
    require(n>A(1).exp() and n>2,"size for decreasing log and integral")
    t=iv(tl,th); tm=top(abs(t)); S,dn,dp=saddle(rho,N,t)
    V,Vh,M,parts,fourth=weights(rho,N,dn,dp)
    require(V>0,'V>0')
    sig=top(abs(S)); v=t*N*S
    jp=top(abs(alpha+hp(v)))
    jlo=bot(alpha*v+hreal_lower(top(abs(v))))
    # Choose fixed outer pole radius B sqrt(n).
    B=tm.max(A('1.1'))+A('1.8')
    R2=tm**2+pi*pi/n
    require(R2<B*B,'R2<B*B')
    outerrate=(R2/(B*B)).log()/2
    X=A('4')
    ya=top((A('1.6')/M).max((X+A('.001'))/(n*V).sqrt()))
    require(ya*(n*V).sqrt()>X,'ya*(n*V).sqrt()>X')
    
    sa=top((sig**2+ya**2).sqrt())
    rloc=B*A(Nhi)*sa
    if not rloc<5:return None
    H=hcur(rloc)
    P=top(abs(jp)+H*tm*sig*A(Nhi))
    eff=M.min((fourth/V).sqrt()).upper()
    m2=(eff*ya)**2
    g=bot(m2.log1p()/m2-H*B*B/(n*V))
    if not g>0:return None
    # Phase relative to U(a+i*pi), whose sign is known by the sine rule.
    curl=hcur(top((abs(t*N*c)+pi*c/n)))
    ph=pi*abs(c-S)*(abs(jp)+abs(t*N*c)*curl)+curl*(pi*c)**2/(2*n)
    ph=top(ph)
    Mstd=top(eff/(n*V).sqrt())
    err0=top(H*sig**2/(2*n))
    def angular(h):
        inc=4*pi*pi*(h*(h+1))
        return (-(n/2)*(inc/(n*R2)).log1p()).exp()
    # Use 1/2 of the large-h angular log gap to finish a square in b.
    ang=A(1)/(2*B**2)
    rem=ang-err0
    if not rem>0:return None
    eta=rem/2
    def hr(h):return (-4*pi*pi*(rem-eta)*h*(h+1)).exp()
    hbig=4
    big=(pi*pi*(err0+eta)).exp()*hr(hbig)/(1-(-8*pi*pi*(rem-eta)*(hbig+1)).exp())
    # Integrals are one-sided bounds after reflection, in units dx.
    def gauss(b,after=0):
        shift=P*b/(n*V).sqrt()
        if after:
            slope=g*after-shift
            if not slope>0:return arb.pos_inf()
            return (err0*b*b+shift*after-g*after*after/2).exp()/slope
        return (2*pi/g).sqrt()*(err0*b*b+shift*shift/(2*g)).exp()
    near=A(0);peak=A(0)
    for i in range(48):
        l=i*X/48;u=(i+1)*X/48
        curvature=H/(2*n)*((tm*u/V.sqrt()+pi*sig)**2+(pi*A(Nhi)*u/V.sqrt())**2)
        variation=abs(jp)*pi*u/(n*V).sqrt()+curvature
        phase=ph+(Mstd*u**3/3).min(u*u/4)+curvature
        cos=phase.min(pi).cos()
        amp=(variation).exp()*(1+(Mstd*l)**2)**(-1/(2*Mstd**2))*X/48
        if bounds:peak+=amp
        if cos>0: near+=cos*(-u*u/2-variation).exp()*X/48
        else: near-=abs(cos)*amp
    loss=gauss(pi,X)
    if A(Nlo)>0:
        xmax=ya*Vh.sqrt()/A(Nlo)
        # The interval ends at this frequency.
        shift=P*pi/(n*V).sqrt()
        if g*X>shift:
            loss=loss.min((xmax-X).nonnegative_part()*(err0*pi*pi+shift*X-g*X*X/2).exp())
    for h in (1,2,3):
        loss+=angular(h)*gauss((2*h+1)*pi)
    glarge=g-P*P/(2*eta*n*V)
    if not glarge>0:return None
    loss+=big*(pi/(2*glarge)).sqrt()
    if not verbose and near-loss<=0:
        return None
    # Bound inner polynomial truncation and outer coefficient mass on each y interval.
    outer=A(0); trunc=A(0); middle=A(0)
    # Global M0=(prod |xi|^-1)^(1/n) by entropy factorials and geometric mean.
    entropy=-(rho*rho.log()+(1-rho)*(1-rho).log())
    # Jensen for prod(1+b_i S) over i != k, average b=(n+1)(1/2-rho)/n.
    m0=(1+entropy).exp()*(1+(1+N*N)*alpha*S).upper()
    # At large y use denominator (M0/y)^n. r need not contain the argument
    # for the bounded-degree polynomial envelope.
    circles=[(A(r),max(top(alpha.upper()*A(r)*u+hh) for u,hh in circle_data(r)))
             for r in ('1.5','2','2.5','3','3.5','4','4.5')]
    # Riemann sum of the logarithm in the product of denominators.
    lsum=A(0)
    for i in range(32):
        dmax=max(top(dn+(dp-dn)*A(i)/32),top(dn+(dp-dn)*A(i+1)/32))
        lsum+=dmax.log()/32
    endpoint=dn.max(dp).log().nonnegative_part()
    m0=least(m0,(1+entropy+lsum+N*N*endpoint).exp())
    Y=top((A('2.4')*m0).max(ya*2))
    def polyrate(zarg):
        best=arb.pos_inf()
        for r0 in (A(1),A(2),A(3),A(4)):
            r=r0.min(zarg)
            if not r>0:continue
            val=alpha.upper()*r+jabs(r)+(zarg/r).max(1).log()
            best=best.min(val)
        for rr,cap in circles:
            val=cap+(zarg/rr).max(1).log()+n.log()/n
            best=best.min(val)
        return top(best-jlo)
    def charge(y0,y1,core=False):
        nonlocal outer,trunc,middle
        d=rate(parts,y0) if not core else A(0)
        s=(sig**2+y1*y1).sqrt()
        zr=top(B*A(Nhi)*s)
        p=polyrate(zr)
        oc=(y1-y0)*Vh.sqrt()*(scaled(outerrate+p-d,n,A('.5'))+B/4*scaled(outerrate+p-d,n,1))
        if zr<4:
            tr=arb.pos_inf()
            for rr in (A('2.5'),A('3.5'),A('4.5')):
                if zr<rr: tr=tr.min(alpha.upper()*rr+jabs(rr)+(1-1/n)*(zr/rr).log()-jlo)
            for rr,cap in circles:
                if zr<rr:
                    tr=tr.min(cap+(1-1/n)*(zr/rr).log()-(1-zr/rr).log()/n-jlo)
            tr=top(tr-d)
        else:tr=arb.pos_inf()
        width=(y1-y0)*Vh.sqrt()
        if core:
            outer+=oc
            trunc+=width*scaled(tr,n,A('.5'))
            return
        # For a whole band choose either direct finite polynomial or analytic local expansion.
        poly=scaled(p-d,n,A('.5'))
        pr=polyrate(R2.sqrt()*A(Nhi)*s)-d
        allp=width*(scaled(pr,n,A('.5'))+R2.sqrt()/4*scaled(pr,n,1))
        def add(old):
            nonlocal middle
            value=least(allp,oc+width*old)
            if verbose==2:print('band',y0.str(3),y1.str(3),'charge',value.str(3))
            middle+=value
        if zr<4 and tr<0:
            G=hcur(zr)
            P1=top(abs(jp)+G*tm*sig*A(Nhi))
            e1=top(G*sig*sig/(2*n))
            ab=ang-e1
            if ab>0:
                e=ab/2
                bg=(pi*pi*(e1+e)).exp()*(-4*pi*pi*(ab-e)*hbig*(hbig+1)).exp()/(1-(-8*pi*pi*(ab-e)*(hbig+1)).exp())
                ex=G*B**2*y1**2/2
                f=scaled(-d,n,A('.5'))
                v0=f*(ex+P1*pi*y1+e1*pi*pi).exp()
                for h in (1,2,3):
                    b=(2*h+1)*pi
                    v0+=angular(h)*f*(ex+P1*b*y1+e1*b*b).exp()
                v0+=bg*f*(ex+P1**2*y1*y1/(4*e)).exp()
                analytic=v0+2*scaled(tr,n,A('.5'))
                add(least(2*poly,analytic))
                return
        add(2*poly)
    # Nonnearest raw angular sum is <1 on this domain (verified separately).
    d=4*pi*pi/(n*R2)
    require((1+2*d)**(-n/2)*(1+(1+2*d)/(4*d*(n/2-1)))<1,'(1+2*d)**(-n/2)*(1+(1+2*d)/(4*d*(n/2-1)))<1')
    charge(A(0),ya,True)
    y=ya
    while y<Y:
        end=top((y*A('1.02')).min(Y))
        charge(y,end)
        y=end
    zr=B*A(Nhi)*(sig*sig+Y*Y).sqrt()
    last=polyrate(zr)+(m0/Y).log()
    pr=polyrate(R2.sqrt()*A(Nhi)*(sig*sig+Y*Y).sqrt())+(m0/Y).log()
    lastall=Y*Vh.sqrt()*(scaled(pr,n,A('.5'))+R2.sqrt()/4*scaled(pr,n,1))
    lastsplit=Y*Vh.sqrt()*(2*scaled(last,n,A('.5'))+scaled(last+outerrate,n,A('.5'))+B/4*scaled(last+outerrate,n,1))
    middle+=least(lastall,lastsplit)
    if verbose==2:print('last',lastall.min(lastsplit).str(4))
    margin=near-loss-middle-2*trunc-outer
    if verbose:
        print('sigma, normalized variance, phase, core, low waves/tail, middle, trunc, outer, lower',
              *[a.str(5) for a in (S,V,ph,near,loss,middle,trunc,outer,margin)])
    return (margin,peak+loss+middle+2*trunc+outer) if bounds else margin
