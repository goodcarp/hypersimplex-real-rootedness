"""Sharper exact-density constants using the positive half of the slopes at c>=8."""
from flint import ctx
from rational6 import A,require,jabs,hcur
from flint import arb
def main(emit=True):
    K=900;pi=arb.pi(); H=A('.09'); e=H/(2*K)
    require(hcur(6*A(5).sqrt()/30)<H,'local curvature')
    P=A('.5')+10*H/30;Q=18*H
    require(P<A('.531') and P*P/A('.024')+Q<14,'linear square')
    require(8*(A(3)/8-4*A('.512')/30)**2>A('.501'),'variance reserved')
    phase=pi*(A('.25')+A('.5')*2*H*4/30)+H*pi**2/K
    def mass(p,extra,start):
        total=A(0)
        for h in range(start,10):
            b=(2*h+1)*pi
            w=(1+(b*b-pi*pi)/(57600*A('4.001')**2))**(-28800) if h<3 else (-(b*b-pi*pi)/72).exp()
            total+=b**p*w*((extra+e)*b*b).exp()
        d=A(1)/72-extra-e
        ratio=(A(23)/21)**p*(-d*8*pi*pi*11).exp()
        require(d>0 and ratio<1,'angular series')
        return total+(21*pi)**p*(-d*(21*pi)**2+pi*pi/72).exp()/(1-ratio)
    M0=mass(0,A('.006'),0);M1=mass(1,A('.006'),0);tail=mass(0,A(0),1)
    decay=A(K)/10-14
    err=A(2).sqrt()*(P*M1*(pi/decay).sqrt()/2+Q*M0/(2*decay))
    margin=(pi/(2*A(1).exp())).sqrt()*(phase.cos()*(-e*pi*pi).exp()-tail)-err
    require(M0<A("1.237768") and M1<A("5.381968") and tail<A('.087358') and err<A('.42875') and phase<A('.82409') and margin>A('.02093'),'positive contour')
    if emit:print('M0 M1 other',M0,M1,tail)
    for i in range(4,12):
        u=A(i)/2;z=A('4.001')*(1+(u+A('.5'))**2).sqrt()/30
        require((1+u*u/A('1.8')).log()/4-(z/2+jabs(z)+A('.068'))>A('.005'),'intermediate high')
    if emit:print('c>=8, n>=900 c^2, phase',phase,'local error',err,'margin before remote terms',margin)
    return P,Q,M0,M1,tail,err,margin
if __name__=='__main__':
    ctx.prec=104
    main()
