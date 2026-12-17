"""End-to-end scalar inequalities for the unbounded density estimate."""
from flint import ctx
from rational6 import A,require,jabs
from flint import arb
from density6 import main as density_constants
def main():
    K,n,U,Y,B,jlo,m_over_c=900,57600,2,6,14,'.068','2.51'
    P,Q,M0,M1,nonnearest,err,margin=density_constants(emit=False)
    U=A(U);Y=A(Y);K=A(K);pi=arb.pi()
    z=6*(1+U**2).sqrt()/K.sqrt()
    def p(x):return x/2+jabs(x)+A(jlo)
    require(A(jlo)>=2/K.sqrt()+16/(24*K),'real Todd floor')
    require(p(A(1))+(1-1/A(n))*z.log()<A('-.19468'),'Taylor discard')
    require(p(z)+(A('4.001')/6).log()<A('-.10526'),'outer poles')
    require(p(A('4.001')*(1+Y**2).sqrt()/K.sqrt())+(A(m_over_c)/Y).log()<A('-.1'),'reciprocal tail')
    rr=A('.125');c=A(8)
    ent=-rr*rr.log()-(1-rr)*(1-rr).log()
    require((1+ent).exp()*(1/c+(1+1/A(n))/2)<A(m_over_c),'factorial product')
    def g(u):return (1+u*u/A('1.8')).log()/4
    require(g(A(1))>1/A(10),'inner quadratic')
    E=K*g(U)/U**2-B
    require(E>47,'second interval')
    cost=A(2).sqrt()*(-E*c*c).exp()*(P*M1/(2*E*c)+Q*M0/(2*E))
    require(cost<A('1e-75'),'second interval error')
    require(1000*A(n)**3*(-A('.001')*n).exp()<A('.0001'),'remote sum')
    require(pi*A(2).sqrt()*((A('.09')*pi*pi/(2*K)).exp()+nonnearest)+err+cost+A('.0001')<6,'M upper')
    require((1+2*A(8)**2).log()/A('7.5')<A('.66'),'saddle')
    require(A('.34')-2/(A(900)*8)-4*A('.512')/30>0,'saddle residual')
    require(A(900)/90>16*A('.09'),'saddle monotonicity')
    require((1+1/A(3))**2<A('1.8') and A('.001')*57600>1,'variance group')
    require(arb.pi()**2<A('.008001')*57600,'wave radius')
    require(A(4)/(2*(A('1.8')+4))>A('.01') and A(2).sqrt()*A('1.1')/A('.01')<200,'comparison tail')
    require(1+nonnearest<2 and (A('.09')*pi*pi/(2*K)).exp()+nonnearest<A('1.1'),'raw and center weights')
    require(g(U)>A('.08') and margin-cost-A('.0001')>A('.019'),'complete lower bound')
    require(2*3/A(30)*(3/A(n).sqrt()+A('1.5'))+10*3/A(30)*(1/A(n).sqrt()+A('4.001')/4)<3,'remote prefactor divided by n^2')
    print('density scalar upper rates, Taylor exterior and reciprocal',p(A(1))+(1-1/A(n))*z.log(),p(z)+(A('4.001')/6).log(),p(A('4.001')*(1+Y**2).sqrt()/K.sqrt())+(A(m_over_c)/Y).log())
if __name__=='__main__':
    ctx.prec=104
    main()
