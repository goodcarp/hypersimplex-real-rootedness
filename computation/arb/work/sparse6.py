"""Exhaustive activity and scale comparisons on the bounded part of the sparse proof."""
from fractions import Fraction as F
from flint import arb,ctx
from rational6 import A,require
ctx.prec=96
def f(x):
    if x.is_zero():return A(1)
    return x/x.expm1()
def angular(V):
    d=38/(64*A(V));t=16*A(30)/(31*64*A(V))
    return sum((1+d*h*(h+1))**-32 for h in (1,2,3))+(1+20*t)**-32*(1+(1+20*t)/(310*t))
def main():
    c0=F(22);small=mid=0
    while c0<10**6:
        c1=min(F(10**6),F((c0*103).__ceil__(),100))
        C=A(c1);c=A(c0);k=65
        while k<=100*c1**3:
            top=min((11*k+9)//10,(100*c1**3).__ceil__()+1)
            if A(k)*c>A('.001')*C.exp():break
            n=(C*top).min(A('.001')*C.exp())
            W=(2*(3*C/k).sqrt().asinh()).min(8)
            def chk(l,h):
                nonlocal small
                if n*(A(16)/(15*k)-l-A('.998')*c*f(16*h/15)).exp()<A('.45'):
                    small+=1;return
                require(h-l>A('.000001'),'small q '+str((float(c0),k,l,h)))
                m=(l+h)/2;chk(l,m);chk(m,h)
            chk(A(0),W);k=top
        W=(2*(3*C/65).sqrt().asinh()).min(8)
        for i in range(8,128):
            y=A(i)/128;Y=A(i+1)/128
            def test(l,h):
                nonlocal mid
                if i<64:
                    gap=A('.995')*(((-h/(1-y)).expm1()/(-h).expm1()).log())
                else:gap=(A('.998')*(-h).exp()).log1p()
                if (A(1).exp()*C/y)*(-l/(1-y)-c*gap/Y).exp()<A('.25'):
                    mid+=1;return
                require(h-l>A('.000001'),'large q '+str((float(c0),i,l,h)))
                m=(l+h)/2;test(l,m);test(m,h)
            test(A(0),W)
        c0=c1
    require((arb.pi()/61).cos()>A('.998') and (arb.pi()/33).cos()>A('.995'),'cosine floors')
    require((2*arb.pi()/65).cos()*2>1 and (arb.pi()/65).cos()>A('.998'),'doubled modulus')
    large=(1+angular('21'))*A('.45').expm1()
    budget=angular('12.01')+large+A(1)/18
    require(large>A('.006') and budget<A('.775658'),'all three charges')
    require(A('.001')*A('.4').exp()<A('.45'),'edge')
    require(f(A(128)/15)>A('.0016') and A('.995')*f(A(128)/15)*(A(16)/15).log()>A('.0001'),'large c radial floor')
    require(169*A(1).exp()*125*(-A('4.96')*5).exp()<A('.01'),'large w charge')
    c=A(10**6);slope=A('.998')*A('.0016')
    require(slope*c>(100*c**4).log()+1 and slope>4/c,'small sections beyond mesh')
    require(16*A(1).exp()*c*(-A('.0001')*c).exp()<A('.25') and 1/c<A('.0001'),'broad sections beyond mesh')
    require((A('.998')*(-A(8)).exp()).log1p()>A('.0001'),'large c doubling')
    require(2*(A(3)/100).sqrt()<A('.35') and arb.pi()**2*(A(16)/15)**2/2<6,'large rank')
    require(12+arb.pi()**2/(22*65)<A('12.01') and 12*(A(8)/15).exp()+arb.pi()**2/(22*65)<21,'angular budgets')
    require(F(8,4**5)*(5-F(4,4))/(1-F(1,4))**2==F(1,18),'geometric tail identity')
    print('high sections leaves',small,mid,'budget',budget)
if __name__=='__main__':
    ctx.prec=96
    main()
