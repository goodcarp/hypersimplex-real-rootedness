"""Interval and exact boundary checks for the high-ratio endpoint proof."""
from rational6 import require
from flint import arb, ctx, fmpq

ctx.prec = 100


def R(n,d=1):
    return arb(fmpq(n,d))


def main():
    for i in range(22*32,64*32):
        c = arb(R(2*i+1,64),R(1,64))
        a = c-2
        h2 = 1/((c/2)**3-1)
        h3 = 1/(a**3/8+a**4/81)
        hr = 24/a**4
        g1 = (1+1/c)*((c-1).log()/a-((c+1)/(c-1)).log())
        g2 = 2*(2+c)*(1+c/2).log()*h2
        g3 = c*c*h3/2
        gr = c*(c-1)/a.expm1()
        require((abs(g1) < R(1, 10) and g2 < R(1, 10) and (c * h2 < R(1, 10))),'abs(g1) < R(1, 10) and g2 < R(1, 10) and (c * h2 < R(1, 10))')
        require((g3 < R(1, 10) and gr < R(1, 10)),'g3 < R(1, 10) and gr < R(1, 10)')
        require(((c - 1) / (c + 1) > R(3, 4)),'(c - 1) / (c + 1) > R(3, 4)')
        require((9 * c * c * h2 * (1 + h2) / (2 * (2 + c)) < R(1, 4)),'9 * c * c * h2 * (1 + h2) / (2 * (2 + c)) < R(1, 4)')
        require((c * c * h3 * (1 + h3) < R(1, 4)),'c * c * h3 * (1 + h3) < R(1, 4)')
        require((c * c * hr * (1 + hr) < R(1, 4)),'c * c * hr * (1 + hr) < R(1, 4)')
        require(((c - 1).log() <= a / 4),'(c - 1).log() <= a / 4')
    c=R(64);d=R(968,1000)
    require(c**3>=72 and c-2>=d*c and 1>d,'quadratic tail floor')
    require(8/d**3<9 and 24/d**4<28,'power coefficients')
    require((c-1).log()>(c-2)/(c-1) and 1/(c-1)>1/(c-1)**2,'decreasing log quotient')
    require((1+1/c)*max((c-1).log()/(c-2),2/(c-1))<R(1,10),'first gradient')
    require((1+c/2).log()<c/8 and 1/(c+2)<R(1,8),'log tangent')
    require(9*(1/c+2/c**2)/4<R(1,10) and 9/(2*c)<R(1,10) and 28/c**2<R(1,10),'gradient continuations')
    require(81*(1+9/c**3)/(2*c**2)<R(1,4) and 9*(1+9/c**3)/c<R(1,4) and 28*(1+28/c**4)/c**2<R(1,4),'variance continuations')
    lam = 12
    eps = R(21,200)
    gamma = R(1,2)*(1-R(2,22))**2
    trig = R(5,2*lam)*(R(2,22*lam)+R(1,65))
    require((trig < eps - R(1, 10)),'trig < eps - R(1, 10)')
    require((R(22 * 65, 1) / (R(9, 2) * (R(9, 2) + 22)) < 12),'R(22 * 65, 1) / (R(9, 2) * (R(9, 2) + 22)) < 12')  # root slightly below 4.5
    u0 = R(89,20)
    require((R(22 * 65, 1) / (u0 * (u0 + 22)) > 12),'R(22 * 65, 1) / (u0 * (u0 + 22)) > 12')
    require((gamma * (R(2, 3) * R(24, 25)) ** 2 > eps),'gamma * (R(2, 3) * R(24, 25)) ** 2 > eps')
    up = lam*(gamma*(u0/(u0+1))*((u0+22)/(u0+23))-eps)
    lo = lam*(gamma-eps)
    # Gradient monotonicity needed only from u=2. At u<2 use its
    # actual elevated curvature, with the worst unit-step factor.
    small = (R(22*65,2*(2+22)))*(gamma*R(1,2)*R(23,24)-eps)
    require((up > R(13, 5) and small > R(13, 5) and (lo > R(73, 20))),'up > R(13, 5) and small > R(13, 5) and (lo > R(73, 20))')
    require((trig * lam < 1 and arb.pi() * (R(1, 22 * 12) + R(1, 65)) < 1),'trig * lam < 1 and arb.pi() * (R(1, 22 * 12) + R(1, 65)) < 1')
    upper_r, lower_r = (-R(13,5)).exp(), (-R(73,20)).exp()
    require((0 < upper_r < 1 and 0 < lower_r < 1),'0 < upper_r < 1 and 0 < lower_r < 1')
    tails = 7*(upper_r/(1-upper_r)+1/(1-lower_r)**2-1)
    require((tails < R(941, 1000)),'tails < R(941, 1000)')
    # Direct zero-term loss. T>53 since k=T+T^2/(lambda*c).
    require((53 + R(53 ** 2, 12 * 22) < 65),'53 + R(53 ** 2, 12 * 22) < 65')
    rate = (gamma-eps)/2
    require((2 * R(1, 53) < rate),'2 * R(1, 53) < rate')
    zero = 5*65/R(12).sqrt()*(-rate*53).exp()
    require((tails + zero < R(967, 1000)),'tails + zero < R(967, 1000)')
    require((2 * 2 * arb.pi() * R(1).exp() * (1 + R(1, 12 * 65)) / R(3, 4) < 49),'2 * 2 * arb.pi() * R(1).exp() * (1 + R(1, 12 * 65)) / R(3, 4) < 49')
    require((2 * arb.pi() * R(1).exp() * (1 + R(1, 12 * 65)) < 25),'2 * arb.pi() * R(1).exp() * (1 + R(1, 12 * 65)) < 25')
    print("1344 ratio slabs; gaps, nonzero tail, zero, total",up,small,lo,tails,zero,tails+zero)
    broken_r = (-R(3,2)).exp()
    require((7 * broken_r / (1 - broken_r) > 1),'7 * broken_r / (1 - broken_r) > 1')
    print("control: upper gap weakened to 1.5 exhausts budget",7*broken_r/(1-broken_r))


if __name__ == "__main__":
    ctx.prec=100
    main()
