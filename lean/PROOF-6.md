# Real roots of hypersimplex Ehrhart numerators

**Conditional theorem.** Every hypersimplex has a real-rooted Ehrhart
numerator. At every nontrivial reduced rank the roots are simple and
negative, except at (n,k)=(4,2), where the numerator is (1+x)^2.
The precise remaining hypothesis is 9,801 positive machine rows at
ranks 65 through 128. Chapter 10 identifies them and the four supplied
machine inputs. The analytic estimates have complete certificates.

The polynomial has two exact representations. Counting at the grid ends
compares the prescribed term with its opposite-parity neighbors. Other
nodes use binomial sections or a signed rational contour. The root filter
also gives a short absolute estimate with a rank-dependent split at small
rank. The sign at a node is always that of the same polynomial.

| Global quantity | Meaning |
| --- | --- |
| n,k,c,D | Ambient coordinate count, reduced rank, n/k, numerator degree |
| r_j,w,a,t | Sine radius, absolute log radius, -k log r_j, a/sqrt(n) |
| u,lambda | Active counting coordinate and grid curvature n/[u(u+c)] |
| b_h,z_h | Angular frequency (2h+1)pi and a+i b_h |
| K,sigma,A_s,M | Rational kernel, evaluation line, sum of squared tilted slopes, signed contour integral |
| T,J | Degree n-2 Taylor truncation of exp(nJ), and the generating exponent J(v)=alpha v+log(v/(2sinh(v/2))) |

Standard analytic inputs are Fourier inversion for integrable transforms,
the residue and Cauchy formulas, the beta integral, Jensen's inequality,
Cauchy-Schwarz and AM-GM. Euler's sums zeta(2)=pi^2/6 and
zeta(4)=pi^4/90 give the differentiated product constants. The
convolution and entropy arguments used for the probability constants
are given in chapter 2. All numerical hypotheses and commands are in
chapter 9, Certificate formulas and replay inventory.

## 1. Exact grid identities

PROVED. For integers k>=2 and n>=2k, the forward and reciprocal section sums, the pole polynomial and its integral all represent the same grid test (G).

The hypersimplex Delta_{k,n} is the intersection of [0,1]^n with sum x_i=k.
A lattice point of dilation d has integer coordinates in [0,d] summing to kd.
For 0<k<n the dimension is n-1 (the constant point k/n lies in the relative interior),
so its Ehrhart numerator, by definition, is the count series times (1-x)^n.

Let n>=2k, c=n/k, m=ceil(c), D=n-m and d_P=n-1 in the coefficient
identities. The lattice count E(dil) is the coefficient of z^(k*dil)
in (1+...+z^dil)^n, by recording each coordinate. Inclusion-exclusion
therefore gives sum_{i<k}(-1)^i binom(n,i) binom((k-i)dil+d_P-i,d_P).
At nonnegative integral dil a negative coefficient subscript gives
zero, in agreement with this polynomial binomial. The numerator H
is determined by H(x)=(1-x)^n sum_{dil>=0} E(dil)x^dil.

Put Hrev(X)=X^D H(1/X). For x>0 set

    S(x)=H(-x)/(1+x)^n
        =sum_{q=0}^{k-1} (-1)^q binom(n,q)/(k-q)
           sum_{v^(k-q)=-x} v^q/(1-v)^n.                         (F)

Expand (1-v)^(-n) into binom(n-1+d,d)v^d. For ell=k-q the
mean of v^(d+q) over v^ell=-x vanishes unless ell divides d+q.
At d+q=ell*i it equals (-x)^i. The surviving binomial is exactly
the q summand of the count at i,
and analytic continuation from 0<x<1 gives all negative arguments.
For the reverse kernel define Srev(x)=Hrev(-x)/(1+x)^n. Then

    Srev(x)=(-1)^D x^(D-n) S(1/x)
       =(-1)^(D+n) x^(-m) sum_{q=0}^{k-1} (-1)^q binom(n,q)/(k-q)
           sum_{v^(k-q)=-x} v^(n-q)/(1-v)^n.                      (R)

The first equality is polynomial reciprocity by definition; the
second substitutes the reciprocal of each root in (F).
For the sine radii r_j=sin(j pi/n)/sin((j+c)pi/n), 1<=j<D,
the two nearest roots of the first section are conjugate and
arg(1-r_j exp(-i pi/k))=j pi/n by sine addition. They give sign
(-1)^j. Write x_j=r_j^k. The radii strictly increase by differentiation: the
numerator of the ratio's derivative is (pi/n)sin(pi/k)>0.

For reversal the interior count at dilation dil is obtained by
replacing coordinates x_i by x_i-1: its alphabet is 0,...,dil-2 and
its target sum k*dil-n. Reflection of the polynomial binomial above
gives this interior count as (-1)^d_P E(-dil) for all integers dil>=1.
Indeed the new upper binomial index is (k-i)dil+i-1. For i<k
it is nonnegative, and terms i>=k give no contribution to the
coefficient for dil>=2 (at dil=1 the reflected binomials vanish).
Interior counts vanish for dil<m and are positive at m, by taking
km-n ones if m>=3, or all zeros at m=2. Applying powers of x d/dx
to the geometric series gives
sum_{dil>=1} E(-dil)y^dil=-(sum_{dil>=0}E(dil)x^dil)|_{x=1/y}.
It follows that the generating numerator of the interior count
at dil+m is y^D H(1/y). In particular deg H=D, its leading coefficient
is positive, and H(0)=1.

Put a=-k log r_j. Let t=a/sqrt(n) denote the signed scaled log radius in the contour calculations. On the active half use integer index j or D-j and coordinate u=j
or n-c-j, respectively. Then 2u+c<=n; at a central tie either
orientation works. The nonnegative log radius is w=|log r_j|.
The sine ratio at u is reciprocal to r_j on the reversed side.
At grid index j the prescribed sign, condition (G), is
(-1)^j S(r_j^k)>0. On reversal it is (-1)^(D-j) Srev(r_j^(-k))>0,
since the two polynomial evaluations differ in sign by (-1)^D and the remaining factor is
positive. The unscaled q=0 pair at r_j has precisely its prescribed
sign. In (R) write n-q=c(k-q)+(c-1)q in the exponent of each
individual root v=exp(-(kw+i(2h+1)pi)/(k-q)); thus the wave at q
relative to the same wave at zero has radial multiplier
exp[-(c-1)qw/(1-q/k)], with its corresponding complex phase. Formula
(F) has multiplier exp[-qw/(1-q/k)]. The factors exp[-c(kw+i(2h+1)pi)]
in (R) are independent of q; their moduli agree for all h. More precisely their phases exp(-i c(2h+1)pi)
are common across q at fixed h, not necessarily across h.
The identity sin(x)-x cos(x)=int_0^x v sin(v) dv proves that sinc(x)=sin(x)/x decreases on (0,pi). The sine ratio gives exp(w)<=1+c/u. With w<=2 sinh(w/2) this gives

    4 sinh^2(w/2)<=c^2/[u(u+c)],   |a|/sqrt(n)<=sqrt(lambda),
    a=-k log r_j,                    lambda=n/[u(u+c)].

Alternating full signs at the D-1 ordered interior nodes, with the
known signs at zero and negative infinity, yield D disjoint open
intervals containing roots. Their distinctness and simplicity follow
from the degree.

#### Pole polynomial and its integral

Let P(u)=E(u-1), F(X)=prod_{i=1}^d_P(X+i-k), and f_I be the density
of n independent uniforms on [0,1]. Inclusion-exclusion on the
continuous simplex gives the volume below level z as
sum_i (-1)^i binom(n,i)(z-i)_+^n/n!: translate the coordinates exceeding
one and subtract their orthants. Differentiation gives f_I(k)=sum_{i<k}(-1)^i binom(n,i)
(k-i)^d_P/d_P!>0 since the section has an open relative neighborhood of the interior point
(k/n,...,k/n); equivalently integrate over the first n-1 coordinates near it.
Expanding the polynomial binomials just obtained gives

    [u^s]P=[X^s]F/d_P! sum_{i<k}(-1)^i binom(n,i)(k-i)^s.

The factor with i=k in F is X, so the constant coefficient gives P(0)=0. Define C_pole(z)=sum_{p=0}^{n-2}
(d_P-p)![u^(d_P-p)]P z^p/(d_P! f_I(k)). For a>0, periodize
1_{x>=0} x^s exp(-a x+i pi x), s>=1, at period one. The Fourier
coefficients by integration are s!/(a+(2l-1)i pi)^(s+1);
absolute summability and continuity give the value at zero.
Since E(dil)=P(dil+1), the prefactor after summing all powers is

    H(-exp(-a))= -exp(a)(1+exp(-a))^n d_P! f_I(k)
                       sum_{l in Z} C_pole(a+(2l+1)i pi)/(a+(2l+1)i pi)^n.

The series is locally uniformly convergent on |Im a|<pi since
deg C_pole<=n-2. Analytic continuation gives every real a. The nearest
direction is exact: for z_0=a+i pi, J(v)=alpha v+log(v/(2sinh(v/2)))
and alpha=1/2-k/n, exp(nJ(z_0/k))/z_0^n equals
k^(-n) exp(-z_0)(1-exp(-z_0/k))^(-n), of sign (-1)^(j+1). Indeed 1-r_j exp(-i*pi/k) equals
sin(pi/k) exp(i*j*pi/n)/sin((j+c)*pi/n), with positive denominator,
and exp(-z_0) is negative real.
Here the exponential expression is single-valued; locally use
the log branch equal to zero at the origin.

To derive the integral identity on the entire pole-free strip, take T to be the Taylor polynomial of exp(nJ) through n-2.
The residue at z_res=0 of exp((X-k)z_res)/(1-exp(-z_res))^n d z_res is F(X)/d_P!,
by substituting v=exp(z_res)-1 and extracting [v^d_P](1+v)^(X-k+d_P).
Expanding before the substitution gives T_p=(d_P-p)![X^(d_P-p)]F/d_P!.
Set rho=k/n, alpha=1/2-rho, slope_i=(i-k)/n for 0<=i<=n and K(s)=prod_i(1+slope_i*s)^(-1)
(the rational kernel).
For -1/(1-k/n)<sigma<c close the line sigma+iR to the right.
The negative residues of K at n/(k-i), i<k, are
n(-1)^i(k-i)^d_P/[i!(n-i)!], since every remaining factor evaluates
to (j-i)/(k-i). Consequently int K(sigma+iy)dy=2pi f_I(k).
Insertion of (s/n)^p multiplies each residue by (k-i)^(-p).
The formula for [u^s]P above proves exactly

    C_pole(z)=int K(sigma+iy) T(z(sigma+iy)/n)dy / (2pi f_I(k)).

Each monomial is absolutely integrable as there are n nonconstant
denominator factors. The finite polynomial and sum over frequencies
can be interchanged with the integral: at each degree the angular
exponent is at least two and the rational monomial is integrable.
Choose any real -n/(n-k)<sigma<c. Every factor of K(sigma) is positive.
The contour chapters specify which sigma gives their quantitative bounds.
Set xi_i=slope_i/(1+slope_i sigma), A_s=sum xi_i^2, v=a sigma/n,
R_0=|a+i*pi|. Pairing conjugates and removing positive factors
means substituting the integral for C_pole in the sum, pairing l=h with
l=-h-1 (conjugate after y -> -y), and setting z_h=a+i(2h+1)pi. Thus

    M=(-1)^(j+1) sqrt(A_s)/2 Re sum_(h>=0) (R_0/z_h)^n
          int [K(sigma+iy)/K(sigma)] T(z_h(sigma+iy)/n) exp(-nJ(v)) dy.

Equivalently the normalization is

    M=(-1)^j H(-exp(-a)) pi sqrt(A_s) R_0^n /
      [2 (1+exp(-a))^n exp(a) (n-1)! K(sigma) exp(nJ(v))],

where A_s>0 since at least one slope is nonzero. The real exponential
and every denominator factor are positive. Thus M>0 iff (G) for either
sign of a and every such sigma. Its magnitude depends on sigma.
The finite Taylor polynomial T just defined is called the Todd polynomial below.

## 2. Positive tilted counts on the two active halves

PROVED GIVEN count-low-6.txt, count-five-5.txt, count-four-5.txt,
count-extension-5.txt, count-high-5.txt, count-infinite-5.txt and
endpoint-5.txt. For k>=129 the first two active indices always pass.
The curvature thresholds, taking the smaller at a shared endpoint,
are 8 on [2,4], 5 on [4,11/2], and 4 on [11/2,infinity).
For 65<=k<=128 and c>=22 the threshold is 12 and the first two also
pass. The following is one comparison of the positive tilted count
at the active index against its opposite-parity neighbors.

#### Positive counting kernel

At c=2 the tilt is zero and phi(v)=log(v+1) in both orientations; use limits in the tilt formulas below. Use the integer counting index j_act>=1 in the active orientation,
u=j_act originally or u=j_act+s_rev in reversal, s_rev=ceil(c)-c. Write B=1 or
c-1 respectively and L=u+B. At index i the count is C_cnt(v), the
coefficient of degree kv in (1+...+z^(v+B-1))^n, with
v=i or i+s_rev. In reversal this follows directly from
Ehat(dil)=(-1)^(n-1)E(-dil-ceil(c)). In detail, replace each ordinary
polynomial binomial of degree n-1 in E by its reflected binomial;
its upper index becomes (k-q)(dil+ceil(c))+q-1, precisely that for
the capped count above. The binomial is zero for insufficient degree.
The analogous interior counts at positive dilations below ceil(c)
vanish (their coordinate sum is less than n). Finally for a polynomial
E of degree n-1 one has the rational identity
sum_(dil>=1) E(-dil)y^dil = -[sum_(dil>=0) E(dil)x^dil]_(x=1/y),
by applying the power operators to the geometric sum. These facts
give the numerator y^D H(1/y) for Ehat over (1-y)^n.

At the active radius x=exp(-kw) the counting sum is
sum_{i>=0}(-1)^i C_cnt(v_i)x^i. On these rank domains the only tie r_j=1 has 2j+c=n, lambda=4n/(n^2-c^2)<1
and active index at least 3. At each counting
center w>0 and
the series converges absolutely. Divide by the positive central
weight C_cnt(u)x^j_act and multiply by (-1)^j_act. Its central term
is one. Only terms with odd displacement can decrease the result.

For real v>0 put
 phi(v)=min_(theta>=0) {log[(1-exp(-theta*L))/(1-exp(-theta))]+theta*v/c},
now using L=v+B. At theta=0 use the continuous limit. At a physical v
the tilted law on 0,...,L-1 has mass proportional to exp(-theta i).
At the minimizing tilt its n-fold sum has mean kv. Exactly,

    C_cnt(v) = exp(n phi(v)) Pr(sum=kv).

This representation performs all cap inclusion-exclusion in a
positive kernel. At v=0 the count and the entropy weight are both 1.
The reverse zero index may instead have v=s_rev>0.

Write beta=v/c, mu=1/(exp(theta)-1), h_tilt=1/(exp(theta*L)-1), G=mu(1+mu),
b_cnt(v)=beta(1+beta). The saddle equation is beta=mu-L*h_tilt. The derivative
of its right side in theta is -V, V=G-L^2*h_tilt*(1+h_tilt)<G, with V>0 since
sinh(L*theta/2)>L sinh(theta/2). At theta=0 the mean is (L-1)/2>=beta (use the uniform tilt at equality) and at
infinity it is zero. This proves existence and uniqueness for v>0.
At uniform tilt c=2 take limits, or differentiate log(v+1) directly.
The derivative and curvature for c>2 are phi'=theta d_tilt, d_tilt=1/c+h_tilt, and

   -phi''=d_tilt^2/G + h_tilt(1+h_tilt)G/V (theta-d_tilt*L/G)^2.

Indeed implicit differentiation gives theta'=-(d_tilt-theta*L*h_tilt*(1+h_tilt))/V, and
with H_t=h_tilt(1+h_tilt), direct differentiation gives
(d_tilt-theta L H_t)^2/V+theta^2 H_t. Its numerator over V is
d_tilt^2-2 d_tilt theta L H_t+theta^2 H_t G since V+L^2 H_t=G.
Completing the square gives the displayed identity. For c>2 and L>=2, L-1>=v, with cbar=c-2, evaluate
the mean at theta_low=log(1+cbar/v). The third derivative of (1+x)^L is nonnegative for x>=0, so its quadratic Taylor lower bound for
(1+cbar/v)^L-1 is at least c*L*cbar/(2v), since L-1>=v. Hence that mean is
at least v/cbar-2v/(c*cbar)=v/c, and theta>=theta_low. Consequently mu<=v/cbar, G<=v(v+cbar)/cbar^2 and d_tilt>=1/c. The nonnegative square then gives

    -phi'' >= (cbar/c)^2/[v(v+c)].

Originally v>=1 suffices. In reversal L-1=v+c-2>=v, and L>=2 means v>=3-c (in particular c>=3 suffices for v>0). The squared identity gives global concavity for every real v>0 with L>1 on the forward and reverse families, including 0<v<1 forwards.

#### Relative count loss

In the rest of this high-ratio calculation assume c>=22. At all nonzero counting indices (i>=1) we have (3/4)b_cnt<=V<=b_cnt.
For the upper bound subtract b_cnt from V to get
L*h_tilt*[coth(theta/2)-L coth(L*theta/2)]<0 since x coth(x) increases
(differentiate, using sinh(2x)>2x). For the lower bound use G>=b_cnt
and the bounds below for L^2*h_tilt*(1+h_tilt)/b_cnt.

- At original v=1 the Bernoulli variance ratio is (c-1)/(c+1).
  At v=2 put h2=1/[(c/2)^3-1]>=h_tilt. The loss is at most
  9c^2 h2(1+h2)/[2(2+c)].
- At original v>=3, the cubic and quartic terms in
  (1+cbar/v)^(v+1)-1 are at least cbar^3/8 and cbar^4/81. Indeed the quartic
  coefficient after division by v^4 is
  (1-1/v^2)(1-2/v)/24>=1/81. Put h3=1/(cbar^3/8+cbar^4/81).
  Since (v+1)^2<=v(v+c), the variance loss is at most c^2 h3(1+h3).
- In reversal the quartic term gives h_tilt<=24v/(L cbar^4), since
  L-1,L-2,L-3>=v. Thus the loss is <=c^2 hr(1+hr), hr=24/cbar^4.

A finite log-concave
law with interval support and integer mean mu_int has probability p_mean at mu_int satisfying
p_mean>=1/sqrt(2 pi e (variance+1/12)). Concave linear interpolation
of log p gives log p_mean>=sum p_i log p_i. Adding independent uniform
noise on [-1/2,1/2] preserves the discrete entropy value and adds 1/12 to
the variance. Its entropy is bounded by the entropy of the Gaussian
with that variance, by integrating log(rho_ent)<=rho_ent-1 against the density
with rho_ent the ratio of the Gaussian density to that density.

Also max p<=sqrt(2/variance). To prove this let mode be a maximizing integer with
p=p_mode. On the right let A0=Pr(X>mode). The ratio of successive survival
probabilities from mode on decreases, since the survival probability
divided by the initial point mass is a sum of products of successive
mass ratios, decreasing on translation. Therefore
Pr(X>=mode+i)<=A0 [A0/(p+A0)]^(i-1) for i>=1. Multiplication by
2i-1 and summation bounds the right second moment about mode by
A0(1+A0/p)(1+2A0/p). Apply the reflected bound on the left and use
the sum 1-p of the two tail masses to get variance <=
E[(X-mode)^2] <= (1-p)(2-p)/p^2. This proves the bound also for a
one-sided support. The tilted convolution is log-concave: the
Toeplitz matrix of a log-concave sequence of interval support has
nonnegative two-by-two minors by the ratio test, and Cauchy-Binet
preserves them on multiplying the matrices (convolving). This applies
to the geometric weights. Explicitly a translation minor is a_p a_q-a_x a_y
with x<=p,q<=y and x+y=p+q. It is nonnegative by concavity of log a
on its interval support (if the outer product vanishes, this is immediate).
For a convolution kernel C(i,j)=int A(i,l)B(l,j) dl, expand its two-by-two
determinant into a double integral. Exchange the two middle variables on
the half l_1>l_2. On l_1<l_2 what remains is exactly det A * det B,
both determinants in increasing row and column order. The diagonal contributes
zero. Use counting measure for lattice kernels and Lebesgue measure for
densities. A convolution of interval supports has interval support. Adjacent
minors give discrete log-concavity, and symmetric two-point minors give
midpoint log-concavity for the continuous densities (then use continuity in
the interior). Iterate for independent summands.

As n b_cnt(u)=k^2/lambda>k>=65, these probability bounds imply

    C_cnt(v)/C_cnt(u) <= 7 sqrt(b_cnt(u)/b_cnt(v)) exp(n[phi(v)-phi(u)])
                      for the other nonzero indices;
    exp(n phi(u))/C_cnt(u) < 5k/sqrt(lambda).

At index zero we only use C_cnt(v)<=exp(n phi(v)), valid also at the boundary.

#### Transfer to the prescribed sine grid

Put a0=k log(1+c/u) and a_abs=kw, the active unsigned log radius. For c>=22, at every physical center and at every real u>=7 in either family,
|n phi'(u)-a0|/lambda<1/10. Here are the details. Holding u,L fixed
define F_grad(v_aux)=(1/c+v_aux)log(1+1/(beta+L*v_aux)). Then phi'(u)=F_grad(h_tilt) and
a0/n=F_grad(0). Its derivative at x=beta+L*v_aux is

    log(1+1/x)-1/(1+x) - B/[c x(1+x)].

The first two terms together form a positive decreasing function,
at most log(1+1/x) and at most 1/[2x(1+x)]: multiplication by
x(1+x) gives integral_0^1 x(1-v_aux)/(x+v_aux) d v_aux. Consequently the
normalized gradient error is bounded by h_tilt times the larger of Bc
and min(c^2/2,u(u+c)log(1+c/u)). At original u=2 use h2 from
above and the logarithmic alternative, at u>=3 use c^2 h3/2.
At u=1 direct substitution gives the signed normalized error
(1+1/c)[log(c-1)/(c-2)-log((c+1)/(c-1))].
For reversal theta*L>=c-2 by log(1+x)>=x/(1+x) and the bound theta>=theta_low.
Use c(c-1)/(exp(c-2)-1). On real v>=7 the Taylor lower bounds through quartic order hold since L>=8, including nonintegral L. The mean and its derivative used here are analytic in L. The losses and gradients on [22,64] are scalar interval conclusions of
endpoint6.py, not consequences of taking the single corner c=22. The unbounded extension is proved below.

For the next high-ratio comparison assume lambda>=12. Since u<k/lambda, the larger sine argument is at most
pi(1/(c lambda)+1/k)<1. Both sines increase and a_abs>0. On (0,1)
0<=1/angle-cot(angle)<=angle/2: sin(angle)-angle cos(angle)=integral_0^angle v_int sin(v_int) d v_int<=angle^3/3,
and sin(angle)>=5*angle/6. Integration of the logarithmic sinc derivative gives

   0<=(a0-a_abs)/lambda <= (5/(2 lambda))(2/(c lambda)+1/k)<1/200.

We use epsilon=21/200 for |a_abs-n phi'(u)|/lambda.

#### All other terms of the high-ratio count

Let gamma=(1-2/22)^2/2. Integrate the curvature with its triangular
weight over a unit step. The upper neighbor entropy gap at the actual
a_abs is at least
Gap(u)=n[gamma/((u+1)(u+c+1))-epsilon/(u(u+c))].
The lower neighbor gap is at least (gamma-epsilon)lambda, also for
the original boundary u=1: there
phi(1)-phi'(1)=log(c/(c-1))-log(c-1)/[c(c-2)]>=3/(4c),
using log(c-1)<=(c-2)/4. The latter gives a larger gap. Boundary
values of phi agree with the limits from above, e.g. at zero use
the unrestricted geometric entropy tending to zero.

For u>=2, Gap decreases, since
gamma [u(u+c)/((u+1)(u+c+1))]^2 (2u+c+2)/(2u+c)>epsilon.
At the solution u12 of lambda=12 one has u12>89/20, as is checked
at k=65,c=22, where u12 is smallest. Therefore Gap(u)>=Gap(u12)>13/5.
At 1<=u<2 use lambda>=65*22/[2(2+22)] and the ratio of denominators
at least (1/2)(23/24). This gives the same gap. Indeed u12 solves u(1+u/c)=k/12, increasing in k and c since the left side increases in u and decreases in c. The lower gap is
>73/20 in every case.

Concavity propagates the two bounds geometrically over each tail.
On the upper side sqrt(b_cnt(u)/b_cnt(v))<=1. For v=u-h at nonzero index it
is <=u/v<=h+1. With r=exp(-13/5), r_down=exp(-73/20), the normalized
nonzero tails are at most 7[r/(1-r)+(1-r_down)^(-2)-1]<0.941.

For the zero term retain (gamma-epsilon)lambda per step. Since
j_act>u/2 its mass is <=5k/sqrt(12) exp[-(gamma-epsilon)curv_u/2],
curv_u=lambda u and k=curv_u+curv_u^2/(lambda c). At fixed k this curv_u increases in
lambda c>=264. For lambda c=264, curv_u>53 at k=65, and the bound
decreases thereafter: d(log k)/d curv_u=1/curv_u+1/(264+curv_u)<2/53.
Hence the zero contribution is at most
(325/sqrt(12))exp[-(gamma-epsilon)53/2]. Adding the unrounded
budgets gives <0.967. The sign follows by absolute convergence at
-exp(-a_abs) and the positive denominator.


For c>=64 the same scalar inequalities follow without a compactification
of the ratio. Write cbar=c-2>=.968c. Then h2<=9/c^3, h3<=9/c^3
(using 8/.968^3<9), hr<=28/c^4. Both terms in the difference
defining the displayed v=1 gradient g1 are nonnegative, with log(c-1)/(c-2)<=log(63)/62
by differentiation, and log((c+1)/(c-1))<=2/63. Multiply their
maximum by 65/64. For the v=2 bound g2=2(2+c)log(1+c/2)h2 use log(1+c/2)<=c/8 for c>=64
by its derivative and the corner. Then g2<=9(c+2)/(4c^2)<.1.
The forward v>=3 and reverse gradient bounds are <=9/(2c)
and 24c^2/cbar^4, respectively, both <.1. Here c*h2<=9/c^2<.1 and the reverse estimate uses exp(cbar)-1>=cbar^4/24. Substitution gives the
three variance losses <1/4; for example c^2 h3(1+h3)
<=9(1+9/64^3)/64. The Bernoulli ratio exceeds 3/4 and
log(c-1)/(c-2)<1/4. Indeed h2<=9/c^3 is equivalent to c^3>=72. The logarithm
log(c-1)/(c-2) decreases since log x>1-1/x for x>1.
The gap c/8-log(1+c/2) has positive derivative for c>=64.
Writing cbar>=.968c leaves only sums of positive negative powers
of c in the three variance ceilings: 81(1+9/c^3)/(2c^2),
9(1+9/c^3)/c and 28(1+28/c^4)/c^2. Their derivatives are negative.
The Bernoulli ratio increases. All other high-ratio constants use only
the lower bounds on c,k. Thus the same high-curvature argument
continues to infinity. For its first two indices, u<3 and
lambda>=65/[3(1+3/22)]>12.

#### A scale-free tilt identity

For 2<=c<=22 continue with the same capped count. Define rho=1/c, delta=1/v, tau_L=1/L=delta/(1+B*delta), p_tilt=theta*L, and

    g(x)=1/x-1/expm1(x),    g(0)=1/2,
    J_grad(x)=(x-log(1+x))/x^2,  J_grad(0)=1/2.

Here g is the mean of the density proportional to exp(-xy) on
0<=y<=1, by direct integration. Its derivative is minus the variance,
so g decreases and |g'|<=1/4 (a variable in [0,1] has variance at most mu(1-mu) at mean mu), including at zero. Also
J_grad(x)=integral_0^1 y/(1+xy) dy decreases for x>=0, and |J_grad'(x)|=int_0^1 y^2/(1+xy)^2 dy<=1/3.
The exact saddle and gradient equations become

    0 = g(p_tilt)-rho+tau_L(B rho-g(p_tilt*tau_L)),
    phi'(v)=tau_L+tau_L^2 p_tilt(B rho-g(p_tilt*tau_L)).

Indeed beta=mu-L*h_tilt=L g(p_tilt)-g(p_tilt*tau_L), and phi'=theta(rho+h_tilt).
The first left-hand expression viewed as a function of p_tilt decreases:
at tau_L>0 this is the truncated mean divided by L minus a constant.
At tau_L=0 it is g(p_tilt)-rho. The zero at p_tilt=0 for c=2 is included.

Writing phi0'(v)=log(1+c/v)/c eliminates the singularities at delta=0:

    Delta=v(v+c)(phi'-phi0')
      =(1+c*delta)[c J_grad(c*delta)-B/(1+B*delta)
                 +p_tilt(B rho-g(p_tilt*tau_L))/(1+B*delta)^2].                 (1)

This is an identity before any estimate. The leading 1/v terms have
canceled. It allows the limit v=infinity in the certificate.

For 2<=c<=11 bound (1) on closed rectangles in c and
delta=1/v in [0,1/7]. Monotonicity of g and J_grad encloses each at its
two endpoints, with the removable limits at zero. Start p_tilt in [0,32]
and certify a negative upper residual. Two bisections of 13 steps,
one preserving only positive lower signs and one only negative upper
signs, bound the root uniformly. The initial lower endpoint may
remain zero. Substitution in (1) accepts only a strict enclosure of
abs(Delta)<epsilon for the gradient epsilon in the row below. The limit delta=0 is included. On [11,22] use
c^2/(2((1+(c-2)/7)^8-1)) and c(c-1)/expm1(c-2), respectively.
Indeed (1+(c-2)/v)^(v+1) increases for v>=7: with x=(c-2)/v the
sign of the logarithmic derivative is that of
(1+x)log(1+x)-x-x/v. The first difference is at least x^2/(2(1+x))
by integration, and c-2>=2(1+x). These bounds follow from the
displayed derivative of F_grad at fixed L and the tilt floor.

#### Local probabilities at integer means

At every nonzero index b_cnt/3<=V<=b_cnt. For the lower bound express
any decreasing mass p_i as a mixture of uniforms on 0,...,m with
weights (m+1)(p_m-p_(m+1)). With B_mix=m/2 the mixture formula is
V=b_cnt/3+(4/3)Var(B_mix). The upper bound follows from x coth x above.

Let X have mass proportional to r^i on i=0,...,L-1, L>=2, 0<r<=1,
variance V. At every real freq,

    |E exp(i*freq*X)|^2 <= 1/(1+4V sin^2(freq/2)).

First write s_freq=sin^2(freq/2), B_unif=(L^2-1)/3. The squared modulus of the
uniform characteristic function is <=1/(1+B_unif s_freq). It suffices by
symmetry to take x=freq/2 in [0,pi/2]. On the first lobe the square
of sin(Lx)/(L sin x) is a product of factors (1-s_freq/s_i), all at
most one and nonnegative, with roots s_i=sin^2(i*pi/L). Indeed its
simple zeros in x give paired double zeros in s_freq, with a single
factor at s_freq=1 for even L. This polynomial identity also follows by
pairing conjugate roots of the geometric sum or from the multiple-angle
formula, with constant coefficient 1 and degree L-1. Its linear
coefficient is -B_unif by the Taylor expansion at zero. The product
is <=exp(-B_unif s_freq)<=1/(1+B_unif s_freq) on the first lobe, by log(1-u)<=-u.
Beyond the first zero use sin^2(Lx)<=1: there
s_freq>=sin^2(pi/L)>=4/L^2>=3/(2L^2+1), so L^2 s_freq>=1+B_unif s_freq.

For r=exp(-tilt_a)<1, put h=r/(1-r), hL=r^L/(1-r^L). Direct evaluation
of the geometric series gives squared modulus
[1+4 hL(1+hL) sin^2(L*freq/2)]/[1+4h(1+h)s_freq], with
V=h(1+h)-L^2 hL(1+hL). Moreover 4V<=B_unif. In fact
4V=csch^2(tilt_a/2)-L^2 csch^2(L*tilt_a/2) decreases from B_unif since
x^3 cosh(x)/sinh^3(x) decreases. Its log derivative test is
3sinh(2x)<2x(2+cosh(2x)), which follows term by term from the
series, strictly from fifth order. Put A=4L^2 hL(1+hL).
The preceding uniform bound gives at most
[1+(A+B_unif)s_freq]/[(1+B_unif s_freq)(1+(A+4V)s_freq)]. Multiplication by 1+4V*s_freq
costs at most one in this comparison since A*4V<=A*B_unif.

### Local probability at integer counts

For n>=132 independent copies, z=nV>=65/3, Fourier inversion on
[-pi,pi] bounds every point mass by .425/sqrt(z). On |freq|<=1 use
sin(|freq|/2)>=(23/24)|freq|/2 and extend the majorant to the whole
line. Since (1+x/n)^n increases in n, the full integral in units
1/sqrt(z) is bounded by

    sqrt(132) Gamma(65.5)/(2 sqrt(pi) (23/24) Gamma(66)).

This is the elementary beta integral after rescaling. On the rest of
the interval use sqrt(z)(1+4 sin^2(.5) z/132)^(-66). Its maximum
is at z=65/3 by differentiation. The two contributions sum to <.425.

Combining the unrounded universal upper with the entropy lower bound
above gives the ratio prefactor 3.05 in units sqrt(b_cnt(u)/b_cnt(v)),
since (upper)*sqrt(6 pi e(1+1/780))<3.05. Leave the zero-index
charge at 5 sqrt(n b_cnt(u)). Sharper prefactors on c>=4 follow next.

The exact variance is V=b_cnt-L(L-1-2 beta)/expm1(p_tilt), by inserting
mu=beta+Lh into V. Its relative deficit is bounded above by

    c^2(1+B delta)(1-2/c+(B-1)delta) /
                  [(1+c delta) expm1(p_lower)].

In fact (b_cnt-V)/b_cnt=L(L-1-2beta)/[b_cnt expm1(p_tilt)]; divide numerator
and denominator by v^2 and insert beta=v/c. The numerator is nonnegative on the asserted strips. For 0<=delta<=1
lower-bracket p_tilt with the same residual, 13 updates from [0,32],
keeping a trial only on a strictly positive sign. Even a root above
32 satisfies the resulting lower bound. A zero lower bracket refuses.
Bisect rectangles until V/b_cnt exceeds the row's floor v_*.
The fourth central moment of this truncated geometric is at most
b_cnt(1+9*b_cnt). To prove it, compare with the ordinary geometric law on
the nonnegative integers of mean beta. Its parameter is smaller
than the truncated one's: truncating that ordinary law decreases
the mean, and the mean increases with the parameter. Thus the
truncated-to-ordinary mass ratio increases on the finite support,
then drops to zero. The difference of the masses is positive on
an interval and nonpositive on either side. Its total and first
moment vanish. For any convex function subtract its affine secant
through the two sign crossings (take crossings between consecutive
integers). The residual is nonpositive between them and nonnegative
outside, so its expectation under the truncated law is no larger.
The two crossings exist unless the laws coincide, by the two moment
equalities; the usual piecewise linear interpolation handles a
one-integer positive interval. Apply to (x-beta)^4. The ordinary
geometric factorial moments are r! beta^r for order r by differentiating its
generating function, giving its fourth central moment b_cnt(1+9*b_cnt).
Cauchy-Schwarz gives E|X-beta|^3<=sqrt(V E[(X-beta)^4]); this bounds the standardized absolute third moment by
sqrt(b_cnt(1+9*b_cnt))/V <=  sqrt(9+1/b_cnt)/v_* when V>=v_* b_cnt. Use the row's variance fraction and lower bound on beta. The factor 3/2 applies to rows with v_*=2/3.

Put z=nV. If K_3 bounds E|X-beta|^3/V^(3/2), the centered
standardized characteristic function at s_std/sqrt(n) has real part
>=1-s_std^2/(2n) and imaginary part of size <=K_3 s_std^3/(6 n^(3/2)),
by the cosine and sine remainders. Its nth power thus has real part
at least (1-s_std^2/(2n0))^n0 cos(phase_std), where
phase_std=(K_3/sqrt(n))_upper s_std^3/[6(1-s_std^2/(2n0))]. Here n>=n0,
the power increases with n, and phase_std<pi/2 is checked. Integrate by
right endpoint rectangles of width .01 up to X. Above X and below
lattice frequency 1 the chord majorant (1+a_chord s_std^2/n0)^(-n0/2),
a_chord=(23/24)^2, costs at most
(1+a_chord*X^2/n0)^(1-n0/2)n0/[2*a_chord*X(n0/2-1)], using the tangent to s_std^2.
Subtract this from the rectangle sum and divide by pi. Subtract
also sqrt(z0)(1+4 sin(.5)^2 z0/n0)^(-n0/2), which is decreasing in
z>=z0 by the checked log derivative. This gives a lower mean mass
in units 1/sqrt(z). The ratio prefactor is .425/(lower sqrt(v_*)).

The Fourier and gradient rows are certified by count-low-6.txt
(oddcount6.py 7-28, counting6.py 33-38), count-five-5.txt
(fivecount6.py 8-56), count-four-5.txt and count-extension-5.txt
(variance6.py 9-85), count-high-5.txt (counting6.py 8-32), and
count-infinite-5.txt (infinite_count6.py 5-38). Endpoint losses use
endpoint-5.txt (endpoint6.py 12-37). These are numerical conclusions; their actual theorem floor is k=129. In the first four rows we
may weaken the variance floor to z>65 v_* from z=nV>=n b_cnt v_*>k v_*.
Rows two through four weaken n>=129 c to floor(65 c_min). Row one uses
n>=258>132 for the beta integral. Rows five and six take n0=129 c_min
and z0=129 v_*. At ranks 65..128 only the earlier c>=22, threshold-12
argument with prefactors 7 and 5 is claimed.

| c | v_* | n0 | z0 | X | beta lower for K_3 | prefactor | gradient epsilon | threshold |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 2..4 | 1/3 | 132 | 65/3 | entropy lower | - | 3.05 | .19 | 8 |
| 4..5.5 | .54 | 260 | 65*.54 | 2.6 | 2/11 | 1.57 | .165 | 5 |
| 5.5..6 | 2/3 | 357 | 130/3 | 3 | 1/9 | 1.4 | .115 | 4 |
| 6..9 | 2/3 | 390 | 130/3 | 3 | 1/9 | 1.4 | .095 | 4 |
| 9..22 | 2/3 | 1161 | 86 | 3 | 1/22 | 1.4 | .115 | 4 |
| >=22, k>=129 | 3/4 | 2838 | 129*.75 | 3 | see below | 1.4 | .1 | 4 |

In the last row K_3/sqrt(n)<=sqrt((9/22+1)/129)/.75 since beta>=1/c.
Thus its Fourier bound extends to unbounded c, including c growing
with k. The relative gradient bound above applies for every real
v>=7 in this row. The first two rows overlap at c=4.

#### Adjacent gaps and opposite-parity tails

For active u>=8, integrate the gradient error epsilon/[v(v+c)] on
both unit steps. Write K_c(v)=1/[v(v+c)]. The reference upper gap,
divided by n, is the triangular integral of K_c(u+h) with weight
1-h, 0<=h<=1. This exceeds half its unweighted integral, by the
nonnegative covariance of two decreasing functions (integrate the
product of their pairwise differences). Jensen gives mean
K_c(u+h)>=K_c(u+.5). Below u, the triangular reference integral
is at least K_c(u)/2, and convexity bounds the error integral above
by (K_c(u-1)+K_c(u))/2. The exact sinc loss follows by integrating
0<=1/x-cot x<=x/2 from pi*u/n to pi*(u+c)/n:
(a0-a_abs)/k<=pi^2(1+2u/c)/(4k^2). Its sign helps the lower gap.
With c0 a ratio floor, Lambda0 the row threshold, the adjacent
gaps are at least lambda U_c and lambda V_c with

    U_c=(.5-epsilon)(8/8.5)(8+c0)/(8.5+c0)-trig,
    V_c=.5-epsilon*(1+(8/7)(8+c0)/(7+c0))/2,
    trig=pi^2/(4 Lambda0)[1/65+2/(Lambda0(8+c0))].

This uses u/(ck)=1/[lambda(u+c)]. The row at c0=2 uses the looser
(5/(2 Lambda0))(2/(c0 Lambda0)+1/65), also from the sinc integral.
Before the sine correction the upper gap divided by n is at least
(.5-epsilon) times the unweighted integral, by the preceding covariance
bound, and hence at least (.5-epsilon)K_c(u+.5). In the lower gap use
the trapezoid upper for the error. Each x/(x+d) increases in x for d>0
and (x+d)/x decreases. This makes u=8,c=c0 adverse for the factors. The large sine argument is
at most pi(1/k+1/(c lambda))<1.

Concavity propagates each gap. The upper odds cost r/(1-r^2);
the lower first odd term costs (8/7)t0 and every later nonzero
odd displacement h costs (h+1)t0^h, by the sqrt(b_cnt)-ratio.
Here r=exp(-Lambda0 U_c), t0=exp(-Lambda0 V_c). The total is

    prefactor [r/(1-r^2)+(8/7)t0+4t0^3/(1-t0^2)+2t0^5/(1-t0^2)^2]
      +5 sqrt(Lambda0)*8*(1+8/c0)*exp(-7 Lambda0 V_c).

The zero term before taking the corner has u in place of 8 and
lambda in place of Lambda0 because the integer index exceeds u-1.
Its logarithmic derivatives in lambda,u are negative by
7V_c>1/(2 Lambda0) and Lambda0 V_c>1/8+1/(8+c0). The budgets computed by the row programs just cited, in
row order, are .853, .852, .866, .778, .866, .866 (rounding up).
The last two rows may use c0=5.5, epsilon=.115 for this comparison: raising c0 improves U_c,V_c and shrinks the
zero prefactor, while lowering epsilon improves both gaps.

For indices j_act=3,...,7 and c<=22 use the exact entropy secants.
Let P_i=phi(v_i) at counting index i, and
A_sec=log(1+c/u). Define the lower bounds on per-rank gaps

    U=A_sec-pi^2(1+2u/c)/(4k^2)-c(P_(j_act+1)-P_j_act),
    V_sec=c(P_j_act-P_(j_act-1))-A_sec,      Z=c(P_j_act-P_0)-j_act*A_sec.

Here the sine arguments are <1: the larger is at most
(pi/65)(1+8/2)<1. The sinc bound therefore applies without imposing
a curvature hypothesis at j_act=1,2. Global concavity bounds the upper tail by a
geometric series. There are only j_act-1 nonzero lower indices; keep
their individual b_cnt-ratios. A sufficient upper bound on the total is

    p_* { exp(-kU)/(1-exp(-2kU))
        + sum_(1<=h<j_act, h odd) sqrt[b_cnt(u)/b_cnt(v_(j_act-h))] exp(-hkV_sec) }
        +5 sqrt(k u(1+u/c)) exp(-kZ).                      (2)

The last term takes its own secant all the way to the zero index.
In particular the reversed residue is retained even at index zero.

The secant calculation in the ratio-row scripts checks (2) <0.99 over each entire c interval
[m-1,m], m=3,...,22, with fractional residue m-c in reversal.
For fixed m every alphabet length is constant and the mean v_i/c
decreases with c. The tilted entropy as a function of the mean is
increasing up to the uniform mean: its derivative is -log(r)>=0
with r=exp(-theta). Thus the endpoint mean values bound P_i on the
whole slab. Each entropy value is certified by bracketing the
monotone alphabet mean in r by rational bisection, with an exact
rational fallback for an ambiguous sign. At zero or the uniform mean
the entropy is evaluated directly. Bounding log(sum r^i) and
-beta log(r) separately on that bracket encloses the minimum.
Subsequent operations in (2) are outward-rounded. Use the lower
endpoint bound k0=max(65,Lambda0 u_min(1+u_min/c_max)) for j_act>=3,
and k0=65 otherwise. Positive U and V_sec (V_sec only when used), and
k0 Z>1, are verified on each accepted leaf. Hence both the sine
loss and (2) are covered for all larger ranks by monotonicity,
including the sqrt(k) factor. The first/last slabs include the
one-sided limits at changes of ceil(c). The .99 comparisons in oddcount6.py 29-53 and secants6.py 53-89
produce the secant leaf counts in the corresponding row transcripts.


The k0 in (2) is a lower bound in an exponent, independent of the
physical rank floor needed to prove p_*. Use the table's p_* for i>=3. For indices 1,2 use all displacements,
upper denominator 1-exp(-kU), constant 11 (from V>=b_cnt/3 and the elementary
probability inequalities: sqrt(12 pi e(1+1/780))<11), and k0=65. At c=2 include the singleton
m=2 in both orientations, besides the one-sided limit m=3. Every
integral c>2 uses m=c at the right end of its proper slab. At the
first index V_sec is unnecessary. The ratio tests and zero term are
strict at the accepted leaves.

Finally if c>=22 and k>=129 and 1<=i<=7 then u<8 and
lambda>=129/[8(1+8/22)]>11. Repeat the high-ratio concavity
calculation with threshold 11 and rank 129. With gamma=(1-2/22)^2/2
and epsilon=.105 the upper gap is at least the lesser of
11[gamma(8/9)(30/31)-epsilon] and
129/[2(1+2/22)] [gamma(1/2)(23/24)-epsilon].
The threshold root now exceeds 8. The lower gap is 11(gamma-epsilon).
Let r,t0 be the exponentials of the negative gaps. Use only odd
offsets, bounding the lower by (h+1) at all h. The prefactor 7
gives 7[r/(1-r^2)+2t0/(1-t0^2)+2t0^3/(1-t0^2)^2].
In the previous zero-term estimate replace 53 by 90 since
90+90^2/(11*22)<129. With 5*129/sqrt(11) before the exponential
the total is <.921. This concludes the single counting comparison.

## 3. Radial and angular section bounds

PROVED. Write ell=k-q, y=q/k, scale=k/ell, w=|log r_j|, and
R_ell=|1-exp(-(kw+i*pi)/ell)|. Let Lambda be an upper bound on lambda.
Chapter 1 gives w<=2 asinh(sqrt(Lambda*c/k)/2). Write f_rad(x)=x/expm1(x)
with its limit 1 at zero. Dividing one nearest term by the q=0 principal
pair and folding conjugates gives at most
scale binom(n,q) exp(-eta*q*scale*w)(R_k/R_ell)^n, with eta=1 or c-1.
At fixed q the ratio of any other folded pair to this nearest pair
is the relative angular factor below. Counting a real terminal with
weight 1/2, the sum of all possible pair weights is ell/2. Thus
charging every root at its nearest modulus replaces the leading
scale=k/ell by k/2 for the entire q section.
The real terminal is a single term and can be charged as a pair.

For the angular estimate use
omega_ell=4 ell^2(sinh^2(scale*w/2)+sin^2(pi/(2ell)))/n.
Since 1-exp(-scale*w)<=scale(1-exp(-w)), omega_ell<=Lambda exp((scale-1)w)+pi^2/n.
The exact relative squared increment is
4 ell^2 sin(h*pi/ell) sin((h+1)*pi/ell)/(n omega_ell).
For the following angular estimate assume n>=64 and ell>=61. Then the first three products give a coefficient >=38 times
h(h+1) after multiplication by 4 ell^2, by sin x>=x(1-x^2/6)
and 4pi^2(1-(4pi/61)^2/6)^2>38.
The rest give >=16(30/31)h(h+1) by the sine chord and, for an odd
terminal, reflection of the last sine: at h=(ell-1)/2 the chord for h+1
uses h instead, losing h/(h+1)=(ell-1)/(ell+1)>=30/31. Lowering n to 64 increases
(1+x/n)^(-n/2). For any upper bound omega on omega_ell, the sum
of all nonnearest pair moduli divided by the nearest pair modulus
is at most B_ang(omega). With d0=38/(64 omega) and d1=16(30/31)/(64 omega),

    B_ang(omega)=sum_{h=1}^3 (1+d0 h(h+1))^-32
        +(1+20d1)^-32 [1+(1+20d1)/(310d1)].

Use h(h+1)>=20+10(h-4) at integer h>=4 and integrate the decreasing
majorant after its first term. The nearest pair has exactly its signed
sum of moduli at q=0; at ell=1 a double modulus is an upper bound only.

For x>=0 and |theta|<=pi/2,
Re f_rad(x+i theta)>=cos(theta) f_rad(x). Multiplication of the denominators
reduces this to ((exp(x)-1)/x) theta cot(theta/2)>=1+2cos(theta)-exp(-x).
The first factor is >=(3-exp(-x))/2, and the second >=1+cos(theta).
For the first multiply by 2x: H_rad(x)=2(exp(x)-1)-x(3-exp(-x))
has zero value and first two derivatives at zero. Its third derivative is positive since
exp(x) H_rad'''(x)=2exp(2x)+3-x>=5+3x>0. For the second use
theta>=sin(theta) on [0,pi/2] and symmetry. Their product minus the required right side is
(1+exp(-x))(1-cos(theta))/2. Limits give the endpoint cases.
The derivative of log|1-exp(-z v)| in log v is Re f_rad(zv), z=kw+i*pi;
the denominator is nonzero on 0<v<2. Up to v=1/ell with ell>=2,
integrating the real f_rad gives the lower log ratio
cos(pi/ell) log[(1-exp(-scale*w))/(1-exp(-w))], increasing in scale
and decreasing in w because f_rad decreases. For y>=1/2 factor at
v=2/k: |1+exp(-z/k)|>=1+cos(pi/k) exp(-w). Beyond that point
the derivative stays nonnegative to ell>=2. At ell=1 use
R_1=1+exp(-kw)>=1>=|1-exp(-2z/k)| when k>=6, since 2cos(2pi/k)>=1 (all uses in chapters 4 and 5 have k>=65).

## 4. Sections on the unbounded high-ratio domain

PROVED GIVEN sparse-5.txt. At k>=65, c>=22, n exp(-c)<=.001 and
lambda<=12 the absolute section estimate gives the required sign.
Use the notations, angular series, radial integrals and doubled
modulus proved in chapter 3. Here the additional
hypothesis on n applies to every cell where the script uses it.

For w<=8 and y<=1/16, the q! bound on the binomial gives a
total nearest mass <=expm1(delta), where

    delta=n exp[16/(15k)-w-c C_cos f_rad(16w/15)].

Here C_cos=.998 for k<=100c^3 and 1-6/k^2 for k>=100c^3, independently of q. Indeed log(scale)/q<=16/(15k) by integrating 1/(1-y),
cos(pi/ell)>=C_cos and f_rad(scale*w)>=f_rad(16w/15). The chapter 3 radial integral
is >=cos(pi/ell) f_rad(scale*w) log scale, with log scale>=q/k. Thus every individual
activity before q! is <=delta^q; summation gives the displayed cost. If 22<=c<=10^6 and k<=100c^3, sparse6.py checks delta<.45.
The numerical input here and for the 1/4 base is sparse-5.txt
(sparse6.py 14-42). It covers c by successive ratio <=1.031 slabs, k by outward integer
slabs and w by closed bisection from 0 to min(8,2 asinh(sqrt(3c/k))).
It uses the lesser of c_hi*k_hi and .001 exp(c_hi). The checks
incorporate the endpoints of every slab. At c>=10^6 in this same
rank range, n<=100c^4, f_rad(128/15)>.0016, and .998*.0016c
dominates log(100c^4)+1 already at 10^6 and by differentiation thereafter.
For k>=100c^3 one must retain the true cosine. Here w<=2 asinh(sqrt(3c/k))<=sqrt(.12)/c<.35/c,
f_rad(v)>=1-v for v>=0 (multiply by expm1(v), or integrate exp(-v)).
Also 1-cos(pi/l)<6/k^2. Hence c[1-cos(pi/l)f_rad(16w/15)]<.38,
and delta<=.001 exp(.4)<.45. Freezing the cosine at .998 on the
exponential edge fails, e.g. at c=4000 and w=0.

For q>k/16 charge every angular root at the nearest modulus.
Using binom(n,q)<=(ec/y)^q this costs at most k/2 times the q-th
power of (ec/y)exp[-w/(1-y)-c log(R_l/R_k)/y].
For y>=1/2 use the exact factorization at 2/k in chapter 3. For w<=8 and 22<=c<=10^6, sparse6.py checks base <1/4 with
the radial integral in chapter 3 or the doubled-scale bound. The log ratio
decreases in w (differentiate using f decreasing), and increases
with y. The prefactor and exponent are each bounded at adverse
endpoints: in ec/y use upper c and lower y, in c/y times the gap
use lower c and upper y. In -w/(1-y) take lower w and lower y;
in the gap use upper w, lower y for the scale, and lower rank
for the cosine (.998 in the doubled estimate). Mesh y in widths
1/128 and bisect closed w intervals, refusing unresolved width 1e-6.
For c>=10^6 the sufficient gap is .0001 on the full range:
for y>=1/16 one has 16/(15k)<=1/ell; up to y=1/2 the
derivative is nonnegative throughout, so integrate only to 16/(15k), giving
.995 f_rad(128/15)log(16/15)>.0001; beyond it use log(1+.998exp(-8)).
In the small-q extreme use exp(-w)<=1 and separately minimize f
at 128/15. The large-c derivative tests are 4/c<.998*.0016 and
1/c<.0001. Thus 16ec exp(-.0001c)<1/4 at the lower end and decreases.

It remains to allow w>=8 with no rank or ratio ceiling. Put P=c exp(-w);
the sine bound gives P>=k(1-exp(-w))^2/12>=k/13. Put v=wy/(1-y),
U=P/y. For y<=1/2 the radial integral of chapter 3 and
log(1+s)>=s/(1+s) give log(R_l/R_k)>=.995 exp(-w)(1-exp(-v)).
The base is at most e U exp[-v-.995 U(1-exp(-v))].
If v<=1, the last cost in the exponent is at least .62 P w,
since U(1-exp(-v))>=(1-exp(-1))P w, .995(1-exp(-1))>.62. Also U<=Pk and k<=13P, so k times the base is <=169e P^3 exp(-4.96P)<.01 for P>=5
by logarithmic differentiation. If v>=1, the base is <=U exp(-.62U).
For y<=1/16, U>=16k/13 and hence k times the base is <.01.
For 1/16<=y<=1/2 use U>=10, giving base <1/4.
For y>=1/2, the doubling estimate instead gives
e U exp[-v-.99U]<1/4 as v>=8. Thus small q at w>=8 cost at
most sum k(.01/k)^q/2<.006, including all their angular roots.

For q>k/16, k/2<8q and q>=5; summation costs at most
8(1/4)^5(5-4/4)/(1-1/4)^2. This last number is 1/18. The total including both w regimes is at most

    B_ang(12.01)+(1+B_ang(21))expm1(.45)+1/18 < .775658 < .85

since the middle term exceeds .006. The evaluated upper budget rounds up to .7756574024. The angular bounds use omega_k<=12+pi^2/(22*65)<12.01
and omega_ell<=12 exp(8/15)+pi^2/(22*65)<21. The factorization uses
cos(pi/65)>.998, while the integral through ell>=33 uses cos(pi/33)>.995.
For the small-q integral ell>=61 gives cos(pi/61)>.998. For arbitrarily
large ranks in the exponential-edge branch the actual cosine is bounded
using 1-cos(pi/ell)<=pi^2(16/15)^2/(2k^2)<6/k^2.

## 5. Signed binomial section differences on the remaining strip

PROVED GIVEN zone-radial-5.txt, zone-six-5.txt, zone-seven-5.txt,
zone-nine-5.txt and zone-high-5.txt. For lambda<=4 the reversed half
is positive on [6,7], 129<=k<=215. Both halves are positive on
[7,8] through 500, [8,10] through 2800, [10,22] through 19800,
all starting at rank 129. newton6.py 54-61 tests log curvature and lines 86-112 form the
margin for each of the four zone transcripts. Every point of each continuous w interval
is covered, and the sign is relative to the exactly aligned pair.

On the active side put eta=1 forward and eta=c-1 reversed. For a
fixed wave h let xi=w+i(2h+1)pi/k and J_s(x)=log(x/(1-exp(-x))),
with its removable value 0 and the analytic branch at 0. In either
of (F),(R), divide the q section by the zero section of that same
wave, leaving the signed binomial coefficient outside. Writing
y=q/k, the quotient is exp(L_s(y)) where

    L_s(y)=(n-1)log(1-y)-eta k xi y/(1-y)
                    +n[J_s(xi/(1-y))-J_s(xi)].

This is direct cancellation of the root powers, the k/(k-q)
multiplicity and the n denominator factors. The phase of the
reversed zero section may depend on h; its modulus is the same
relative angular factor as forwards. Only h=0 uses its sign.

Put p=exp(L_s'(0)/k), F_s(x)=exp(L_s(x/k)-x L_s'(0)/k).
On integer x>floor(k/4) replace F_s(x) by zero. Here Delta F_s(x)=F_s(x+1)-F_s(x). The exact identity

    sum_q binom(n,q)(-p)^q F_s(q) =
      (1-p)^n sum_ord binom(n,ord)(-p/(1-p))^ord Delta^ord F_s(0)

uses only indices 0..n. Expand F_s(q)=sum_{ord<=q}binom(q,ord)
Delta^ord F_s(0), interchange finite sums, and apply the binomial
theorem to the inner sum. Thus all constant slopes have already
been summed with their signs before errors are taken in modulus.
Here are formulas for a closed slab c in [c0,C], k in [k0,k1],
and w in [lo,hi]. All angular imaginary coordinates through the
last retained pair are bounded by I=(2*h_max+1)pi/k0. Choose h_max=3 when k0<250, h_max=4 when
250<=k0<400 and c0<9, and h_max=6 otherwise. Put X=|hi+iI|,
f_rad(x)=x/expm1(x), f_rad(0)=1. From the sinh product,

    f_rad(x)=1-x/2+2 sum_(l>=1) x^2/(x^2+4pi^2 l^2).

It follows by twice differentiating the summands that
|f_rad''|<=G=(1+3e)/(6(1-e)^3), e=X^2/36<1. Since the derivative
is real on the real axis, Re f_rad(xi)>=f_rad(hi)-G I^2/2. Thus
|p|<=P=exp(-c0 f_rad(hi)-eta_min lo+1/k0+C G I^2/2), where eta_min=1 or c0-1. This uses
L_s'(0)/k=-c f_rad(xi)-eta xi+1/k. Put L0=C k1 P/(1-P), T_diff=k0/C,
ord_cut=min(floor(k0/4),ceil(5 L0+10)), rounding upward in the ceiling.

The program requires X<3 (so e<1), 0<P<1 before division, and |z|^2/36<1 at each use of the remainder.
We detail the derivative majorant used in newton6.py.
With z=xi/(1-y), a_curv=1-2eta/c and the sinh-product expansion for J_s,

    (1-y)^2 L_s''(y)/n=-1+1/n+a_curv z-z^2/4+rem,
    |rem|<= |z|^4 [10/(1-u)+4u/(1-u)^2]/1440, u=|z|^2/36.

Indeed, putting J_even(z)=J_s(z)-z/2, the term 2z J_even'+z^2 J_even'' has terms of modulus at most
2(2j+1)|z|^(2j) sum_l (4pi^2 l^2)^(-j) at order 2j.
After its quadratic term, use sum_l(4pi^2 l^2)^(-2)=1/1440 (compare the fourth coefficient of the log sinh product) and
geometric decay of the later sums. For |z-v|<=D_z about real v
the variation of a_curv z-z^2/4 is <=D_z(|a_curv-v/2|+D_z/4). On the real
sample interval 0<=y<=1/4 the code uses eight subintervals and
checks Re L_s''<0 with this bound, enclosing the real and imaginary
parts of z separately. Therefore |F_s(q)|<=1 on the padded sequence.

For x in [0,ord], ord<=ord_cut, let C_real bound |(d/dx)^2 log F_s| times T_diff
on that real segment. Let C_disk bound the same quantity on the circles
of radius R=k0/7 centered on it, using the analytic unpadded F_s.
Since n/k^2=c/k<=1/T_diff, both come from the displayed second derivative divided by |1-y|^2.
Explicitly if |y|<=Y and v=(lo+hi)/2 then
|z-v|<=[(hi-lo)/2+I+vY]/(1-Y), with Y=ord/k0 or ord/k0+1/7.
Thus |(log F_s)'(x)|<=C_real ord/T_diff by tangency. The derivative cube
representation of Delta^ord F_s(0) uses F_s^(ord) at these real centers: iterate the fundamental theorem of calculus over ord independent steps in [0,1].
Its integer samples agree with the unpadded analytic function.

For ord=1 the charge is <=C_real L0/(2*T_diff) by the integral remainder
and |exp(z)-1|<=|z| when Re z<=0. For ord>=2, after multiplying
by the activity, bound it by the degree-ord coefficient of exp(B_major(z_series)),
where

    B_1=C_real ord L0/T_diff,
    B_i=(C_disk L0^2/T_diff)(L0/R)^(i-2)/(i(i-1)), i>=2.

The ord-th derivative cube formula is the integral over [0,1]^ord of F_s^(ord)(x_1+...+x_m). Indeed Cauchy applied to (log F_s)'' gives the stated coefficients
for the logarithm at the real center after scaling by L0.
At each center x0 in [0,ord], Taylor-expand log F_s(x0+L0*z_series)-log F_s(x0).
Its coefficients in modulus are bounded by the B_i from the two
derivative estimates. Exponentiate coefficientwise and use |F_s(x0)|<=1. The ord! from the derivative cancels
the factorial bound for binom(n,ord). The program constructs the coefficients of the polynomial B_major with the listed coefficients
and uses Arb truncated-series exp to extract its degree-ord coefficient. For any ord use also the
cap (2L0)^ord/ord! from the padded samples. The tail after ord_cut is at most
(2L0)^(ord_cut+1)/(ord_cut+1)! divided by 1-2L0/(ord_cut+2), verified positive.
Call the sum of these errors E_diff.

### Angular and section tails

Since (log p)'=-(eta-c/2)-c(f_rad'(xi)+1/2), f_rad'(0)=-1/2,
|f_rad'(xi)+1/2|<=GX by integration on the disk. Both orientations have
|eta-c/2|=c/2-1. Thus |(log p)'|<=c/2-1+cGX<c(.5+GX), and the change in n log(1-p) per wave
step is at most s_step=2pi C^2 P(.5+GX)/(1-P). On the real axis p is in (0,1); integrating the logarithmic derivative up the imaginary segment gives the phase and angular modulation relative to the fundamental. Its nearest phase
costs s_step/2. For h=1..h_max bound the zero-section angular factor by

    [1+4pi^2 h(h+1)(1-((h+1)pi/k0)^2/6)^2/(n_signed V)]^(-n_signed/2),
    n_signed=c0 k0, V=L_w+pi^2/n_signed,
    L_w=min(4,4 k1 sinh^2(hi/2)/c0).

Here 4k sinh^2(w/2)/c<=lambda by chapter 1. This follows for the angular factor from the sine lower bound (positive here) and
monotonicity of (1+x/n)^n. Multiply these factors by exp(h*s_step) and
sum to get A0. For angles h>h_max at q<=k/4 apply the same formula
at h=h_max+1 with k0 replaced inside the sine lower bound by 3k0/4
and with V=L_w exp(hi/3)+pi^2/n_signed. Indeed k/ell<=4/3, and 1-exp(-(k/ell)w)<=(k/ell)(1-exp(-w)) in chapter 3 gives the stated variance ceiling. Every subsequent angle
has no larger amplitude. Multiply by k1 exp(2L0) to charge all
roots and the absolute binomial sum relative to |1-p_0|^n.
Here the fundamental wave alone uses the proven sample concavity.
More explicitly, for each q factor its modulus into its h=0 modulus
and its own angular factor. The sum of those h=0 moduli through k/4 is
at most (1+P)^n by the sample concavity. Normalizing costs (1-P)^(-n);
the product is <=exp(2L0). Odd terminal weights are included.

For q>k/4 put y=q/k. Integrate the radial scale derivative of the absolute-section estimate
of chapter 3 up to the scale tau_rad=min(4,1/(1-y)).
For 1<=v<=tau_rad, Re f_rad(v xi_0)>=cos(4pi/129) f_rad(vw) by that kernel
lemma (with the stronger cos(4pi/k) at the actual rank). Integrate in d log v. The fundamental log gap is
at least cos(4pi/k0) log[(1-exp(-tau_rad*w))/(1-exp(-w))]. The real log
ratio increases in tau_rad and decreases in w since f_rad decreases. Beyond
scale 4 the fundamental derivative is nonnegative up to l>=2.
For l=1 use 1+exp(-kw)>=1>=|1-exp(-4xi_0)|, by 2cos(4pi/k)>=1.
Charging every root gives k/2 times the q-th power of

    (ec/y) exp[-w/(1-y)-(c/y)*gap].

zone6.py evaluates this base for k>=129, at width
W=2 asinh(sqrt(C/129)), lower w in the negative linear exponent,
upper w in the logarithmic gap. On [6,9] the base is <.44 and
on [9,22] it is <.30. This proof uses the lower rank only in the
width and in the cosine, hence covers every higher rank. Charge the
entire discarded large-q mass by (k1/2) r^(floor(k0/4)+1)
exp(L0)/(1-r), where |1-p_0|^(-n)<=exp(L0) follows from
-log(1-P)<=P/(1-P). Small-q omitted angles use the concavity
check at h=0, giving absolute sum <=exp(L0) before normalization.

At a general w the estimate takes real part after rotating the fundamental reference to the positive real axis. At a sine node that rotation is exactly its prescribed sign. The signed lower bound in principal-pair units divided by
|1-p_0|^n is 1-s_step^2/8-E_diff-(1+E_diff)A0 minus the two omission charges.
Here s_step bounds the change of n log(1-p) over one imaginary wave step; the factor |1-p_0|^n is strictly positive. Use 1-cos(theta)<=theta^2/2 and |theta|<=s_step/2. Accept precisely
when the lower endpoint is positive. PROVED GIVEN the four signed-box transcripts at the head of this chapter. The computed least margins
on the four domains are >.00834, .01095, .06037, .78348 respectively.

| Bound and script | Evaluation and adverse endpoints |
| --- | --- |
| newton6.py f, correction, norm2 (7-25) | Slab center of real w, endpoints in deviation. Enclose the real quadratic at the center, add its variation and the absolute Bernoulli tail. Divide by (1-Y)^2. |
| prove, 26-53 | Use W(k0,C), I(k0), X(hi,I), P(c0,C,k0,lo,hi), activity L0(C,k1), scale T_diff(k0,C). Round ord_cut upward then cap at floor(k0/4); all later differences retain the geometric tail. |
| prove, 54-85 | Eight equal closed subintervals up to 1/4, then real [0,ord] and radius k0/7 for Cauchy. Exponentiate the positive upper coefficients, take coefficient ord, cap by the doubled activity; E_diff>1 forces subdivision. For the first omitted H=h_max+1 require positive sine factor and 2(2h_max+1)<floor(3k0/4). |
| prove, 86-112 | Use upper activity, upper moduli and lower rank/sine chords. Upper inverse-variance cap local to this w slab. Exact integer Q=floor(k0/4)+1. Subtract every tail before signing. |
| zone6.py run, 26-41 | c intervals width 1/8, k intervals [k,ceil(1.08k)] clipped at last rank, fixed W inside each slab. Bisect closed w/W=[0,1] as needed, fail on unresolved width 1/256. |
| zone6.py radial, 8-25 | c intervals width 1/8, y intervals width 1/128 from 1/4 through 1. Take lower y for the scale and for the denominator of the prefactor; use upper c there. Use lower c and upper y in c/y multiplying the adverse lower gap. Bisect w, refusing unresolved width .0001. |

## 6. Contour in the unbounded size range

PROVED GIVEN density-5.txt and density-tail-5.txt. Suppose c>=8,
n>=900c^2 and |a|<=4 sqrt(n) at a sine-grid node. Then .019<M<6 in the normalization
of the grid identities. Write nu=n/c^2 and nu_min=900, and set U=2,Y=6
so the inner and outer cuts on |y| are Uc and Yc. For z_h=a+i b_h,
b_h=(2h+1)pi, R_h=|z_h|, the expression before taking its signed
real part with sign (-1)^(j+1) is

    sqrt(A_s)/2 sum_{h>=0}(R_0/z_h)^n int
        [K(sigma+iy)/K(sigma)]T(z_h(sigma+iy)/n)exp(-nJ(v))dy.

#### Real saddle

The saddle equation is R_s(sigma)=0, where R_s(s)=sum_i slope_i/(1+slope_i s)-a J'(a s/n). At its solution xi_i=slope_i/(1+slope_i sigma), v=a sigma/n and A_s=sum xi_i^2. In this chapter put F_den(y)=exp(iy sum xi_i) prod(1+iy xi_i)^(-1). Use 0<=sigma<c. At zero the residual is (n+1-a)alpha>=0; at
the pole c it tends to minus infinity. 
The sum of the positive squared slopes is >=n/(90c^2), since at
least n/4 of the slope_i are >=1/4, giving xi_i>=1/(c+4)>=1/(3c).
Thus n/(36c^2) suffices. Here n/(90c^2)>=10>16(.09), as checked in density_tail6.py. Thus on this interval the derivative of the residual is
-A_s-(a^2/n)J''(v)<0. Indeed |J''|<=.09 there. The bound throughout
this proof comes from the product of sinh: on |w|<=r<6,
|J''(w)|<=(1+r^2/36)/(12(1-r^2/36)^2), by differentiating
-log(1+w^2/(4pi^2 m^2)) and summing, with sum 1/(4pi^2 m^2)=1/24.
For example the product itself follows by factoring
sinh(Lx)/(L sinh x) using the L-th roots of unity, setting x=w/(2L)
and taking the limit in the paired factors. The tail is dominated
on compact disks by a constant times sum m^-2 using the sine chord
bound. The first Taylor coefficient gives the stated sum.

For the following endpoint comparison set s_test=c-1/2. The continuous mean is the integral of b/(1+b*s_test) over [-1/c,1-1/c], namely 1/s_test-log(1+s_test/(1-s_test/c))/s_test^2. Its integrand increases, so the normalized discrete sum exceeds this integral plus the left endpoint value divided by n, which is -2/n at this s_test. The continuous mean times s_test is
>=1-log(1+2c^2)/(c-1/2)>.34. The log quotient decreases:
the derivative of its numerator times c-1/2 is <2, whereas
the numerator exceeds 2. The rectangle error times s_test is <=2c/n
and the residual contribution a J'(a*s_test/n) times s_test is <=4(.512)/sqrt(nu). Thus sigma>s_test.
In particular (c-sigma)alpha<=.25. For all c in this lemma positive slopes are at most 1. Their sum is at most n, and the magnitude of the signed sum is <=4(.512)sqrt(n); hence sqrt(A_s)<=sum|xi_i|<=3n.

#### The leading term without a normal approximation

Put
L_den=sqrt(A_s) int F_den(y)dy/2. Fourier inversion gives L_den=pi sqrt(A_s) p(0)
where p is the density of a centered sum of signed independent
unit exponentials scaled by xi_i (reflection has no effect at zero).
This density is log-concave: a translation kernel of a log-concave
density has nonnegative ordered two-by-two minors by concavity of
log p, and convolution preserves the minors by the ordered-pair integral proved in chapter 2. Jensen at the mean gives
log p(0)>=int p log p. Integrating log x<=x-1 for the ratio of the
Gaussian of variance A_s to p gives the entropy bound, hence

    sqrt(pi/(2e)) <= L_den <= pi sqrt(2).

For the upper bound take a mode of height h_mode with right tail mass p_right.
The survival divided by the density is decreasing by integration
of p(x+h)/p(x). Thus the right survival at distance h is at most
p_right exp(-h_mode*h/p_right). Reflection bounds the left side. Integrating 2h times
these estimates gives A_s<=2(p_right^3+(1-p_right)^3)/h_mode^2<=2/h_mode^2.
All densities here have finite moments and exponential tails.

Take all i>=ceil(n/2), at least n/2 factors with xi_i>=1/(c+8/3).
Their total squared slopes are at most (.5n+1)/c^2 since
sigma>c-.5 and slope_i<=1. The negative slopes have total absolute
value >=(3/8-4*.512/sqrt(nu))n/c, from these positive factors and
the saddle equation: n/[2(c+8/3)]>=3n/(8c) at c>=8.
There are k=n/c negative slopes. Dividing their squared total magnitude
by k gives at least c(3/8-4*.512/30)^2 n/c^2 >= .752 n/c^2
by Cauchy-Schwarz, hence more than .501n/c^2 in the complement. Since (.5n+1)<=.501n for n>=1000, the group total is no larger than its complement. Also (c+8/3)^2/c^2<1.8 for c>=8. Using
prod(1+x_i)>=1+sum x_i we obtain, with y_scaled=|y|/c,

    |F_den(y)| <= (1+A_s*y^2/2)^(-1/2) exp[-n g(y_scaled)],
    g(y_scaled)=log(1+y_scaled^2/1.8)/4.

sqrt(A_s)|F_den(y)|<=sqrt(2) exp[-n g(y_scaled)]/|y|. We use
this only on differences vanishing at zero or on intervals away
from zero. The zeroth signed moment is L_den itself.

#### Local wave comparison

Retain the waves R_h<=6 sqrt(n). Set W_h=(R_0/R_h)^n and
Z_h=exp(n[J(z_h sigma/n)-J(v)]). The comparison quantity is

    M_* = L_den (-1)^(j+1) Re sum_retained (R_0/z_h)^n Z_h.

For |y|<=Uc, all Taylor segments lie in the disk of radius
6 sqrt(1+U^2)/sqrt(nu); use B_J=.09 for |J''|.
The real part of the linear vertical increment at v vanishes, so
exp(-e0 b_h^2)<=|Z_h|<=exp(e0 b_h^2), e0=B_J/(2*nu).
After factoring Z_h F_den(y) the extra exponential has exponent

    Delta=n[J(z_h(sigma+iy)/n)-J(z_h sigma/n)]-iy a J'(v).

In particular |Delta|<=P_lin b_h |y|+Q_quad y^2, where
P_lin=.5+10*B_J/sqrt(nu_min) with nu_min=900, and Q_quad=18*B_J. This follows by expanding
at z_h sigma/n and subtracting J'(v); the bound on the derivative
difference is B_J b_h sigma/n, multiplied by |z_h|<=6 sqrt(n).
Explicitly the linear factor is z_h[J'(z_h sigma/n)-J'(v)]+i b_h J'(v). The other term uses |J'(v)|<=.5+4*B_J/sqrt(nu_min). Factoring the true center value at
each pole is what removes an absolute zeroth-moment error.

The phase of Z_0 relative to the exactly aligned reference
exp(nJ(c z_0/n)) differs in absolute value modulo 2pi by at most

    pi (c-sigma)(alpha+2*B_J*4/sqrt(nu)) + B_J pi^2/nu.

Expand vertically at a sigma/n and ac/n. The two second-order errors
sum to <=B_J*pi^2*(sigma^2+c^2)/(2n)<=B_J*pi^2/nu. Compare
the linear terms using |J'(x)-alpha|<=B_J|x| and the same second
derivative bound on the intervening real segment.
Use c-sigma<=.5 throughout, including c=8. This gives phase
<.82409. For h=1,2 the raw weights are bounded by

    (1+(b_h^2-pi^2)/(n_min*4.001^2))^(-n_min/2)

with n_min=57600, by monotonicity of (1+x/n)^n.
For other retained h, W_h<=exp[-(b_h^2-pi^2)/72] since
log x>=1-1/x. Let Wmom_p=sum_ret W_h b_h^p exp[(e0+.006)b_h^2].
PROVED GIVEN density-5.txt (density6.py 14-32) for the angular sums and eight band gaps,
and density-tail-5.txt (density_tail6.py 10-36) for the remote rates.
The computed upper sums for p=0,1 are respectively 1.237767326555 and 5.381967505376 rounded up. We use 1.237768 and 5.381968. The nonnearest sum with .006
omitted and p=0 is <.087358. density6.py sums to h=9
and uses a decreasing geometric ratio after that.

Use |exp(Delta)-1|<=|Delta|exp(|Delta|), paying .006 b_h^2 in
the exponent by completing a square. The remaining y^2 coefficient
is Q_quad+P_lin^2/.024 < B_quad, B_quad=14. On |y|<=c,
n g(y_scaled)>=nu y^2/D0 with D0=10: use the minimum of
log(1+x)/x on the interval. With E_decay=nu_min/D0-B_quad the half-line normalized
absolute error is bounded, including both reflected halves, by

    E1=sqrt(2)[P_lin Wmom_1 sqrt(pi/E_decay)/2 + Q_quad Wmom_0/(2*E_decay)].

On c<=|y|<=Uc use E_outer=nu_min g(U)/U^2-B_quad instead, and bound the
two integrals from c to infinity to get

    E2=sqrt(2) exp(-E_outer c^2)[P_lin Wmom_1/(2*E_outer*c)+Q_quad Wmom_0/(2*E_outer)].

density_tail6.py checks E_outer>47 and E2<1e-75 at the adverse
nu_min=900,c=8. Substitution of phase<=.82409, e0<=.00005,
sum_other<=.087358 and E1<=.42875 into
sqrt(pi/(2e))[cos(phase)exp(-e0*pi^2)-sum_other]-E1
gives >.0209. density6.py checks the unrounded value >.02093.
For an upper bound use pi sqrt(2)[exp(e0*pi^2)+sum_other]+E1+E2+remote, where E2<1e-75 and remote<.0001 below.
The upper bound on E1 is required before this substitution.

#### Exterior, polynomial and integration tails

Here are details that permit using the analytic exponential only on
the retained portion. Write p(zeta)=zeta/2+log(zeta/(2sin(zeta/2)))-j0,
where j0=-.068. Since J(v)>=alpha v-v^2/24,
this is a lower bound at |v|<=4/sqrt(nu_min). The absolute series
of exp(nJ) is bounded at positive radius r<2pi by
exp[n(r/2+log(r/(2sin(r/2))))], by termwise absolute majorization
in the log product. Thus the normalized absolute finite polynomial
mass at zeta is <=exp(n p(zeta)). On |y|<=Uc let
zeta=6 sqrt(1+U^2)/sqrt(nu_min). Using radius 1 bounds the omitted
Taylor tail by exp[n(p(1)+(1-1/n)log zeta)]. The sum of raw local
weights is <=1+.087358<2. For each degree g>=n-1, zeta^g<=zeta^(n-1)
times its weight at radius one. The full absolute coefficient sum at one
has already been charged. For exterior R_h>6 sqrt(n) summing each polynomial
degree costs at most (1+6 sqrt(n)/4)(4.001/6)^n times its mass at
zeta. Indeed for exponent >=2 the sum from the first modulus >=R
is at most 1+R/4, by integrating (1+(2pi x/R)^2)^(-1).
density_tail6.py gives respective upper rates -.19468 and -.10526. Charge
the width Uc and sqrt(A_s)<=3n.

For Uc<=|y|<=Yc use the all-wave finite-polynomial rule at
R_0<=4.001 sqrt(n), with factor 1+4.001 sqrt(n)/4. On each band
[l c,h c] of width c/2 the rate is <=p(4.001 sqrt(1+h^2)/
sqrt(nu_min))-g(l)<-.001. density6.py checks each of the eight bands with gap >.005.
For |y|>=Yc use prod |xi_i|^(-1)<=m_recip^n over the n nonzero slopes.
Factorial lower bounds (j/e)^j and AM-GM give

    m_recip=exp(1-rho log rho-(1-rho)log(1-rho)) [1+(1+1/n)alpha sigma].

This is <=2.51c, using rho<=1/8 and
monotonicity of entropy for rho<=1/2, with alpha*sigma/c<=1/2. density_tail6.py checks the final rate
p(4.001 sqrt(1+Y^2)/sqrt(nu_min))+log(m_recip/(Yc))<-.1.
The finite degree <=n-2 and n denominator powers leave a factor
(Yc/|y|)^2 with integral Yc. Finally the tail of the comparison
term itself costs <200 exp[-n g(U)]/n in normalized units: use
sqrt(2)/|y| and y_scaled g'(y_scaled)>=.01 from U onward, with the
summed center weights <1.1. For the local polynomial charges use Uc*3n*[2+(1+1.5 sqrt(n))]; for the other bands and far tail use (Y-U+Y)c*3n*(1+4.001 sqrt(n)/4). All these factors together are <=3n^2 since c<=sqrt(n)/30 and n>=57600. Also y_scaled g'(y_scaled)=y_scaled^2/[2(1.8+y_scaled^2)] increases and exceeds .01 above U, sqrt(2)*1.1/.01<200, and g(U)>.08. Thus the remote charges are <=3n^2 exp(-.001n)+200 exp(-.08n)/n. In particular they are
<=1000 n^3 exp(-.001 n), below .0001 for n>=57600 and decreasing.
This proves the two strict bounds on M. Every cost uses the lower bounds on n and nu or a function decreasing beyond them. This includes the limit n to infinity.

The one-corner evaluations extend as follows. As nu increases, both
disk radii (proportional to nu^(-1/2)), the floor loss -j0, the phase,
e0 and the upper linear cost decrease; the available decays E_decay,E_outer and
nu/90 increase. At larger c the saddle log quotient decreases as proved
above, as do 2/(nu*c), (1+8/(3c))^2 and the reciprocal-product entropy
at rho=1/c (its derivative in rho is log((1-rho)/rho)>0). The reserved
Cauchy-Schwarz fraction increases, and both factors in E2 decrease.
As n grows (1+x/n)^(-n/2) decreases, (1-1/n)log(zeta) decreases
for zeta<1, and (1+1/n)/2 and n^3 exp(-.001n) decrease here.
These directions put every scalar check at nu=900, n=57600, c=8.

## 7. Finite-polynomial contour boxes on closed ratio bands

PROVED GIVEN prism-low-5.txt, prism-mid-5.txt, prism-six-5.txt,
prism-sixhalf-5.txt, prism-seven-5.txt, prism-sevenhalf-5.txt,
prism-eight-5.txt, prism-nine-5.txt, prism-ten-5.txt and prism-forward-5.txt.
The bounds concern the signed normalized integral M in the exact
identities. At a physical node choose any root of the saddle equation
in the pole-free interval. The following computations bound this
integral after conjugate pairing, using dx=sqrt(A_s) dy. They also
apply when the sign of a is negative.

#### Real saddle and moments

Write N=1/sqrt(n), t=a/sqrt(n), alpha=1/2-rho. We require
sum xi_i=a J'(a sigma/n). To bracket a solution, use
logit=log[(1+(1-rho)sigma)/(1-rho sigma)], exp_shift=expm1(logit),
sigma=exp_shift/(1+rho exp_shift), d_-=1/(1+rho exp_shift), d_+=exp(logit)d_-.
This parametrizes precisely the open pole-free interval. For
tilted_slope(b)=b/(1+b sigma) the integral over [-rho,1-rho] is
1/sigma-logit/sigma^2, or alpha at zero. The monotone rectangle bounds
on the error of sum tilted_slope/n minus this integral are tilted_slope(-rho)/n and
tilted_slope(1-rho)/n. There is also the endpoint correction
(tilted_slope(-rho)+tilted_slope(1-rho))/(2n) with error at most
|d_-^(-2)-d_+^(-2)|/(8n^2). Indeed the error of the trapezoid rule
has an integral kernel on each cell bounded by 1/(8n^2) times
|tilted_slope''|, and tilted_slope' is monotone. Subtract tN J'(tN sigma) from these
bounds. Two searches certify a strictly positive lower endpoint and
strictly negative upper endpoint of the residual, with the endpoint search specified below. Continuity gives a saddle between them. Only a certified
endpoint is retained, so uniqueness is unnecessary. The expressions
for sigma,d_-,d_+ take their extremes at corners of the resulting
rectangle in rho,logit (differentiate with either variable fixed).

Write width=rho or 1-rho for the chosen side, d=d_- or d_+ respectively, and
mag(v_side)=width*v_side/(1-v_side+v_side*d), 0<=v_side<=1. These are the increasing magnitudes of
xi, with a grid endpoint exactly at zero because k is integral. The
side contribution to A_s/n is bounded below by width int mag^2 and above by
that integral plus N^2 mag(1)^2. The integral is
width^3(d-2log(d)-1/d)/(d-1)^3, with value width^3/3 at d=1, and
decreases in d. When d<1.5 the squared magnitude is convex in
distance from zero, since its second derivative has the sign of
1-2(d-1)*v_side. Add N^2 mag(1)^2/2 for a stronger lower bound; the
corresponding upper bound adds also N^4 width/(4 d^3), by the same
trapezoid kernel and endpoint derivative 2*width/d^3. Write V,Vh for the
resulting lower and upper bounds on A_s/n.

With v_side,j=1-(1-j/32)^3, bound sum xi^4/n above by the side integrals
using right rectangles, plus N^2 mag(1)^4 on each side. Denote the
bound by F4. Let Xmax bound max|xi| and moment_scale=min(Xmax,sqrt(F4/V)).
Then sum xi^4/A_s<=moment_scale^2 and sum |xi|^3/A_s<=moment_scale by Cauchy-Schwarz.
The log modulus of K(s)/K(sigma) is -sum log(1+y^2 xi^2)/2.
Write x=y sqrt(A_s). It is at least -x^2/2. Its upper bound is
-A_s log(1+moment_scale^2 y^2)/(2*moment_scale^2). Indeed log_ratio(v)=log(1+v)/v is decreasing
and convex by its integral of (1+v_side*v)^(-1) on 0<=v_side<=1.
Apply Jensen with weights xi^2/A_s. Another upper bound, -n d_rate(y),
uses the side integral width int log(1+y^2 mag(v_side)^2)/2, since the
discrete right sum dominates the integral. Freeze width down and d up
inside mag, and width down outside. The result is width Re[LogMean(d+i*width*y)-LogMean(d)],
where LogMean(z)=(z log z-z+1)/(z-1) is the integral of log(1+(z-1)*v_side).
The logarithm is taken in the right half-plane. For q=z-1 near zero
enclose its real part by Re(q)/2 with error |q|^2/(6(1-|q|)).
This follows by integrating the log series from zero to one. All modulus bounds hold on each sign of y.

#### Phase and the central integral

In the formulas below n_box is the box's lower bound on n, t_max bounds
|t|, S bounds |sigma|, and v=a sigma/n. Write J_even(v)=J(v)-alpha v.
The product for sinh (obtained by the finite paired-root factorization, as in the density calculation) gives, on |z_disk|<=r<6,

    |J_even''(z_disk)|<=B_J(r)=(1+r^2/36)/(12(1-r^2/36)^2).

Differentiate the factors -log(1+z_disk^2/(4pi^2 j^2)); their reciprocal
square-frequency sum is 1/24. For J_even' retain -v/12+v^3/720; the
remaining geometric bound is 2|v|^5/[1440*36*(1-|v|^2/36)].
On real v one also has J_even(v)>=-v^2/24. Let j0 bound J(v) below.
Choose B_loc=max(t_max,1.1)+1.8 and treat R_h<=B_loc sqrt(n) locally. The
central line is |y|<=yA with yA=max(1.6/Xmax,4.001/sqrt(n_box V)),
rounded up. It contains |x|<=4. Put
B_J_cur=B_J(B_loc sqrt(S^2+yA^2)/sqrt(n_box)). In any Taylor step the straight
segment is inside this disk by convexity. The first-order expansion
at v has absolute remainder <=n B_J_cur |delta|^2/2, where

    n delta=-b_h y+i(a y+b_h sigma).

The real linear part has magnitude <=|J'(v)| b_h |y|. Its imaginary
part cancels the phase -y sum xi_i at the saddle, leaving the
constant b_h sigma J'(v). At the nearest wave the exact grid
reference exp(nJ(c z_0/n))/z_0^n has sign (-1)^(j+1) by
the pole identity. The phase difference between that reference's
numerator and pi sigma J'(v) is at most

    phase_ref=pi |c-sigma| (|J'(v)|+|ac/n| Href)
               +Href (pi c)^2/(2 n_box),
    Href=B_J(|ac/n|+pi c/n_box).

Put u_ref=ac/n. Modulo 2pi the imaginary reference numerator is
pi c J'(u_ref) with error <=Href (pi c)^2/(2n). Subtract
pi sigma J'(v): the difference of linear terms equals
pi(c-sigma)J'(v)+pi c[J'(u_ref)-J'(v)]. The real segment has
|J'(u_ref)-J'(v)|<=Href |a/n| |c-sigma|. The disk is valid only
when |ac/n|+pi c/n_box<6; the curvature routine requires this. Admissibility and
c>=2 imply |sigma|<=c since n/(n-k)=c/(c-1)<=c. The denominator phase at frequency y
differs from its linear term by at most
min(moment_scale |x|^3/(3 sqrt(n_box V)), x^2/4), using
|u-arctan u|<=min(|u|^3/3,u^2/4) (integrate its derivative).

Split 0<=|x|<=4 into 48 intervals [l,x_hi]. In the nearest wave put

    Q=B_J_cur/(2*n_box) [(t_max x_hi/sqrt(V)+pi S)^2+(pi x_hi/sqrt(n_box V))^2],
    W=|J'(v)| pi x_hi/sqrt(n_box V)+Q.

With the preceding phase error at x_hi, plus phase_ref+Q, capped above at
pi, let C be the cosine of that bound. The normalized signed
integrand on the rectangle is at least C exp(-x_hi^2/2-W) when C>=0.
When C can be negative use -|C| exp(W) times
(1+d0^2 l^2)^(-1/(2d0^2)), d0=moment_scale/sqrt(n_box V). This follows from
the modulus bound above and monotonicity in the variance parameter.
Multiplying by widths yields the signed quantity called near. The
same estimates apply for negative y; half of the total line measure
has already been included in the normalization.

#### Local unsigned waves

For R_h<=B_loc sqrt(n), the log of the modulus of the exponential Todd
factor divided by exp(nJ(v)) is at most

    P b_h |y|+B_J_cur B_loc^2 y^2/2+e b_h^2,
    P=|J'(v)|+B_J_cur t_max S/sqrt(n_box),   e=B_J_cur S^2/(2*n_box).

This is the preceding Taylor bound before specializing b_h. For
|y|<=yA the K factor leaves an exponent at most
-g x^2/2+shift |x|+e b_h^2, with
g=log_ratio((moment_scale yA)^2)-B_J_cur B_loc^2/(n_box V)>0, shift=P b_h/sqrt(n_box V).
After X=4, use the tangent exponential integral
exp(e b_h^2+shift X-gX^2/2)/(gX-shift) when its slope is positive.
For positive lower N there is a finite upper n; the resulting upper x-length
(xmax-X) times the peak bounds the tail when it is decreasing. For a whole half-line the full Gaussian
integral after completing the square bounds it by
sqrt(2pi/g) exp(e b_h^2+shift^2/(2g)).

Since n_box>=258 and B_loc^2-t_max^2>=7.2, even (7pi)^2/n_box<7.2,
so the first three nonnearest waves belong to the local set. Set R^2=t_max^2+pi^2/n_box. For h=1,2,3 charge this last Gaussian times
W_h=(1+4pi^2 h(h+1)/(n_box R^2))^(-n_box/2), by monotonicity of
(1+x/n)^n. For larger local h the radial weight (R_0/R_h)^n
is <=exp(-(b_h^2-pi^2)/(2*B_loc^2)), since log v>=1-1/v for v>=1.
Set eta_sq=(1/(2*B_loc^2)-e)/2>0. Use P b_h |y|<=eta_sq b_h^2+
P^2 y^2/(4*eta_sq), which leaves g'=g-P^2/(2*eta_sq n_box V)>0.
The summed angular prefactor is at most

    K_ang=exp(pi^2(e+eta_sq)-4pi^2 eta_sq*4*5)/(1-exp(-8pi^2 eta_sq*5)).

Consecutive angular ratios decrease. Charge K_ang sqrt(pi/(2g')).
These charges plus the nearest-wave tail constitute loss. Enlarging
the local set of h to bound these positive sums is valid.

#### The finite Todd polynomial and the rest of the contour

For J_abs(r)=log(r/(2sin(r/2))), the nonnegative series
exp(n(alpha r+J_abs(r))) majorizes the absolute Todd coefficients
termwise at 0<r<2pi. This follows by taking the coefficientwise
absolute value of the log sinh product. Thus, for a disk of radius
zeta, an upper rate for the absolute coefficient sum of T, divided
by exp(nJ(v)), is

    p(zeta)=alpha r+J_abs(r)+log max(1,zeta/r)-j0.

Here and below an upper rate p means a bound exp(np). If zeta<r,
an upper rate for the discarded Taylor tail is
alpha r+J_abs(r)+(1-1/n_box) log(zeta/r)-j0, since the first
discarded degree is n-1. Distinct choices of r may be minimized.

A second bound uses the actual complex circle. Put
CircleCap(r)=max_(|u|=r) Re J(u). By symmetry and alpha>=0 it suffices
to take x=Re(u)/r in [0,1]. Use

    |2sinh(u/2)|^2=2(cosh(rx)-cos(r sqrt(1-x^2))).

On 24 subintervals bound the first term below at the left endpoint,
the second above by interval cosine, and the linear term above by alpha*r times
the right endpoint, including the radius factor. If the lower denominator is inconclusive use
J_abs(r) for the logarithmic contribution. Cauchy's coefficient
bound gives the alternative polynomial rate
CircleCap(r)+log max(1,zeta/r)+log(n_box)/n_box-j0 for n_box>e. Its tail rate,
for zeta<r, is
CircleCap(r)+(1-1/n_box)log(zeta/r)-log(1-zeta/r)/n_box-j0.
All these bounds apply to the actual finite T, regardless of its
behavior on a contour outside the Todd convergence disk.

For any starting wave R_i>=L>0, the sum over h>=i of (L/R_h)^s
for s>=2 is <=1+L/4, by comparison with (1+(2pi(h-i)/L)^2)^(-1)
and its integral. In particular all waves at polynomial degree
p<=n-2 cost <=1+R_0/4 in units of that degree at R_0.
For degrees evaluated at L=B_loc sqrt(n), the exterior R_h>L costs
at most (R_0/L)^n(1+L/4) times the absolute coefficient mass
at L|sigma+iy|/n. The raw h>=1 sum with exponent n is <1:
use h(h+1)>=2+4(h-1), decrease n to n_box by monotonicity of
binomial powers, and bound the resulting sum by its first term
plus the integral from that term onward. With d=4pi^2/(n_box R^2),
rational6.py line 312 checks (1+2d)^(-n_box/2)[1+(1+2d)/(4d(n_box/2-1))]<1. Thus the raw h>=0 sum is <2.

For |y|<=yA pay the truncation rate at zeta=B_loc sqrt(S^2+yA^2)/
sqrt(n_box) for the local waves, with raw weight <2. Pay the exterior
rule for all other waves. Take |K(sigma+iy)/K(sigma)|<=1 here. For
yA<=|y|<=Y, use bands [l,u] of successive endpoint ratio at most
1.02 (outward rounding the computed endpoint is harmless). The
denominator contributes exp(-n d_rate(l)). Use the cheapest of these
three positive charges, before multiplying by the width:

1. Bound the entire finite coefficient mass at radius
   R sqrt(S^2+u^2)/sqrt(n_box) and use 1+R sqrt(n)/4.
2. Use radius B_loc sqrt(S^2+u^2)/sqrt(n_box) for all local waves,
   with raw weight <2, plus the exterior rule.
3. Use the same exterior rule and local Taylor tail. For the local
   exponential use the unsigned-wave inequality above with B_J
   evaluated at this band's radius, P and e recomputed, and |y|=u.
   The nearest and h=1,2,3 pay their own W_h. For h>=4 complete the
   same square, giving the factor K_ang exp(B_J B_loc^2 u^2/2+P^2 u^2/(4*eta_sq)).
   Here W_0=1. All waves pay the common denominator exp(-n d_rate(l)).

The factor for going from dy to dx is <=sqrt(n Vh). To bound
n^p exp(qn), p=1/2 or 1, over n>=n_box, use its value at n_box if
q*n_box<-p and its stationary maximum (p/(-eq))^p otherwise for q<0.
An inconclusive q receives infinity. An upper endpoint of an Arb
enclosure of a lower bound is never used to accept a sign.

For the final line |y|>=Y define m0^n>=prod_(i != k)|xi_i|^(-1).
Indeed prod_(i != k) |slope_i|=k!(n-k)!/n^n, whose reciprocal is at most
exp(n(1-rho log rho-(1-rho)log(1-rho))) by d!>=(d/e)^d.
For the remaining prod(1+slope_i sigma) use AM-GM, with mean
1+(1+1/n)alpha sigma on i != k. Alternatively the mean of the
logs divided by n is at most its continuum integral plus
max(log d_-,log d_+)/n, by monotonicity and the zero log at i=k.
Use 32 upper rectangles of the affine denominator to bound that
integral. Take the lesser bound for m0. Set Y=max(2.4m0,2yA).
The denominator is <=(m0/|y|)^n and |sigma+iy|/|sigma+iY|<=|y|/Y.
Since deg T<=n-2, every absolute polynomial bound evaluated termwise at Y
therefore integrates for y>=Y at cost Y (m0/Y)^n times its value
at Y. Use the cheaper of the first two angular choices above.
These estimates also prove absolute convergence of the combined
sum and integral, legitimizing their interchange.

Subtract the central unsigned-wave, truncation, exterior, intermediate,
and final charges from near. In the source these quantities are
grouped as near-loss-middle-2*trunc-outer. Every step bounds the
same signed integral in the units of the statement, completing the
proof. The upper estimate adds to the unsigned tails the nearest
amplitude rectangle exp(W)(1+d0^2 l^2)^(-1/(2d0^2)) on each of
the 48 cells. The driver accepts a positive lower and finite upper.
In particular all subtractions are already included before comparing
with zero. Start logit endpoints at -2 and 10. Extend either outward in steps
of 4 until the entire residual is positive on the left and negative
on the right. Eight attempts per side suffice on the accepted boxes.
Failure to prove either sign refuses the cell.

For a rank floor kB write h_rank=sqrt(kB/k). The parameter N lies
in [h_lo/sqrt(kB*c_hi), h_hi/sqrt(kB*c_lo)]. Start at [0,1]
in h_rank, divide c into eighths, and bisect the longest of
5 times ratio width, rank-coordinate width, and t-width/4.
The limiting face h_rank=0 has no upper n; all its n-dependent
charges use stationary maxima or lower-floor powers. At every
terminal depth the procedure either proves the whole box or refuses.
The ratio/rank table in the ownership section reports certified
lower floors and the associated transcripts.

Implementation details for closed boxes. The saddle residual uses point
logits, branching at zero. i2 uses its interval integral fallback for
|d-1|<.0001, and logmean uses its series for |q|<.001. The curvature
function requires radius <6; the central calculation also requires its
disk radius <5. Its middle-band Taylor option requires zr<4 and a
negative discarded rate. All radii use the upper N endpoint where
1/sqrt(n_box) is written. A finite-length tangent alternative is available
only at a positive lower N endpoint. Its tests require ordered inverse square roots, n_box>e and n_box>2.
The source refuses unresolved boxes
at depth 23. Thus none of the limits of subdivision can certify a sign.

## 8. Low rank at large ratio

PROVED for k=2. PROVED GIVEN low-3-23-6.txt, low-24-45-6.txt
and low-46-64-6.txt for 3<=k<=64. For n>=22k every sine-grid node
has sign (G). Rank two has (G) already for n>=5.

For k=2 write theta=j*pi/n. Then 0<theta<pi/2 and r_j=tan(theta).
The roots i*r_j and -i*r_j in (F) give (-1)^j cos(theta)^n,
since 1-i tan(theta)=exp(-i theta)/cos(theta). The one remaining
root is -r_j^2; its signed contribution is n tan(theta)^2 cos(theta)^(2n).
The deviation of S/pair from 1 has modulus n y(1-y)^((n-2)/2),
y=sin(theta)^2. Differentiation gives the maximum at y=2/n.
Its log is log(2)-1+sum_{v>=1}(2/n)^v/[v(v+1)], obtained by
expanding log(1-2/n). It decreases strictly with n and the maximum
equals 1 at n=4. At n=4 interpolation or the lattice counts
E(0)=1,E(1)=6,E(2)=19 give H=1+2x+x^2 by degree two.

For every other rank in the lemma, the exact forward test is
2jk+n<=nk. On this half u=j. On the other half u=n-c-j>=1.
Define J_k=0 for ranks 3,4, J_k=1 for ranks 5..9, and J_k=2 for
ranks 10..64. Assign forward j<=J_k to counting, every other node
to sections. In particular the sections have u>=U, with U=J_k+1
forward and U=1 reversed. This tests only integers.

### Forward counts

Let i=j be one of the assigned indices, M_i=ki, N=22k, and
U_n(v)=binom(n+v-1,v), the count without a coordinate cap. Put
r_fwd=r_j on the forward half. The sequence U_n(kd)r_fwd^(kd),
d=0,1,..., is log-concave: each factor (n+v+h-1)/(v+h)
of its forward ratio decreases with v. At the center d=i the
upper and lower neighbor ratios are bounded respectively by

    P_up=S0^(-k) prod_{h=1}^k {[M_i/(M_i+h)] [1+(h-1)/(N+M_i)]},
    Q_down=prod_{h=1}^k [1-(h-1)/M_i]/[1-h/(N+M_i)],
    S0=1-(pi(1+i/22)/k)^2/6.

Indeed r_fwd <= [M_i/(n+M_i)]/S0 by sin(x)<=x and
sinc(x)>=1-x^2/6 at the larger angle (pi/k)(1+i/c);
r_fwd>=M_i/(n+M_i) by decreasing sinc. Inserting these into the
exact uncapped neighbor ratios gives the products first with n,
then with N. Every n-dependent factor so bounded decreases in n.
S0 is checked positive. The radius is strictly below one at these
centers since 2i+c<n.

For i=1 the central capped count is binom(n,k), so the uncapped
central count is at most L times the true count, with
L=prod_{h=0}^{k-1}(N+h)/(N-h) by factorwise monotonicity.
For i=2 the fraction of uncapped vectors violating a cap is at
most n(M_i/(n+M_i-1))^(i+1). For any specified coordinate >=i+1,
remove i+1 units. The ratio U_n(M_i-i-1)/U_n(M_i) is a product
of i+1 fractions (M_i-h)/(n+M_i-1-h), each at most its first.
Take a union bound. The displayed estimate decreases for n>=N since
1/n-(i+1)/(n+M_i-1)<0. Use L=1/[1-N(M_i/(N+M_i-1))^(i+1)].
The denominator is checked strictly positive.

After division by the true central term, all other terms together
in absolute value cost at most L[P_up/(1-P_up)+Q_down/(1-Q_down)] by the two
geometric sums and the uncapped majorization. The certificate
checks P_up,Q_down<1 and this full budget <.99. This includes any zero
index term, whichever parity it has. Together with the prescribed
central sign, this proves (G) at these nodes.

### Every remaining section root

Use the active radius r=exp(-w) in (0,1], including the tie r=1.
Set Z=nr and X=r^(1/(k-1)). The exact sine comparison r>=u/(u+c)
gives Z>=kU(1-r), and n>=22k gives Z>=22kr. These constraints
retain the endpoint of a slab as c tends to infinity.

For section q, ell=k-q, scale=k/ell, let b_rad=r^(scale-1) (b_rad=1 for q=0),
alpha_grid=pi/k and theta=(2h+1)pi/ell for 0<=h<=(ell-1)/2.
Only q=h=0 is excluded. Write R^2=1-2r cos(alpha_grid)+r^2. The
squared denominator ratio compared with the nearest principal wave
equals 1+r*D_qh/R^2, where the following forms are identical:

    D_qh=(1-b_rad)[2-r(1+b_rad)]+2[b_rad(1-cos(theta))-(1-cos(alpha_grid))]
        =2*b_rad(cos(alpha_grid)-cos(theta))+(1-b_rad)[2cos(alpha_grid)-r(1+b_rad)].

The angle comparison cos(alpha_grid)>=cos(theta) holds on this folded
half circle. Let g=log(1+r*D_qh/R^2)/(2r). By (F),(R) the absolute
pair contribution divided by the principal modulus is bounded by

    (k/ell)/q! * r^((eta*scale-1)q) * Z^q exp(-gZ).

Here eta=1 forward and c-1 reversed. This follows by applying
binom(n,q)<=n^q/q! to the exact radial multiplier r^(eta*scale*q)
and denominator ratio to power -n. A real terminal angle theta=pi
has half the displayed mass, because the normalized principal wave
is a pair. Replacing eta by 21 in reversal increases the bound.
The sum over every included angle, with no discarded section or
angular tail, is certified below .999. It proves (G) on both halves.

### Closed-cell arithmetic

Use X in [a,b1] contained in [0,1]. The proof covers the *closed*
interval; powers of zero with exponent zero are evaluated as one.
Define l=a^(k-1), h1=b1^(k-1), B_l=a^((k-1)q/ell),
B_h=b1^((k-1)q/ell). The following table specifies the computations
in work/lowrank6.py. All endpoints use Arb with outward rounding.

| Code | Quantity and formula | Adverse endpoint or justification |
| --- | --- | --- |
| first_count, count, 12-32 | S0,P_up,Q_down,L and full neighbor budget above | Use N=22k in each increasing reciprocal correction and decreasing cap loss. Use the exact centered integer i. |
| angles, power, 34-42 | cos((2h+1)pi/ell), X to a nonnegative power | Enumerate every conjugate pair once. Powers increase in X. |
| cell through den, 44-53 | Zmin=max(22kl,kU(1-h1)), Dmax=(1-l)^2+2h1(1-cos(alpha_grid)) | Lower both constraints on Z, upper bound R^2 term by term. |
| cell through pref, 55-63 | k/ell times b1^((k-1)(eta*k/ell-1)q)/q! | The exponent is nonnegative. Use lower allowed eta. |
| cell, first delta, 64-65 | (1-B_h)(2-h1(1+B_h))+2[B_l(1-cos(theta))-(1-cos(alpha_grid))] | All factored terms in the first product are nonnegative. |
| cell, second delta, 66-69 | 2 B_l(cos(alpha_grid)-cos(theta))+C(1-B), C=2cos(alpha_grid)-h1(1+B_h) | Choose B=B_h if C>=0, otherwise B_l for the lower endpoint of the product. Maximize the two lower bounds. |
| cell, d and g, 70-72 | d=delta/Dmax, g0=log1p(h1*d)/(2h1), limit d/2 at zero | Require delta,d positive. log(1+rd)/r decreases in r by integration of d/(1+rdx) for x in [0,1]. Thus g>=g0. |
| cell, best and charge, 73-78 | Zstar=max(Zmin,q/g0), charge=pref Zstar^q exp(-g0 Zstar) | Derivative of the log is q/Z-g0; for q=0 use the left endpoint. Half weight at pi. Sum the two q groups. |
| cover, main, 80-104 | Entire sum <.999, full forward count <.99 | Bisect a rejected X interval. Unresolved terminal width raises. Every accepted interval includes both endpoints. |

At k=3, forward, the closed leaf X in [0,1/4] has l=0, h1=1/16,
Zmin=45/16 and Dmax=17/16. Its q=0 other-angle cost is <.012910
and its total q>0 cost is <.432596. At k=64 the full centered count
budgets for i=1 and i=2 are <9.026e-10 and <.000016276.

The free maximization in Z has no upper bound on n. It includes
Z tending to infinity at any fixed r>0. At r tending to zero,
the powers are continuous in X and Zmin retains kU. The two
variables need not approach their endpoints independently:
enlarging to the whole feasible half-line only increases the bound.
No sampling of c and no stopping rule on n is used.

## 9. Certificate formulas and replay inventory

For the low-rank family use the operation-by-operation table in chapter 8.
The full terms of the signed sum use the detailed table in chapter 5.
All interval arithmetic uses python-flint Arb or Acb with outward
rounding. Each acceptance is a definite interval comparison. A depth
or iteration limit can leave an enclosure wide or refuse a region.
The guarantee is only the closed hull of leaves that passed. For a
ball x, x.upper() is used for a cost, x.lower() for available mass.
Exceptions to this shorthand (monotone endpoint evaluations, the
saddle searches and the signed central cosines) are itemized below.
The line numbers are in the work/ sources.

### Counting

| Script lines | Quantity and formula | Cell and adverse evaluation |
| --- | --- | --- |
| gradient6.py 19-46 | g(x), J(x) from the two integral formulas | Monotone endpoint values, limit 1/2 with error <=abs(x) at tiny argument. |
| gradient6.py 48-82 | p residual and normalized gradient (1) | Real c interval and delta=1/v interval. Upper p starts at 32 with a required negative sign. Keep positive endpoints on the left and negative endpoints on the right. Lower and upper tau=1/L from their adverse c,delta corners. Insert both root endpoints in (1). |
| gradient6.py 85-94, counting6.py 33-38 | .19 gradient for 2..4 | Closed half-ratio intervals and [0,1/7]. Split c or delta according to scaled width, require the whole modulus bound. |
| secants6.py 15-51 | entropy at one algebraic mean | 38 dyadic comparisons of the discrete geometric mean. Exact rational fallback on overlap. log Z increases and -beta log r decreases: enclose the two parts separately. Uniform mean or zero mean gives exact endpoint expression. |
| secants6.py 53-89 | all displacements, first two active indices | Lower U,V,Z in (2) by interval evaluation, k>=65. Drop V only for j=1. Require kZ>1, strict budget <.99. Bisect entire ceil(c)-cell, include m=c separately at 2. |
| oddcount6.py 7-28 | universal Fourier upper, ratio prefactor and first large-index row | Full beta integral at n=132 and far cost at z=65/3. At lower curvature floor substitute u=8, k=65, c=2, epsilon=.19. Pay upper and lower odd tails and the separate zero term. |
| oddcount6.py 29-53 | odd secant budget for indices 3..7 | In k0 use the lower u and higher c. Use the lower log(1+c/u) for the upper gap and the higher one for the lower gaps, and enlarge the square-root ratio with separate adverse endpoints. Sum all remaining finite lower odd indices. |
| variance6.py 9-32 | exact relative variance and generic gradient/variance covers | Bisection accepts only strictly positive lower p at 1/v in [0,1]; use expm1(p_lower) in the deficit. Bisect until V/b_cnt>2/3 or the specified gradient bound holds. |
| variance6.py 33-85 | Fourier mean, U_c,V_c, odd-tail and zero-index inequalities | n0=390 or 357, z0=130/3, adverse b_cnt from c<=9. Integrate .01 right rectangles; to the right use tangent and far Fourier tails. At c0=6 or 5.5 use the epsilon in the table. |
| fivecount6.py 8-57 | lower variance and Fourier prefactor on [4,5.5] | Same monotone lower tilt, compare with .54. n0=260, z0=35.1, X=2.6. Upper cost at the printed adverse corners. Secants include m=4 at c=4. The curvature-three control recalculates U and V at three. |
| counting6.py 8-32 | [9,22] Fourier constants and counting cells | Lower n=1161, upper c=22, z>=86; upper K_3 from beta>=1/22. Use 13 closed variance slabs, numeric gradient at 9..11, 1/32 analytic-gradient slabs at 11..22, all integer alphabets for the secants. |
| counting6.py 33-38 | [2,4] curvature eight, first two throughout | Two orientations at bisection cells, exact c=2 included. |
| endpoint6.py 12-37 | h2,h3,hr, four gradient estimates and variance losses | Substitute [i/32,(i+1)/32] throughout each expression for 22<=c<=64. For c>=64 the proof bounds each expression by a decreasing formula. |
| endpoint6.py 38-69 | high curvature 12 gaps, zero and nonzero tails | Use k=65,c=22,lambda=12. The derivative tests justify freezing u at the threshold root and curv_u at 53. The separate altered upper gap 1.5 actually exceeds its budget. |
| infinite_count6.py 5-38 | Fourier prefactor on c>=22 plus high small-index odds | Use K_3/sqrt(n)<=sqrt((1+9/22)/129)/.75, n0=2838 and z0=96.75. The small indices use the common gaps at threshold 11 and zero-term curv_u>=90. |

### Rational contour

| rational6.py lines (current source) | Quantity and formula | Adverse evaluation |
| --- | --- | --- |
| 21-59 | least, hp, hcur, jabs, complex-circle and real-axis bounds | Minimize valid upper endpoints. Geometric tail at the largest disk radius; cosine evaluated on the full subarc including possible interior extrema, linear term multiplied by its circle radius. |
| 60-109 | discrete saddle bracket | Monotone rectangle and signed trapezoid enclosures of the residual. Expand each endpoint outward, require both signs, run two 24-step sign-retaining bisections. Four corners in rho,logit bound sigma,d_-,d_+. |
| 110-136 | side variance integral, endpoint corrections, fourth powers | Lower side width/upper denominator for lower variance, opposite choice for upper variance and fourth moment. Positive trapezoid correction only on convex side. Integrate upper fourth moment by 32 right rectangles; i2 falls back at abs(d-1)<.0001. |
| 137-152 | integral log modulus and sup n^p exp(nq) | Lower side width, larger denominator, complex expansion at abs(q)<.001 for logmean; maximize over [n_min,infinity), using the stationary point or left endpoint. |
| 153-187 | locality, H, reference phase, g and err0 | n_min from upper N; H at upper disk, reference phase at upper absolute coordinate error, g at lower variance and upper fourth-moment proxy. Refuse nonpositive effective decay. |
| 188-206 | angular weights, higher waves and Gaussian/tangent integral | Use n_min in raw powers, positive square-completion parameter, increase frequency to first omitted value. A nonpositive tangent slope gives infinity. |
| 207-231 | nearest signed core and central wave loss | 48 closed x-rectangles of width 1/12: lower amplitude for positive cosine, upper amplitude otherwise. Use upper phase at right, upper amplitude at left; tail widths bounded above. |
| 232-260 | m0,Y and finite-polynomial majorants | Minimize the factorial/AM-GM bound and 32 upper log rectangles. At each candidate radius take the upper coefficient sum, then minimize only these upper bounds. |
| 261-309 | charge(l,u) for polynomial, Taylor and middle waves | Lower denominator decay at l and upper Todd radius at u. Compare the all-wave charge, local polynomial plus exterior, and analytic Taylor plus exterior. All terms nonnegative before minimization. |
| 310-330 | raw angular sum, middle bands, final power tail and sign | Verify angular sum before using 2. Upper endpoints of bands, 1.02 ratio before outward rounding. Local disk <5, middle Taylor only for zr<4 with negative rate. Depth 23 fails closed. Degree n-2 leaves an integrable square after Y. Subtract all charges in the returned lower bound. |
| contour_cover6.py 5-end | cover the closed c,h_rank,t prism | N=h_rank/sqrt(c kB) enclosed at opposite corners. Either accept a strictly positive lower and finite upper, or split, or explicitly refuse a terminal cell. The endpoint h_rank=0 is included. |

### Density and absolute/signed sections

| Script lines | Quantity and formula | Cell and adverse evaluation |
| --- | --- | --- |
| density6.py 5-13 | local H, square completion, reserved group, nearest phase | nu>=900, c>=8, abs(t)<=4, sigma<=c and c-sigma<=.5. Put nu=900 in every cost and lower c=8 in the group. |
| density6.py 14-27 | upper moments M0,M1, nonnearest sum, E1 and signed margin | First 10 angular terms explicitly, geometric ratio after wave 10. W1,W2 at n_min=57600, Gaussian envelope thereafter. Insert unrounded results, smallest E_decay=76. Subtract E1. |
| density6.py 28-32 | intermediate q=p(zeta)-g(l) | l=2,2.5,...,5.5 at smaller endpoint in g, larger in zeta, d=900, require q<-.005. |
| density_tail6.py 6-36 | real floor, polynomial, exterior, far and comparison tails | U=2,Y=6, n_min=57600,nu_min=900, entropy at rho=1/8. Taylor logs adverse at n_min, reciprocal tail integrates degree deficit two. E_outer at nu_min, E2 at c=8. Remote polynomial prefactors are derived in the density proof. |
| sparse6.py 6-12 | angular series and factorial tail | At omega=12.01 or 21 all charges increase with omega; r=1/4, Q>=5, full geometric tail. |
| sparse6.py 13-42 | high-ratio finite branch | c<=10^6, k<=100 c^3. For this branch only the hypothesis n<=.001 exp(c) justifies skipping empty cells and reducing the n upper bound. Positive costs use C,k_lower, W upper, and separate w endpoints. y cells and logarithmic gap as in the section lemma. |
| sparse6.py 43-58 | edge, cosine and budget constants | Check both cosine floors, the actual maximum of the two w regimes, and the three-term total. Beyond the meshes the proof uses inequalities in c or k that improve toward infinity. |
| newton6.py 7-25 | f, log-curvature remainder and disk norm | Radius uses the upper magnitude; 1-Y lower bounds the denominator. |
| newton6.py 26-64 | linear slope, summed activity, padded tail, real concavity | c0,k0,k1,C,W,I and eight real segments of the signed lemma. |
| newton6.py 65-85 | m-th forward difference | Cauchy bound on the second log derivative; positive series at radius k0/7. First difference integrated separately. All choices bound the same complex difference in modulus. |
| newton6.py 86-112 | phase, retained angles and both omissions | Local curvature proxy, denominator increment at first omitted angle, high-quarter radial base; whole signed lower margin after subtraction. |
| zone6.py 8-25,26-41 | independent radial proof and signed cover | Detailed table in signed lemma. No pointwise exceptional-node pass. |

### Integer join

| Operation in join6.py | Quantity | Direction |
| --- | --- | --- |
| archive, lines 22-37 | SHA-256 and exact file inventory | Require equality of all digests, exactly one transcript per tag. |
| lowranks, lines 38-49 | Rank, first active index, side costs and count budget | Strict upper comparisons and a complete set of distinct ranks. |
| domains, lines 50-75 | Closed prism slices, rank floor and total leaves, signed rectangles | Match endpoints exactly, require strictly positive lower sign bound and sufficient width on each used side. |
| scalar_bounds, lines 138-175 | Count masses, row budgets and positive two-sided leaf counts, high-ratio endpoints, radial bases, sparse budget, density comparison and tail rates | Compare each full ball to its adverse threshold. Read the density floor and size multiple from its domain line. |
| coverage, lines 76-91 | Union for each integer rank and orientation | Round the left size endpoint up, the right down. Merge through 22k. |
| read_csv, strip and machine, lines 92-120 | Actual degree, positive margin, flag, exception and missing set | Test each row, then compare each distinct pair set with its precise strip. |

### Inequalities supplied by hand

The algebra of (F),(R), reciprocity, degree, sine alignment and order,
the residue identities and the normalization of M are proved in the
grid chapter. Independent finite-size comparisons test them. All of
the following steps use analytic inequalities before any machine
specialization.

* Counting: concavity and derivative of the tilted entropy, Taylor
  tilt floor, variance inequalities, Toeplitz log-concavity, mean and
  mode mass inequalities, the sinc integral, monotone threshold root
  and zero-term maximization, c>=64 continuation, integral formulas
  for the gradient, variance mixture, characteristic-function
  inequality, geometric-law fourth moment and Fourier rectangle
  error, convexity/covariance of the neighboring gaps, propagation
  to distant counts, and monotonicity of each secant in rank.
* Absolute sections: scale derivative, angular sine chords and end
  reflection, concavity of 1-exp(-x), monotonicity of f, doubled
  modulus, factorial sum and the log/exponential estimates beyond
  the high-ratio mesh. The w>=8 reductions are displayed.
* Signed differences: exact Newton identity on a padded finite
  sequence, differential and Cauchy majorants, sign of real log
  curvature conditional on its checked segment bounds, finite
  difference cube integral, binomial modulation in imaginary height,
  monotonicity of angular weights and summation of both tail types.
* Contour: saddle parametrization, monotone/trapezoid endpoint
  enclosures, sinh product, right-sum and Jensen moment bounds,
  phase alignment, tangent integral, coefficient majorization,
  angular moment integral and far degree deficit. The density
  comparison also uses Fourier inversion, log-concavity under
  convolution, the entropy/mode bounds, group complement by
  Cauchy-Schwarz, the exponential difference bound, and remote
  prefactors. Each corner used to extend a bound toward infinite n
  is identified in the two contour chapters.


* Low ranks: the sine bounds for the two uncapped neighbor products, their
  monotonicity, the central cap loss, the squared denominator identities
  and the one-variable maximum over Z are derived in chapter 8.
* Join: the two infinite faces follow by 900c<=19800 on [8,22] and
  differentiation of 900c^2 exp(-c) above 22. The finite ownership
  and coverage of the four machine domains are checked in chapter 10.

### Replay commands

From the tree run `sh work/replay6.sh`. It runs the following
workers with `python3 -E -B -O` and checks their standard output byte
for byte. A worker path in this table is relative to work/. The join
checks the archived file bytes and the integer cover; the four CSVs are
sign-certificate inputs. The listed hashes and the read-only program
identify the release. Run `python3 -E -B -O work/join6.py --missing`
to print the prospective input and `--unconditional` to require its delivery.

| Worker and arguments | Expected transcript in out/ |
| --- | --- |
| contour_cover6.py 2 4 129 2.83 | prism-low-5.txt |
| contour_cover6.py 4 5.5 129 2.24 | prism-mid-5.txt |
| contour_cover6.py 5.5 6 129 2 | prism-six-5.txt |
| contour_cover6.py 6 6.5 142 2 | prism-sixhalf-5.txt |
| contour_cover6.py 6.5 7 197 2 | prism-seven-5.txt |
| contour_cover6.py 7 7.5 276 2 | prism-sevenhalf-5.txt |
| contour_cover6.py 7.5 8 389 2 | prism-eight-5.txt |
| contour_cover6.py 8 9 788 2 | prism-nine-5.txt |
| contour_cover6.py 9 10 1636 2 | prism-ten-5.txt |
| contour_cover6.py 6 7 129 2 0 | prism-forward-5.txt |
| counting6.py low | count-low-6.txt |
| counting6.py high | count-high-5.txt |
| fivecount6.py  | count-five-5.txt |
| variance6.py  | count-four-5.txt |
| variance6.py extend | count-extension-5.txt |
| infinite_count6.py  | count-infinite-5.txt |
| endpoint6.py  | endpoint-5.txt |
| sparse6.py  | sparse-5.txt |
| density6.py  | density-5.txt |
| density_tail6.py  | density-tail-5.txt |
| zone6.py radial, 8-25 | zone-radial-5.txt |
| zone6.py 6 7 215 reverse | zone-six-5.txt |
| zone6.py 7 8 500 | zone-seven-5.txt |
| zone6.py 8 10 2800 | zone-nine-5.txt |
| zone6.py 10 22 19800 | zone-high-5.txt |
| lowrank6.py 3 23 | low-3-23-6.txt |
| lowrank6.py 24 45 | low-24-45-6.txt |
| lowrank6.py 46 64 | low-46-64-6.txt |
| join6.py | join-6.txt |


## 10. The complete hypersimplex theorem

PROVED GIVEN the four machine files in the table below, the 9801 prospective
sign certificates identified by assumed-6.csv, and the 29 theorem transcripts
in chapter 9, including join-6.txt.
For integers 2<=k<=n/2 except (n,k)=(4,2), (G) holds at every grid
node. For every 0<=k<=n the Ehrhart h*-polynomial of the hypersimplex
has only real roots.

For k=0,n the polytope is a point. For k=1 it is a unimodular
simplex: the count at dilation d is binom(n+d-1,n-1), whose
generating series is (1-x)^(-n). Thus its numerator is 1. Reflection
x_i -> 1-x_i gives the affine lattice equivalence between levels
k and n-k (at dilation d reflect about d/2). It also gives k=n-1.
It suffices to take 2<=k<=n/2. The exceptional numerator at (4,2)
is (1+x)^2 by the rank-two calculation. At every other pair, the
increasing positive radii of chapter 1 give ordered evaluations
with alternating sign. From H(0)=1 and positive leading coefficient
in degree D=n-ceil(c), the intervals between zero, those D-1 negative
arguments in descending order, and negative infinity each contain
a root. The D disjoint intervals account for the entire degree.

### Owners of the signs

* Rank two is exact for every n>=5. At ranks 3..64 and n>=22k
  use the low-rank lemma, on its stated integer forward-index split.
  Below 22k read the positive machine rows in the first two files
  below. Their supplied strips extend to 64k and overlap the proof.
* At ranks 65..128 below 22k use the two medium-rank machine files
  and the stated prospective set. From 22k use the high-ratio
  counting comparison (indices 1,2 or lambda>=12) and the sparse
  section estimate. In fact 128 c exp(-c)<=128*22 exp(-22)<.001
  throughout this latter range.
* From rank 129 the first two active indices, and every curvature
  at or above the appropriate cutoff, belong to counting. The
  cutoffs are 8,5,4 on [2,4],[4,11/2],[11/2,infinity), with the
  smaller at a common endpoint. For the others |t|<=sqrt(lambda).
  Use the closed contour prisms in the table. On [6,7] the positive
  half has its own prism, and the reversed half its signed sections
  through 215. The next two-sided signed rectangles extend through
  500 on [7,8], 2800 on [8,10], and 19800 on [10,22].
  The corresponding strict lower margins are .00834, .01095,
  .06037 and .78348. In particular n=2k,2k+1 have the [2,4] prism
  for every interior node.
* When c>=8 and k>=900c the density estimate covers the interior.
  At c>=22, either n exp(-c)<=.001 and the sparse section estimate
  applies, or n>.001 exp(c)>900c^2. Indeed 900c^2 exp(-c) decreases
  for c>2 and is already <.001 at 22. At k>=19801 all c in [8,22]
  satisfy 900c<=19800. The prisms on [2,8] persist to infinite rank.
  These two monotone continuations complete the unbounded faces.

| Ratio interval | Rank floor | Scaled radii | Cells | Strict lower bound | Prism tag |
| --- | ---: | --- | ---: | ---: | --- |
| [2,4] | 129 | [-2.83,2.83] | 47 | .00039966 | low |
| [4,5.5] | 129 | [-2.24,2.24] | 205 | .0096138 | mid |
| [5.5,6] | 129 | [-2,2] | 255 | .0012838 | six |
| [6,6.5] | 142 | [-2,2] | 1331 | .000334722 | sixhalf |
| [6.5,7] | 197 | [-2,2] | 1228 | .000157264 | seven |
| [7,7.5] | 276 | [-2,2] | 1096 | .0000849642 | sevenhalf |
| [7.5,8] | 389 | [-2,2] | 1004 | .0000403667 | eight |
| [8,9] | 788 | [-2,2] | 949 | .0000625503 | nine |
| [9,10] | 1636 | [-2,2] | 851 | .000108766 | ten |
| [6,7] | 129 | [0,2] | 375 | .00094309 | forward |

### Machine inputs and the join

The following are supplied sign certificates. A positive margin
means (G) at every one of the D-1 nodes of that pair. The inventory
check authenticates the rows; the machine signs themselves are inputs.

| File in work/data6/ | Exact inventory | Rows | SHA-256 |
| --- | --- | ---: | --- |
| ranks_2_5_below_64k.csv | k=2..5, 2k<=n<64k. One marked exception at (4,2), 867 positive | 868 | f5a82fd467f9bf7d89badeeaa1e74192a2c914b014b34755c21d015f68fad9fd |
| certified_pairs.csv | k=6..64, 2k<=n<64k (128030), plus k=2..5, 2k<=n<=120 excluding (4,2) (455) | 128485 | ca367b00df13046b817e89df259bfc0203afe6ab675b49119eedf47886e2a58c |
| ranks_65_128_below_13k.csv | k=65..128, 2k<=n<13k | 67936 | c1bbb7184583d17487ee78eaa2745730dc28202cf46506a466c597782fd2a4f7 |
| ranks_65_128_13k_to_22k_partial.csv | available subset of k=65..128, 13k<=n<22k | 45783 | dda8a31540d5214145406d51be6d62b6c9caf6cc840eef223997998c43bbb109 |

Explicit assumption: every pair of the last strip absent from the
last file receives a positive certificate on completion of that run.
There are 55584-45783=9801 such pairs. work/join6.py --missing
streams their exact (k,n) list in order, archived as out/assumed-6.csv. The unconditional check
--unconditional raises on this archive. No prospective row is
counted as a supplied certificate.

PROVED GIVEN join-6.txt for the integer cover and input inventory.
join6.py checks the bytes of every required file against the release
manifest before reading the domains. Its scalar reader checks the reported budgets
and both orientations of the counting leaves, and supplies the density
region to the integer coverage calculation. It tests the degree, positivity,
certified flag where provided, uniqueness and strip coverage of every
row. For every prism it sums its tiled subintervals and leaf counts,
checks the allowed half, full curvature width, rank floor and lower
margin, and for each signed rectangle reads its strict orientation
token, rank interval and positive margin. For each integer rank from
129 through 19801 and each orientation independently it merges
[ceil(k*a),floor(k*b)] over the available closed intervals, including
[8k,min(22k,floor(k^2/900))] only when nonempty. Starting at 2k-1
the covered prefix must reach 22k. Above this loop use the two
continuations proved above. Every input of the shorter route is listed in chapter 9.

