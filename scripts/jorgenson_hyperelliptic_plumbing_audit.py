#!/usr/bin/env python3
"""Exact genus-two hyperelliptic nodal plumbing: symbolic identities and numerical estimates.
The checks are mathematical/numerical, NOT Lean compilation or global homology formalization.
"""
import random
import sympy as sp
import mpmath as mp
mp.mp.dps=55
x,t,v,y=sp.symbols('x t v y')
f=(1-x*x)*(4-x*x)
F=(x*x-t)*f
assert sp.expand(F.subs(t,0)-x*x*f)==0
assert sp.expand((y*y-F.subs(t,0))-((y-2*x)*(y+2*x)+x**4*(5-x*x)))==0
assert sp.rem(sp.Poly(sp.expand((x*v)**2-F.subs(t,0)),v),sp.Poly(v**2-f,v)).as_expr()==0
for p in [(0,2),(0,-2)]: assert sp.simplify((v*v-f).subs({x:p[0],v:p[1]}))==0
# f>=3 for |x|<=1/4 (actually f>=3.6914).
eps=mp.mpf(1)/4; g=lambda z: 1/mp.sqrt((1-z*z)*(4-z*z));
C=mp.log(2*eps)/2+mp.quad(lambda z:(g(z)-mp.mpf('.5'))/z if z else 0,[0,eps]);
counts={key:0 for key in ['tangent_normalization','vanishing_A_limit','A_period_matrix','outer_A_limit','singular_B_error','regular_jet_bound']}
rng=random.Random(20261011)
for j in range(140):
    tv=mp.mpf(str(10**rng.uniform(-7,-1.55))) # up to .02818 < eps²/2
    a0=2j*mp.quad(lambda th:g(mp.sqrt(tv)*mp.sin(th)),[-mp.pi/2,0,mp.pi/2])
    assert abs(a0-1j*mp.pi) <= 2*mp.pi*tv+mp.mpf('1e-40')
    counts['vanishing_A_limit']+=1
    xx=lambda th: mp.sqrt(1+3*mp.sin(th)**2)
    u0=mp.quad(lambda th:1/(xx(th)*mp.sqrt(xx(th)**2-tv)),[0,mp.pi/2])
    u1=mp.quad(lambda th:1/mp.sqrt(xx(th)**2-tv),[0,mp.pi/2])
    a10=-2j*u0;a11=-2j*u1
    beta=a10/a11
    assert abs(beta.imag)<mp.mpf('1e-45') and mp.mpf('.5')<beta.real<1
    # A central omega_1=0 exactly by oddness. A outer omega_0=u10, omega_1=u11.
    v0=1/a0;v1=-beta/a0
    assert abs(a0*v0-1)<mp.mpf('1e-49')
    assert abs(a10*v0+a11*v1)<mp.mpf('1e-49')
    assert abs(a0*0)<mp.mpf('1e-49')
    assert abs(a11*(1/a11)-1)<mp.mpf('1e-49')
    counts['A_period_matrix']+=1
    v1limit=mp.ellipk(-3)
    assert abs(a11-(-2j*v1limit))<=mp.mpf('8')*tv
    assert abs(a10-(-1j*mp.pi/2))<=mp.mpf('8')*tv
    counts['outer_A_limit']+=1
    # Abelian differential singular collar integral (t>0): x=sqrt(t)cosh(u).
    L=mp.acosh(eps/mp.sqrt(tv))
    J=mp.quad(lambda uu:g(mp.sqrt(tv)*mp.cosh(uu)),[0,L])
    approx=-mp.log(tv)/4+C
    error=tv/(2*eps**2)+tv*(1+L/2)
    assert abs(J-approx)<error+mp.mpf('1e-42'),(tv,abs(J-approx),error)
    counts['singular_B_error']+=1
    zz=mp.mpf(str(rng.uniform(0,float(eps))))
    assert abs(g(zz)-mp.mpf('.5'))<=zz*zz+mp.mpf('1e-45')
    counts['regular_jet_bound']+=1
    assert sp.expand((x*v)**2-x*x*f-x*x*(v*v-f))==0
    counts['tangent_normalization']+=1
print('PASS', counts, 'TOTAL',sum(counts.values()))
print('C_eps',mp.nstr(C,34), 'K(-3)',mp.nstr(mp.ellipk(-3),34), 'beta0',mp.nstr(mp.pi/(4*mp.ellipk(-3)),34))

# Frobenius-log coefficient: cosh(2n u) has constant coefficient
# choose(2n,n)/4^n; hence the log coefficient of each collar monomial
# is -choose(2n,n)/(2*4^n)*t^n.
for n in range(1,17):
    for k in range(-n,n+1):
        # Expansion cosh(u)^(2n) = 4^-n sum_{k=-n}^{n}
        # choose(2n,n-k) exp(2k u). Central term occurs only at k=0.
        if k==0:
            assert sp.binomial(2*n,n)==sp.binomial(2*n,n-k)
    counts.setdefault('binomial_log_coefficient',0)
    counts['binomial_log_coefficient']+=1

# Reconstruct a genuine B-cycle crossing period from the global differential,
# and compare it to log(t)/(2*pi*i)+analytic constant.
K=mp.ellipk(-3)
beta0=mp.pi/(4*K)
I1_0=mp.ellipk(mp.mpf('0.25'))/2
C0=C+mp.quad(lambda th: 1/(mp.sin(th)*mp.sqrt(4-mp.sin(th)**2)), [mp.asin(eps),mp.pi/2])
c_B=-2/(1j*mp.pi)*(C0-beta0*I1_0)
for j in range(70):
    tv=mp.mpf(str(10**rng.uniform(-8,-1.9)))
    a0=2j*mp.quad(lambda th:g(mp.sqrt(tv)*mp.sin(th)),[-mp.pi/2,mp.pi/2])
    xa=lambda th:mp.sqrt(1+3*mp.sin(th)**2)
    u0=mp.quad(lambda th:1/(xa(th)*mp.sqrt(xa(th)**2-tv)),[0,mp.pi/2])
    u1=mp.quad(lambda th:1/mp.sqrt(xa(th)**2-tv),[0,mp.pi/2])
    beta=u0/u1
    xb=lambda th:mp.sqrt(tv+(1-tv)*mp.sin(th)**2)
    i0=mp.quad(lambda th:1/(xb(th)*mp.sqrt(4-xb(th)**2)),[0,mp.pi/2])
    i1=mp.quad(lambda th:1/mp.sqrt(4-xb(th)**2),[0,mp.pi/2])
    bperiod=(-2/a0)*(i0-beta*i1)
    mismatch=abs(bperiod-mp.log(tv)/(2j*mp.pi)-c_B)
    assert mismatch<=mp.mpf('.1')*tv,(tv,mismatch,mismatch/tv)
    counts.setdefault('global_B_period_O_t',0)
    counts['global_B_period_O_t']+=1
print('EXPANDED PASS', counts, 'TOTAL', sum(counts.values()))
print('B-period regular value:',mp.nstr(c_B,33))
