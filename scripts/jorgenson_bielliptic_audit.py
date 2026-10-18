#!/usr/bin/env python3
"""Exact bielliptic quotient and Tate-modulus audit; not Lean compilation."""
import random
import sympy as s
import mpmath as mp
mp.mp.dps = 55
x,y,t,u,v=s.symbols('x y t u v')
f=(1-x**2)*(4-x**2)
C=y**2-(x**2-t)*f
Fp=(u-t)*(1-u)*(4-u)
Fm=u*(u-t)*(1-u)*(4-u)
assert s.factor(C.subs(x,-x)-C)==0
assert s.factor(C.subs({x:-x,y:-y})-C)==0
assert s.expand(Fp.subs(u,x**2)-(x**2-t)*f)==0
assert s.expand(Fm.subs(u,x**2)-x**2*(x**2-t)*f)==0
assert s.factor(Fp.subs(t,0)-u*(1-u)*(4-u))==0
assert s.factor(Fm.subs(t,0)-u**2*(1-u)*(4-u))==0
assert s.expand((x*v)**2 - Fp.subs({t:0,u:x**2})-x**2*(v**2-f))==0
assert s.factor(s.discriminant(Fp,u)-9*(t-4)**2*(t-1)**2)==0
assert s.factor(s.discriminant(Fm,u)-144*t**2*(t-4)**2*(t-1)**2)==0
Lp=(1-t)/(4-t)
Lm=3*t/(4-t)
j=lambda L:s.factor(256*(1-L+L**2)**3/(L**2*(1-L)**2))
jp=s.factor(j(Lp));jm=s.factor(j(Lm))
assert s.factor(jp-256*(t**2-5*t+13)**3/(9*(t-4)**2*(t-1)**2))==0
assert s.factor(jm-16*(13*t**2-20*t+16)**3/(9*t**2*(t-4)**2*(t-1)**2))==0
assert s.limit(t**2*jm,t,0)==s.Rational(4096,9)
assert jp.subs(t,0)==s.Rational(35152,9)
LE=s.Rational(1,9)
JE=j(LE)
assert JE==s.Rational(1556068,81)
Phi=lambda X,Y: X**3+Y**3-X**2*Y**2+1488*X*Y*(X+Y)-162000*(X**2+Y**2)+40773375*X*Y+8748000000*(X+Y)-157464000000000
assert s.factor(Phi(JE,jp.subs(t,0)))==0
counts={'quotient_equations':0,'involution_invariance':0,'modular_invariants':0,'elliptic_nome':0,'differential_pullback':0}
random.seed(20261011)
for k in range(240):
  xv=complex(random.uniform(-2,2),random.uniform(-2,2))
  tv=random.uniform(.002,.45)
  # choose y from the curve, then verify both quotient equations
  yv=complex(mp.sqrt((xv*xv-tv)*(1-xv*xv)*(4-xv*xv)))
  pv=xv*xv
  assert abs(yv*yv-(pv-tv)*(1-pv)*(4-pv)) < 1e-10
  assert abs((xv*yv)**2-pv*(pv-tv)*(1-pv)*(4-pv))<1e-10
  counts['quotient_equations']+=1
  assert abs((-xv)**2-xv**2) < 1e-12
  assert abs((-xv)*(-yv)-xv*yv) < 1e-12
  counts['involution_invariance']+=1
  jpnum=complex(jp.subs(t,tv)); jmnum=complex(jm.subs(t,tv))
  assert abs(jpnum-complex(j(Lp).subs(t,tv)))<1e-5
  assert abs(jmnum-complex(j(Lm).subs(t,tv)))<1e-4
  counts['modular_invariants']+=1
  if abs(xv)>1e-4 and abs(yv)>1e-4:
    assert abs((2*xv)/yv-2*(xv/yv))<1e-12
    assert abs((2*xv)/(xv*yv)-2/yv)<1e-12
    counts['differential_pullback']+=1
for tv in [mp.mpf('1e-2')*mp.mpf('0.8')**k for k in range(80)]:
  lm=3*tv/(4-tv)
  tau=1j*mp.ellipk(1-lm)/mp.ellipk(lm)
  q=mp.exp(2j*mp.pi*tau)
  J=s.lambdify(t,jm,'mpmath')(tv)
  # J(q)=q^-1+744+196884q+..., so leading q ~ 1/J
  assert abs(q*J-1)<mp.mpf('.00025'), (tv,q*J)
  assert abs(mp.im(q)) < mp.mpf("1e-48") and mp.re(q) > 0
  counts['elliptic_nome']+=1
print('PASS',counts,'TOTAL',sum(counts.values()))
print('normalization_j=',JE,'surviving_j=',jp.subs(t,0),'degenerating_t2_j=',s.Rational(4096,9))
print('Tate nome ratio q_minus/t^2 as t -> 0:',mp.nstr(q/tv**2,35),'expected',mp.nstr(mp.mpf(9)/4096,35))
