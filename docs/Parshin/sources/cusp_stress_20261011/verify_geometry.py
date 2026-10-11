#!/usr/bin/env python3
"""Exact algebra audit of the T1 cusp pencil. No stable sheaf theorem is asserted."""
import json
import sympy as S
x,y,z,a,s,t,u,beta,r,U,V,b=S.symbols('x y z a s t u beta r U V b')
f=(x*x+2*z*z)*(x*x-8*x*z-2*z*z)
fa=S.expand(f.subs(z,1));q=x*z-y*y
F=(x-y*y)**2-s*fa
h=x*x-s*fa
bp=beta*beta-2*beta-2
red=lambda p:S.rem(S.expand(p),bp,beta)
s0=(1-beta)/36
h3=(4-beta)/9
A=t**4-s0;B=h3-2*t*t;C=-2*beta*t*t
D=8*beta*t**6+4*t**4+S.Rational(2,3)*(beta-2)*t*t+S.Rational(2,27)*(3-beta)
assert S.expand(f)==x**4-8*x**3*z-16*x*z**3-4*z**4
assert S.discriminant(fa,x)==-2**14*3**6
assert S.discriminant(fa.subs(x,t*t),t)==-2**38*3**12
assert S.factor(S.discriminant(h,x))==-64*s*s*(432*s*s-1)**2
assert S.factor(S.resultant(h,S.diff(h,x),x))==64*s**3*(432*s*s-1)**2
assert S.groebner([h,S.diff(h,x),S.diff(h,x,2)],s,x)==S.groebner([36*s+x-1,x*x-2*x-2],s,x)
assert red(F.subs({x:beta+u,y:t*u,s:s0})-u*u*(A*u*u+B*u+C))==0
assert red(B*B-4*A*C-D)==0
assert red(S.discriminant(D,t)-S.Rational(2**24,3**9)*(30-11*beta))==0
assert red(D.subs(t,0)-h3*h3)==0
norm=lambda p:S.expand(p.subs(beta,1+S.sqrt(3))*p.subs(beta,1-S.sqrt(3)))
assert norm(beta)==-2
assert norm(4-beta)==6
assert norm(3-beta)==1
assert norm(30-11*beta)==-2
assert norm(fa.subs(x,beta))==-1728
assert red(S.diff(F,y,2).subs({x:beta,y:0,s:s0})+4*beta)==0
assert red(S.diff(F,x,3).subs({x:beta,y:0,s:s0})-6*h3)==0
assert red(S.diff(F,s).subs({x:beta,y:0,s:s0})+fa.subs(x,beta))==0
assert S.expand(f.subs({x:-2*z,z:x},simultaneous=True)+4*f)==0
# q under (X,Y,Z)->(-2Z,sqrt(-2)Y,X) equals -2q symbolically.
assert S.expand((-2*z)*x-(-2)*y*y+2*q)==0
assert 12*1*(-4)-3*(-8)*(-16)==-432
assert -27*1*(-16)**2-27*(-8)**2*(-4)==0
# Exact degree-six tail chart: tau=r^6, u=r^2 U, y=r^3 V.
tail=red(S.expand(F.subs({x:beta+r*r*U,y:r**3*V,s:s0+r**6})))
assert S.Poly(tail,r).terms()[-1][0][0]>=6
normalized=S.cancel(tail/r**6)
assert red(normalized.subs(r,0)-(h3*U**3-2*beta*V**2-fa.subs(x,beta)))==0
# Node gluing identity: main cusp parameter t_main=y/u, tail infinity parameter l=U/V.
assert S.cancel((r**3*V/(r*r*U))*(U/V))==r
result={
 'binary_quartic_discriminant':str(-2**14*3**6),
 'branch_octic_discriminant':str(-2**38*3**12),
 'h_discriminant':str(S.factor(S.discriminant(h,x))),
 'h_hprime_resultant':str(S.factor(S.resultant(h,S.diff(h,x),x))),
 'cusp_ideal':['36*s+x-1','x^2-2*x-2'],
 'normalization_hyperelliptic_sextic':str(D),
 'normalization_sextic_discriminant':str(S.Rational(2**24,3**9)*(30-11*beta)),
 'attachment_hyperelliptic_coordinate':'t=y/(x-beta)=0, D(0)=((4-beta)/9)^2 != 0',
 'stable_tail_equation':str(red(normalized.subs(r,0))),
 'exact_node_overlap':'(y/(x-beta)) * (U/V) = r',
 'unit_norms':{'beta':str(norm(beta)),'4-beta':str(norm(4-beta)),'3-beta':str(norm(3-beta)),'30-11beta':str(norm(30-11*beta)),'f(beta)':str(norm(fa.subs(x,beta)))},
 'exact_checks':'all assertions passed; stable normalization and lattice assertions require geometric reasoning'
}
print(json.dumps(result,indent=2))
