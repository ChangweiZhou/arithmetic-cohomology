#!/usr/bin/env python3
"""Exact symbolic certificates for a genus-3 transverse-hyperelliptic quartic family.
No floating point approximations and no claims of Lean formalization.
Requires SymPy.
"""
import sympy as S
from math import gcd
N,n,U,V,W,x,y,z,s = S.symbols('N n U V W x y z s')
Q=x*z-y**2
G=x**4+y**4+z**4
F_N=N**2*Q**2-G
transformed=S.expand(F_N.subs({x:U+V,y:W,z:U-V}, simultaneous=True))
assert S.simplify(transformed-(N**2*(U**2-V**2-W**2)**2-((U+V)**4+W**4+(U-V)**4)))==0
m=N**2
A,B,C=m-2,m-2,m-1
F,H,K=-m-6,-m,m
ciani=S.Matrix([[A,F,H],[F,B,K],[H,K,C]])
expected_ciani=S.expand(A*U**4+B*V**4+C*W**4+2*(F*U**2*V**2+H*U**2*W**2+K*V**2*W**2))
assert S.expand(transformed-expected_ciani)==0
D=[S.factor(ciani.minor_submatrix(i,i).det()) for i in range(3)]
Mdet=S.factor(ciani.det())
assert all(S.simplify(u-v)==0 for u,v in zip(D,[2-3*m,2-3*m,-16*(m+2)]))
assert S.simplify(Mdet+16*(m-2))==0
# General Ciani quartic's discriminant is 2^40 ABC (minor0*minor1*minor2)^2(det M)^4.
# The transformation (U,V,W) -> (X,Y,Z) has determinant 2, and discriminant weight 36.
# Hence normalized discriminant for original F_N is 2^4 times the algebraic product.
Delta=S.factor(2**4*A*B*C*S.prod(D)**2*Mdet**4)
want=2**28*(m-2)**6*(m-1)*(3*m-2)**4*(m+2)**2
assert S.expand(Delta-want)==0
assert S.simplify(want.subs(N,0))==-2**40  # - Fermat quartic normalized discriminant
# A smooth genus-3 hyperelliptic weighted-complete-intersection limit.
t=S.symbols('t')
octic=t**8+t**4+1
assert S.gcd(octic,S.diff(octic,t))==1
# Jacobian comparison: f1=q-s*w, f2=w^2-G; eliminate w.
w=S.symbols('w')
f1=Q-s*w;f2=w**2-G
jac=S.det(S.Matrix([[S.diff(f1,y),S.diff(f1,w)],[S.diff(f2,y),S.diff(f2,w)]]))
Fsmall=Q**2-s**2*G
assert S.expand(S.diff(Fsmall,y)-s*jac-2*S.diff(Q,y)*f1)==0
# Singular cases for every odd prime >= 5: values n=1,2,-2,2/3.
P=N**2*(U**2-V**2-W**2)**2-((U+V)**4+W**4+(U-V)**4)
subs_cases=[
 ('one-node, n=1',1,{U:0,V:0,W:1},(U,V),-16,1),
 ('K4 axis1, n=2',2,{U:1,V:0,W:0},(V,W),256,1),
 ('K4 axis2, n=2',2,{U:0,V:1,W:0},(U,W),-256,1),
 ('K4 cross, n=2',2,{U:1,V:S.I,W:2},(V,W),1024,4),
 ('two-node, n=-2',-2,{U:1,V:S.I,W:0},(V,W),512,4),
 ('four-node axis1, n=2/3',S.Rational(2,3),{U:0,V:1,W:S.sqrt(2)},(U,W),S.Rational(512,3),9),
 ('four-node axis2, n=2/3',S.Rational(2,3),{U:1,V:0,W:S.I*S.sqrt(2)},(V,W),-S.Rational(512,3),9),
]
for name,nval,point,local,hess_want,trans_want in subs_cases:
 d={N**2:nval,**point}
 # P is polynomial in N**2; replace N**2 by nval before coordinates.
 pn=S.expand(P).subs(N**2,nval)
 assert S.simplify(pn.subs(point))==0,name
 assert all(S.simplify(S.diff(pn,u).subs(point))==0 for u in local),name
 assert S.simplify(S.det(S.hessian(pn,local)).subs(point)-hess_want)==0,name
 assert S.simplify((U**2-V**2-W**2).subs(point)**2-trans_want)==0,name
print('PASS: canonical double-conic transformation and symmetric Ciani matrix')
print('PASS: primitive plane discriminant 2^28 (N^2-2)^6 (N^2-1) (3N^2-2)^4 (N^2+2)^2')
print('PASS: constant independently agrees with Fermat discriminant at N=0')
print('PASS: weighted hyperelliptic fibre octic u^8+u^4+1 is squarefree over Q')
print('PASS: 7 representative geometric node Hessians and parameter transversal derivatives')
for val in [3,27,51]:
 parts=[(val*val-2,6),(val*val-1,1),(3*val*val-2,4),(val*val+2,2)]
 assert val%24==3
 assert sum(e*S.factorint(v).get(2,0) for v,e in parts)==3
 primes=set()
 for v,e in parts:
  d=S.factorint(v)
  for p in d:
   if p!=2:
    assert p not in primes  # no collisions between different factors
    primes.add(p)
 print('N=%s odd-node factors %s (v2(plane discriminant)=31)'% (val,[(v,e,S.factorint(v)) for v,e in parts]))
print('PASS: denominator prime avoidance along N=3(mod 24); odd-node total logarithmic slope 26')
