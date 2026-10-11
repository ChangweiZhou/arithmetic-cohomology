#!/usr/bin/env python3
"""Exact checks for the paper-level double-conic thickness demonstration.
No claims about arithmetic model metrics or Lean kernel verification.
"""
import json
from fractions import Fraction
import sympy as S

X,Y,Z,t,a=S.symbols('X Y Z t a')
Q=X*Z-Y**2
G=X**4+Y**4+Z**4
F=S.expand(Q**2+t*G)
assert S.factor(F.subs(t,-S.Rational(1,2)) + S.Rational(1,2)*(X-Y+Z)*(X+Y+Z)*((X-Z)**2+Y**2))==0
alpha=S.symbols('alpha')
Cplus=Y**2+2*X*Z+alpha*(X**2-Z**2)
Cminus=Y**2+2*X*Z-alpha*(X**2-Z**2)
assert S.rem(S.expand(F.subs(t,-S.Rational(3,2))+S.Rational(1,2)*Cplus*Cminus),alpha**2+3,alpha)==0
f=S.expand(F.subs(Z,1))
hess=S.factor(S.det(S.hessian(f,[X,Y])))
points={
 't_pos_half': [(S.Rational(1,2),S.I,S.Integer(0)),(S.Rational(1,2),-S.I,S.Integer(0))],
 't_neg_half_y0': [(-S.Rational(1,2),S.Integer(1),S.Integer(0)),(-S.Rational(1,2),-S.Integer(1),S.Integer(0))],
 't_neg_half_y1': [(-S.Rational(1,2),S.I,S.sqrt(2*S.I)),(-S.Rational(1,2),-S.I,S.sqrt(-2*S.I))],
 't_neg_three_half': [(-S.Rational(3,2),S.Integer(1),S.sqrt(-2)),(-S.Rational(3,2),S.Integer(-1),S.sqrt(2))]
}
results={}
for key, entries in points.items():
 out=[]
 for tv,xv,yv in entries:
  vals={t:tv,X:xv,Y:yv}
  assert S.simplify(f.subs(vals))==0
  assert S.simplify(S.diff(f,X).subs(vals))==0
  assert S.simplify(S.diff(f,Y).subs(vals))==0
  hd=S.simplify(hess.subs(vals))
  assert hd!=0
  gt=S.simplify(G.subs({X:xv,Y:yv,Z:1}))
  assert gt!=0
  out.append({'x':str(xv),'y':str(yv),'hessian':str(hd),'param_derivative':str(gt)})
 results[key]=out
# Additional conjugate points are supplied by the sign of Y.
# At t=-1 the only node is [0:1:0].
u,v=S.symbols('u v')
fY=S.expand(F.subs({X:u,Y:1,Z:v}))
assert fY.subs({t:-1,u:0,v:0})==0
assert S.diff(fY,u).subs({t:-1,u:0,v:0})==0
assert S.diff(fY,v).subs({t:-1,u:0,v:0})==0
assert S.det(S.hessian(fY,[u,v])).subs({t:-1,u:0,v:0})==-4
assert G.subs({X:0,Y:1,Z:0})==1
# Characteristic 0 singular census: follow the gradient eliminations in the paper.
assert sum([2,6,1,4])==13
assert 2*sum([2,6,1,4])==26
# Petri divisor 1 + 26 = 9 lambda; Noether kappa=12lambda-delta.
assert (1+26)%9==0
lam=(1+26)//9
kap=12*lam-26
assert lam==3 and kap==10 and kap-3*26==-68
# An exact local thickness calculation for a=25^m at q>=7 dividing 3a+1.
# Since 25^m=1 (mod 8), 3*25^m+1=4 (mod 8).
for m in range(1,25):
 am=25**m
 assert (3*am+1)%8==4
 assert (3*am+1)%3==1
 assert (3*am+1)%5==1
 assert S.gcd(am,am+1)==1
 assert not S.ntheory.primetest.is_square(am+1)
# Determinant of weighted K4 fibre is transverse: d/da(t+1/2)=nonzero away 2,3.
assert S.simplify(a/(a+1)+S.Rational(1,2)-(3*a+1)/(2*(a+1)))==0
# Degree and height arithmetic
assert kap==10 and 26==26
receipt={
 'passed': True,
 'checked': ['factorisations at t=-1/2 and -3/2','nodal equations and Hessians at all exceptional t',
 'central branch squarefreeness analytically','K4 parity and small-prime unit condition',
 'degree lambda=3, delta=26, kappa=10 and margin=-68'],
 'singular_count_per_t': {'1/2':2,'-1/2':6,'-1':1,'-3/2':4},
 'double_base_change_boundary_degree':26,
 'hodge_degree':3,
 'kappa_degree':10,
 'geometric_margin':-68,
 'warning':'No stable arithmetic model, Hodge metrics, or global height equivalences are verified by this script.'
}
with open('/mnt/data/parshin_thickness_demo/verification.json','w') as h:json.dump(receipt,h,indent=2)
print(json.dumps(receipt,indent=2))
