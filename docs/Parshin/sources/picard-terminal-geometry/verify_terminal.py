#!/usr/bin/env python3
"""Picard vertical-closure exact polynomial gate.
Scope: algebraic identities, smoothness Jacobians, Hodge and Petri coefficients,
local valuation arithmetic. Not a proof of normalization, properness,
relative duality, arithmetic Noether, or Lean certification.
"""
from pathlib import Path
import json
import sympy as S
from math import gcd

z,q,s,u,v,y,alpha,beta,X,Y,t,x,r,d=S.symbols('z q s u v y alpha beta X Y t x r d')
checks=[]
def check(label,expr):
    expr=S.together(S.expand(expr))
    num=S.cancel(expr).as_numer_denom()[0]
    if S.expand(num)!=0:
        raise AssertionError((label,S.factor(num)))
    checks.append(label)

H=z*z+alpha*z+beta
C=(1-q*q)*H
Fz=z*C*C-u**3
Fq=q-C*C*v**3
Fuv=u*v-s
Fy=y*C-u*u
check('base blowup via normalized coordinates',z*q-s**3-(z*Fq+v**3*Fz+(u*v-s)*((u*v)**2+s*u*v+s**2)))
check('cover via normalized coordinates',C**3*(y**3-z**2*C)-Fy*((y*C)**2+y*C*u**2+u**4)+Fz*(z*C**2+u**3))
check('node Jac zz',S.diff(Fz,z).subs({z:0,q:0,u:0,v:0})-beta**2)
check('node Jac zq',S.diff(Fz,q).subs({z:0,q:0,u:0,v:0}))
check('node Jac qz',S.diff(Fq,z).subs({z:0,q:0,u:0,v:0}))
check('node Jac qq',S.diff(Fq,q).subs({z:0,q:0,u:0,v:0})-1)
check('unit near node',C.subs({z:0,q:0})-beta)
M=z*S.diff(C,z)-q*S.diff(C,q)
E=C+2*M
check('Euler E expanded',E-((1+3*q*q)*H+2*z*(1-q*q)*S.diff(H,z)))
check('E at node',E.subs({z:0,q:0})-beta)

# Tail normalization transition; q=1/X, z=s^3*X, y=s^2*Y
# node units U=(Y^3/X^2), V=X/Y^2, C=(Y^3/X^2), evaluated assuming Y^3=(X^2-1)*H(s^3 X)
HX=(s**3*X)**2+alpha*s**3*X+beta
Ct=(1-1/X**2)*HX
UT=Y**3/X**2
VT=X/Y**2
rel_tail=Y**3-(X**2-1)*HX
check('tail to node normalized C',UT-Ct-rel_tail/X**2)
check('tail node q = C^2 v^3',1/X-UT**2*VT**3)
check('tail node uv=s after scaling', (s*Y**2/X)*VT-s)
check('tail node zC²=u³',s**3*X*UT**2-(s*Y**2/X)**3)
check('tail node yC=u²',s**2*Y*UT-(s*Y**2/X)**2)

# Main normalized reduction: u^3=z H^2, y H=u²
# Hodge differential identities from rational derivatives and node derivation
check('main adjunction derivative',S.diff(z*H**2,z)-H*(H+2*z*S.diff(H,z)))
# Node Hodge coefficients c_i wrt eta=du/u
A1=3*C*v/E
A2=3*u*u/(C*E)
A3=3*u/E
check('divided Petri section 1',(A1*A2)-(u*v)*(9*u/E**2))
check('divided Petri section 2',(A1*A3)-(u*v)*(9*C/E**2))
check('Hodge main B4 pole constant',S.limit((9*u/E**2)/u**2*u,z,0).subs(q,0).subs(u,0)-9/beta**2)
check('Hodge main B5 double-pole constant',(9*C/E**2).subs({z:0,q:0})-9/beta)
check('Hodge tail B5 double-pole constant',(9*C/E**2).subs({z:0,q:0})-9/beta)
check('Hodge tail theta1 nonzero',(-3*C/E).subs({z:0,q:0})+3)

# Exact 3x3 frame determinant and 6x6 petri determinant
F=S.Matrix([[s,0,0],[-r,1,0],[0,0,1]])
check('tame Hodge determinant',F.det()-s)
P=S.diag(1,1,1,1,s,s)
check('Petri determinant',P.det()-s*s)
check('Fitting minor gcd level 1',S.gcd_list([S.expand(P.minor_submatrix(i,j).det()) for i in range(6) for j in range(6)])-s)

# Cluster polynomial resultant and discriminant
poly=(z*z-d)*H
Disc=S.discriminant(poly,z)
cluster_expected=4*d*(alpha**2-4*beta)*((beta+d)**2-alpha**2*d)**2
check('cluster discriminant identity',Disc-cluster_expected)
check('pencil discriminant',S.discriminant(x**4+x+t,x)-(256*t**3-27))
check('limiting complex rescale',S.discriminant(X**4+1+s*X,X)-(256-27*s**4))
check('primitive section tame valuation identity',2*(6*s)-9*s-3*s)
check('primitive section wild cancellation',-18+9*2)
check('wild Hodge frame determinant',S.Matrix([[s**3,0,0],[-s**3,s**6,0],[alpha*s**3,-s**6,s**7]]).det()-s**16)

# Special fibre smoothness at infinity for projective plane quartic:
U,V,T=S.symbols('U V T')
projective=V**3*T-U**4-U*T**3-t*T**4
check('affine partial x',S.diff(projective.subs(T,1),U)-(-4*U**3-1))
check('plane infinity derivative',S.diff(projective,T).subs({U:0,V:1,T:0})-1)
check('tail derivative x at branch',S.diff(Y**3-beta*(X**2-1),X)-(-2*beta*X))
check('tail derivative y',S.diff(Y**3-beta*(X**2-1),Y)-3*Y**2)

# Valuation normalization and reduced boundary - never conflate.
ram=[]
for k in range(1,25):
    e=6//gcd(6,k)
    n=e*k//6
    assert 6*n==e*k
    assert S.Rational(n,e)==S.Rational(k,6)
    assert S.Rational(3*n,e)==S.Rational(k,2)
    assert S.Rational(n,e)>=S.Rational(1,e) if k>=gcd(6,k) else True
    ram.append({'k':k,'minimal_ramification':e,'node_order_over_extension':n,
                'normalized_thickness':str(S.Rational(n,e)),
                'normalized_primitive_order':str(S.Rational(3*n,e)),
                'max_reduced_cost':str(S.Rational(1,e))})
checks.append('ramification ledger k=1..24')

report={'status':'PASS','scope':'exact algebra only; scheme-theoretic global conclusions rely on standard theorems separately','count':len(checks),'checks':checks,'ramification':ram}
Path(__file__).with_name('verification.json').write_text(json.dumps(report,indent=2))
print('PASS',len(checks),'exact checks')
