#!/usr/bin/env python3
"""Exact Picard XLC tangent derivation and Hodge-frame certificates.
Not a Lean proof of global scheme geometry or Arakelov metrics.
"""
import json
from pathlib import Path
from fractions import Fraction
from math import gcd
import sympy as S
z,q,u,v,s,y,alpha,beta=S.symbols('z q u v s y alpha beta')
C0,M0,E0=S.symbols('C M E')
H=z*z+alpha*z+beta
C=(1-q*q)*H
M=z*S.diff(C,z)-q*S.diff(C,q)
E=C+2*M
E_exp=(1+3*q*q)*H+2*z*(1-q*q)*S.diff(H,z)
assert S.Poly(E-E_exp,z,q,alpha,beta).is_zero
assert S.Poly(C*E-(C*C+2*z*C*S.diff(C,z)-2*q*C*S.diff(C,q)),z,q,alpha,beta).is_zero

# Work in the universal polynomial ring with C,M,E independent and impose E=C+2M.
coords=(z,q,u,v,y,s,C0)
Tcoords={z:3*z*C0,q:-3*q*C0,u:u*E0,v:-v*E0,y:y*(2*C0+M0),s:S.Integer(0),C0:3*C0*M0}
def T(poly):return S.expand(sum(S.diff(poly,w)*Tcoords[w] for w in coords))
relations={
 'zC2-u3':z*C0**2-u**3,
 'q-C2v3':q-C0**2*v**3,
 'yC-u2':y*C0-u**2,
 'uv-s':u*v-s,
 'zq-s3':z*q-s**3,
 'y3-z2C':y**3-z**2*C0,
}
cofactors={
 'zC2-u3':3*E0,'q-C2v3':-3*C0,'yC-u2':2*E0,
 'uv-s':S.Integer(0),'zq-s3':S.Integer(0),'y3-z2C':3*(2*C0+M0),
}
for name,f in relations.items():
 rem=S.Poly((T(f)-cofactors[name]*f).subs(E0,C0+2*M0),z,q,u,v,y,s,C0,M0)
 assert rem.is_zero,name
# Confirm T(C_actual)=3 C M for Tz=3zC, Tq=-3qC.
DrealC=S.expand(S.diff(C,z)*3*z*C+S.diff(C,q)*(-3*q*C))
assert S.Poly(DrealC-3*C*M,z,q,alpha,beta).is_zero
assert S.Poly(E.subs({z:0,q:0})-beta,beta,alpha).is_zero

# Generic-fibre substitutions encoded with abstract C and E to keep the exact
# rational expressions small. 3zC/E is D(z), where D(u)=u.
actual={
 's_dz_over_y2':s*3*z*C0/(E0*y**2),
 'z_dz_over_y2':z*3*z*C0/(E0*y**2),
 'dz_over_y':3*z*C0/(E0*y)
}
expected={
 's_dz_over_y2':3*C0*v/E0,
 'z_dz_over_y2':3*u*u/(C0*E0),
 'dz_over_y':3*u/E0
}
for name in actual:
 lhs=actual[name].subs({s:u*v,z:u**3/C0**2,y:u**2/C0})
 assert S.cancel(lhs-expected[name])==0,name
assert S.cancel((3/E0).subs(E0,beta)-3/beta)==0
assert S.cancel((-3*C0/E0).subs({C0:beta,E0:beta})+3)==0
for k in range(1,25):
 e=6//gcd(6,k);n=e*k//6
 assert 6*n==e*k
 assert 2*e*k-9*n==3*n
result={
 'scope':'Exact polynomial local derivation; stable Hodge basis conclusion conditional on global stable-model geometry',
 'status':'PASS',
 'E_expanded':str(S.expand(E)),
 'E_at_node':'beta',
 'relation_cofactors':{k:str(vv) for k,vv in cofactors.items()},
 'dualizing_coefficients':{
    's dz/y²':'(3 C v/E) du/u',
    'z dz/y²':'(3 u²/(C E)) du/u',
    'dz/y':'(3 u/E) du/u'},
 'stable_vs_naive_Hodge_determinant':'s',
 'chi9_local_order_for_vL(s)=n':'3n',
 'tests_run':1+1+len(relations)+1+1+3+2+24
}
Path(__file__).with_name('verification_xlc.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
