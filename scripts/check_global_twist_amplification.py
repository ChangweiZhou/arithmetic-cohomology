#!/usr/bin/env python3
"""Actual cyclic base-cover stress and small MW cubic field-cost components.

Field discriminants below are Q(cuberoot(w)) only, not complete stable fields
or arithmetic admission scores. No metric constants are supplied here.
"""
from fractions import Fraction as Q
from pathlib import Path
from math import gcd
import json,math
import sympy as S
from sympy.polys.numberfields import round_two
ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/'docs/Parshin/sources/global_twist_20261011'
covers=[]
for n in range(2,121):
 # z^n=(a^2-xi^2)(a^2+xi^2)^(n-1): four valuations coprime to n,
 # and pole order 2n, so there is no extra branch at infinity.
 g=n-1
 residual=6//gcd(6,n)
 kappa=Q(2*g-2)+4*(1-Q(1,residual))
 R=4*Q(n-gcd(n,6),6)
 assert kappa==n*Q(4,3)+R and R>=0
 ratio=Q(9,4)*kappa/n
 assert ratio==Q(9,2)-Q(3,2)*Q(gcd(n,6),n) and ratio>=3
 assert (ratio==3)==(6%n==0)
 covers.append(dict(degree=n,genus=g,residual_cusp_index=residual,kappa=str(kappa),orbifold_excess=str(R),geometric_ratio=str(ratio),full_ledger_complete=False,stress_admitted=False))
x=S.symbols('x')
# A primitive element r+i for the fixed cusp field: polynomial and order
# discriminant verify that an integral order is supported only at 2,3.
poly=S.Poly(S.resultant(x**4-3,(S.Symbol('t')-x)**2+1,x),S.Symbol('t'))
assert poly.degree()==8 and poly.is_irreducible
fixed_order_disc=S.discriminant(poly)
primitive_factors=S.factorint(abs(fixed_order_disc))
# Use the tensor-product integral order, not the nonmaximal primitive order.
Tr=S.Matrix([[4 if i+j==0 else 12 if i+j==4 else 0 for j in range(4)] for i in range(4)])
Ti=S.Matrix([[2,0],[0,-2]])
tensor_disc=S.kronecker_product(Tr,Ti).det()
assert tensor_disc==2**24*3**6
factors=S.factorint(abs(tensor_disc)); assert set(factors)<={2,3}
rows=json.loads((ROOT/'docs/Parshin/sources/mw_twist_20261011/published_exact_streams.json').read_text())['rows']
fields=[]
for c,n in [(26,2),(26,3),(11,2)]:
 row=next(r for r in rows if r['c']==c and r['n']==n)
 u,v,w=map(int,(row['u'],row['v'],row['w']))
 assert 432*u**4-v**4==c*w*w and gcd(u,v)==1
 p=S.Poly(x**3-w,x); assert p.is_irreducible
 ZK,dK=round_two(p)
 order_disc=-27*w*w
 basis_det=ZK.matrix.det()/ZK.denom**3
 index=S.Rational(1/basis_det)
 assert index.is_Integer and index>0
 assert order_disc==dK*index**2
 fields.append(dict(c=c,n=n,u=str(u),v=str(v),w=str(w),degree=3,field_discriminant=str(dK),power_order_discriminant=str(order_disc),power_order_index=str(index),maximal_basis=str(ZK),normalized_absolute_discriminant=math.log(abs(dK))/3,cubic_component_only=True,whole_stable_field_discriminant_computed=False,metric_ledger_complete=False,stress_admitted=False))
out=dict(status='PASS',cyclic_cover_cases=len(covers),equal_ratio_degrees=[r['degree'] for r in covers if r['geometric_ratio']=='3'],minimum_geometric_ratio='3',cover_family='z^n=(a^2-xi^2)(a^2+xi^2)^(n-1)',fixed_field_primitive_polynomial=str(poly.as_expr()),primitive_power_order_discriminant=str(fixed_order_disc),primitive_order_prime_support={str(p):int(e) for p,e in primitive_factors.items()},fixed_tensor_order_discriminant=str(tensor_disc),fixed_order_prime_support={str(p):int(e) for p,e in factors.items()},covers=covers,cubic_field_components=fields,scope='Exact geometric RH test plus SymPy maximal-order computations for cubic components; no complete arithmetic stress row')
(OUT/'amplification_and_field_components.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({k:out[k] for k in ['status','cyclic_cover_cases','equal_ratio_degrees','minimum_geometric_ratio','fixed_field_primitive_polynomial','fixed_order_prime_support']},indent=2))
for f in fields: print('Cubic component',f['c'],f['n'],'disc',f['field_discriminant'],'normalized',f['normalized_absolute_discriminant'])
