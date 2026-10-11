#!/usr/bin/env python3
"""Exact finite stress tests; no global arithmetic score or Jacobian claim."""
from fractions import Fraction as Q
from math import gcd
from pathlib import Path
import json
import sympy as S

OUT = Path(__file__).resolve().parents[1]/'docs/Parshin/sources/stress_execution_20261011'
T = S.symbols('T')

def valuation(a,p=5):
    if not a: return None
    n=0
    while a%p==0: a//=p; n+=1
    return n

def hensel(u,precision):
    # Unique root x=0 mod 5 of F(x)=u^2; F'(0)=24 is a unit.
    modulus=5; x=0
    for _ in range(1,precision):
        f=x*(x-1)*(x-2)*(x-3)*(x-4)-u*u
        fp=5*x**4-40*x**3+105*x*x-100*x+24
        digit=(-(f//modulus)*pow(fp,-1,5))%5
        x+=modulus*digit; modulus*=5
    assert (x*(x-1)*(x-2)*(x-3)*(x-4)-u*u)%modulus==0
    return x,modulus

ramification=[]
for d in range(1,9):
    proposals=[(T**d,1,'monomial'),(T**d+T+1,1,'polynomial'),
               (T**d+1,T+2,'rational'),(T**d+T+1,T**d+2,'balanced_rational')]
    for a,b,kind in proposals:
        a=S.Poly(a,T,domain=S.QQ); b=S.Poly(b,T,domain=S.QQ)
        common=S.gcd(a,b); a=a.exquo(common); b=b.exquo(common)
        degree=max(a.degree(),b.degree())
        if degree==0: continue
        N=432*a**4-b**4
        coeff,parts=S.sqf_list(N)
        product=S.Poly(coeff,T,domain=S.QQ)
        for f,e in parts:
            assert S.gcd(f,f.diff()).degree()==0
            product*=f**e
        assert product==N
        for i,(f,e) in enumerate(parts):
            for g,k in parts[i+1:]: assert S.gcd(f,g).degree()==0
        profile=[{'count':int(f.degree()),'multiplicity':int(e)} for f,e in parts]
        total=sum(z['count']*z['multiplicity'] for z in profile)
        assert total==4*degree  # infinity does not lie over a quartic root here
        R=sum(z['count']*(z['multiplicity']-1) for z in profile)
        cost=sum((Q(z['count']*(6-gcd(6,z['multiplicity'])),6) for z in profile),Q(0))
        budget=degree-1 if b.degree()==0 else 2*degree-2
        assert R<=budget
        bound=Q(7,12)+Q(1,4*degree) if b.degree()==0 else Q(1,3)+Q(1,2*degree)
        assert cost/Q(4*degree)>=bound>Q(1,9)
        ramification.append(dict(kind=kind,degree=degree,numerator=str(a.as_expr()),denominator=str(b.as_expr()),profile=profile,total=total,ramification=R,cost=str(cost),ratio=str(cost/Q(4*degree)),budget=budget,threshold_admitted=False))

sharp=5*T-110592*T**5
N=S.Poly(432*sharp**4-1,T); _,parts=S.sqf_list(N)
assert sorted((f.degree(),e) for f,e in parts)==[(4,2),(12,1)]
ramification.append(dict(kind='sharp_polynomial',degree=5,numerator=str(sharp),denominator='1',profile=[dict(count=4,multiplicity=2),dict(count=12,multiplicity=1)],total=20,ramification=4,cost='38/3',ratio='19/30',budget=4,threshold_admitted=False))

thick=[]
for n in [1,2,4,8,16]:
    for m in range(1,65):
        precision=2*n+m+8; u=5**m; s=5**n
        x,modulus=hensel(u,precision)
        fp=(5*x**4-40*x**3+105*x*x-100*x+24)%modulus
        rho=(-2*u*pow(fp*(x-1)*(x-2)%modulus,-1,modulus))%modulus
        wr=(8*u*pow(pow(fp,3,modulus),-1,modulus))%modulus
        ratio=(-fp*fp*pow(4*(x-1)*(x-2)%modulus,-1,modulus))%modulus
        assert rho==wr*ratio%modulus and ratio%5==(-72)%5
        assert valuation(rho)==valuation(wr)==m
        mm=s*rho%modulus; ee=s*s*wr%modulus
        assert valuation(mm)==n+m and valuation(ee)==2*n+m
        thick.append(dict(thickness=n,contact=m,precision=precision,mm_order=n+m,ee_order=2*n+m,primitive_order=m,ratio_unit_mod5=int(ratio%5),twister_two_cartier_numerical=(2%n==0),incidence_status='raw_principal_part_only'))

v=S.symbols('v'); t=0
# Iteration in the v-adic topology solves t=v²(1-3t+2t²).
for _ in range(8): t=S.series(v*v*(1-3*t+2*t*t),v,0,16).removeO()
f=S.series((1-t)/(1-2*t),v,0,14).removeO()
assert S.expand(f).coeff(v,1)==0 and S.expand(f).coeff(v,2)==1
assert all(S.expand(f).coeff(v,j)==0 for j in range(1,14,2))

OUT.mkdir(parents=True,exist_ok=True)
result=dict(seed=20261011,scope='Two exact algebra/local tests; not complete relative-Jacobian incidence or global arithmetic stress',ramification=ramification,thick_node=thick,elliptic_series=str(f),summary=dict(rational_maps=len(ramification),ramification_threshold_admissions=0,thick_node_rows=len(thick),order_failures=0,complete_geometric_incidence_rows=0))
(OUT/'results.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result['summary'],indent=2)); print('elliptic expansion:',f)
