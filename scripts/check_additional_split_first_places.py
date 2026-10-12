#!/usr/bin/env python3
"""Hensel and smooth weighted-model certificates at thirteen additional places.
The stable-model geometry and canonical lattice interpretation are external.
"""
import sys,json,re,ast
from pathlib import Path
from fractions import Fraction
import sympy as s

from check_split_first_ramification import hyperelliptic_reduction_certificate
from exact_tower_field import Tower
from run_genus3_split_first import U,V,branch_quartic
root=Path(__file__).resolve().parents[1]
data=json.loads((root/'docs/Parshin/sources/split_first_20261012/global_field.json').read_text())
coeffs={m:[[[Fraction(c) for c in row] for row in plane] for plane in cs] for m,cs in data['quartic_coefficients'].items()}
sig=[[[Fraction(c) for c in row] for row in plane] for plane in data['sigma_coefficients']]
def evalcs(cs,z,q,i,cast,mod):return sum(cast(c.numerator*pow(c.denominator,-1,mod))*i**a*q**b*z**d for a,aa in enumerate(cs) for b,bb in enumerate(aa) for d,c in enumerate(bb))
out=[];checks=[]
def check(label,condition):
 if not condition:raise AssertionError(label)
 checks.append(label)
for typ,pp,arr in re.findall(r'^(LABEL(?:_F2)?) (\d+) (.*)$',(root/'docs/Parshin/sources/split_first_milestone_20261012/odd-labels.log').read_text(),re.M):
 p=int(pp);label=ast.literal_eval(arr);mod=p*p
 if typ=='LABEL_F2':
  field=Tower('i',[1,0,1],s.GF(p));lift=Tower('i',[1,0,1],s.GF(mod))
  z=lift(label[0])+lift(label[1])*lift.generator;q=lift(label[2])+lift(label[3])*lift.generator;i=lift.generator
 else:field=s.GF(p);lift=s.GF(mod);z,q,i=map(lift,label)
 k=lift(V*pow(U,-1,mod)); P=lambda z:z**3+k*k*z*z+144*z+16*k*k
 z-=P(z)/(3*z*z+2*k*k*z+144)
 q-=branch_quartic(q,z)/(4*(z+16)*q**3+24*(z-4)*q*q-96*q+16*(z+4))
 if typ!='LABEL_F2':i-=(i*i+1)/(2*i)
 sigma=evalcs(sig,z,q,i,lift,mod)
 res=[int(c) for c in sigma.coefficients] if hasattr(sigma,'serialize') else [int(sigma)]
 check(f'valuation one at {p} {label}',any(int(c)%mod for c in res) and all(int(c)%p==0 for c in res))
 check(f'exact Hensel field relations at {p} {label}',P(z)==0 and branch_quartic(q,z)==0 and i*i+1==0)
 coeff={m:evalcs(cs,z,q,i,lift,mod) for m,cs in coeffs.items()}
 stable=hyperelliptic_reduction_certificate(coeff,p,field)
 check(f'source good at {p} {label}',U%p and V%p and (432*U**4-V**4)%p)
 check(f'smooth hyperelliptic model at {p} {label}',stable['smooth_hyperelliptic_stable_reduction'])
 out.append({'p':p,'residue_degree':2 if typ=='LABEL_F2' else 1,'labels':label,'sigma_lift_mod_p2':res,'sigma_valuation':1,'source_good':True,'stable_model':stable})
 print('additional hyperelliptic place',p,label,flush=True)
output=root/'docs/Parshin/sources/split_first_milestone_20261012/additional_hyperelliptic.json'
output.write_text(json.dumps({'places':out,'checks_passed':len(checks),'checks':checks,'scope':'Same independent p2 Hensel/conic/branch checks as previous seven places; geometric stable-model interpretation remains external.'},indent=2)+'\n')
