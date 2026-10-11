#!/usr/bin/env python3
"""Exact reconstructed c=26 stream. No rank upper bound or full ledger claimed."""
from fractions import Fraction as F
from math import gcd,isqrt,log
from pathlib import Path
import json,sys
sys.set_int_max_str_digits(100000)
ROOT=Path(__file__).resolve().parents[1]
C=26; EC_A=-432*C*C; Q=(F(2808),F(146016))
def on_curve(P):
 x,y=P
 return y*y==x*x*x+EC_A*x

def add(P,R):
 x,y=P;X,Y=R
 assert on_curve(P) and on_curve(R)
 assert (P==R and y!=0) or (P!=R and x!=X)
 m=(3*x*x+EC_A)/(2*y) if P==R else (Y-y)/(X-x)
 z=m*m-x-X; out=z,m*(x-z)-y
 assert on_curve(out)
 return out

def sqrt_fraction(q):
 assert q>0
 n,d=isqrt(q.numerator),isqrt(q.denominator)
 assert n*n==q.numerator and d*d==q.denominator
 return F(n,d)

assert on_curve(Q)
Q2=add(Q,Q);Q3=add(Q2,Q)
assert Q3[0]==F(34597368,64009) and Q3[0].denominator>1
P=Q;rows=[]
for i in range(40):
 n=2*i+1;x,y=P;a=sqrt_fraction(x/F(432*C)); Y=y/(432*C*C*a)
 assert C*Y*Y==432*a**4-1
 u,v=a.numerator,a.denominator; w=Y*v*v
 assert w.denominator==1
 w=abs(w.numerator); cusp=432*u**4-v**4
 assert cusp==C*w*w and gcd(u,v)==1
 support_overlap=gcd(cusp,v)
 for fixed_prime in (2,3):
  while support_overlap%fixed_prime==0: support_overlap//=fixed_prime
 assert support_overlap==1
 h=log(max(u,v)); bound=(2/3)*log(w)
 row=dict(odd_multiple=n,u=str(u),v=str(v),w=str(w),height_log=h,
          cusp_cost_upper_excluding_fixed_c_primes=bound,
          rho3_tame_upper_excluding_fixed_errors=(9/4)*bound/h,
          planned_twisted_leading_ratio='3',planned_untwisted_leading_ratio='33/8',
          archimedean_a=float(a),numerator_digits=len(str(u)),
          full_ledger_complete=False,stress_admitted=False)
 rows.append(row)
 P=add(P,Q2)
record=dict(c=C,elliptic_A=EC_A,point_Q=[str(q) for q in Q],point_2Q=[str(q) for q in Q2],
 point_3Q=[str(q) for q in Q3],nonintegral_3Q=True,rows=rows,
 scope='Exact rational curve parameters and factorization-free tame upper bounds only. Lutz-Nagell implies positive rank at paper level. No PARI rank=1 certificate, fixed wild neighborhood, metric or full field-discriminant certificate.',
 infinite_stream_lean_proved=False,unconditional_rho_equals_3_proved=False,
 beta_less_than_1_refutation_certified=False)
out=ROOT/'docs/Parshin/sources/mw_twist_20261011/reconstructed_stream.json'
out.write_text(json.dumps(record,indent=2)+'\n')
print('Exact c=26 odd multiples:',len(rows),'max numerator digits:',max(r['numerator_digits'] for r in rows))
print('3Q x =',Q3[0],'; nonintegral witness: true')
print('First tame rho upper:',rows[0]['rho3_tame_upper_excluding_fixed_errors'])
print('Last tame rho upper:',rows[-1]['rho3_tame_upper_excluding_fixed_errors'])
print('Complete arithmetic ledgers: 0; admitted stress rows: 0')
