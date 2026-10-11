#!/usr/bin/env python3
"""Bounded exact norm-seed search and complete-support concrete Q fallback.
No stable/metric certification is implied by the algebraic records.
"""
from fractions import Fraction
from math import gcd,isqrt,log,prod
from pathlib import Path
import argparse,json,time
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--output', type=Path, required=True, help='JSON output path')
OUT=parser.parse_args().output

def N(C,D):return C**6+45*C**4*D*D+135*C*C*D**4+27*D**6
def T(C,D):return C*D*(C*C+D*D)*(C*C+9*D*D)
def fourth(n):
 if n<=0:return None
 u=isqrt(isqrt(n));return u if u**4==n else None
def away23(n):
 n=abs(n)
 for p in [2,3]:
  while n and n%p==0:n//=p
 return n

def interval(A,b,d,branch):
 # N(x,1)/T(x,1) derivative numerator is exactly (x²-3)^5.
 # It decreases on the first branch and when D grows on the reciprocal branch.
 r0=N(A,b);s0=T(A,b)//2;T0=2*s0
 def pair(i):return (i,d) if branch=='small' else (d,i)
 def above(i):
  C,D=pair(i);return 4*T0*N(C,D)>(4*r0-s0)*T(C,D)
 high=d if branch=='small' else d//3
 if not high or above(high):return []
 lo,hi=0,high
 while hi-lo>1:
  mid=(lo+hi)//2
  if above(mid):lo=mid
  else:hi=mid
 result=[];i=hi
 while i<=high:
  C,D=pair(i);tt=T(C,D);nn=N(C,D)
  if 4*T0*nn<(4*r0-4*s0)*tt:break
  result.append((C,D));i+=1
 return result

def trial_factor(n):
 f={};p=2
 while p*p<=n:
  while n%p==0:f[p]=f.get(p,0)+1;n//=p
  p=3 if p==2 else p+2
 if n>1:f[n]=f.get(n,0)+1
 return f

def source_search(A,b,max_height=12000,budget=4096):
 r0=N(A,b);s0=T(A,b)//2;T0=2*s0;gg=gcd(r0,s0);r,s=r0//gg,s0//gg
 stats={'A':A,'b':b,'r':r,'s':s,'T0':T0,'pairs_inspected':0,'fourth_U_hits':0,'fourth_V_hits':0,'seeds':[],'losses':{},'complete_in_box':False}
 for d in range(1,max_height+1):
  for branch in ('small','large'):
   for C,D in interval(A,b,d,branch):
    if stats['pairs_inspected']>=budget:
     stats['last_height']=d;stats['status']='allocation_budget_exhausted';return stats
    stats['pairs_inspected']+=1
    tt=T(C,D)
    if tt%T0:continue
    U=fourth(tt//T0)
    if U is None:continue
    stats['fourth_U_hits']+=1
    numerator=r0*U**4-N(C,D)
    if numerator<=0 or numerator%s0:continue
    V=fourth(numerator//s0)
    if V is None:continue
    stats['fourth_V_hits']+=1
    assert 6*T(C,D)==6*T(A,b)*U**4
    assert N(C,D)==r0*U**4-s0*V**4
    B=r*r-432*s*s;P=(s*V**4-r*U**4)**2-432*s*s*U**8
    failed=[]
    if gcd(U,V)!=1:failed.append('gcd_U_V')
    if away23(gcd(U*V,s*B))!=1:failed.append('lost_primitive_contact')
    if away23(gcd(B,P))!=1:failed.append('support_B_P_intersection')
    if gcd(U,6*T0)!=1:failed.append('U_chunk_gate')
    # Infer the four allocation supports; every moving prime must occupy one channel.
    chunks=[1,1,1,1]
    fact=trial_factor(U)
    vals=[C,D,C*C+D*D,C*C+9*D*D]
    for p,e in fact.items():
     ids=[i for i,n in enumerate(vals) if n%p==0]
     if len(ids)!=1:failed.append('nonunique_chunk')
     else:chunks[ids[0]]*=p**e
    if any(x<=1 for x in chunks):failed.append('four_nontrivial_chunks')
    row={'C':C,'D':D,'U':U,'V':V,'chunks':chunks,'failed_gates':failed}
    stats['seeds'].append(row)
    for why in set(failed):stats['losses'][why]=stats['losses'].get(why,0)+1
 stats['last_height']=max_height;stats['status']='finite_height_box_finished';stats['complete_in_box']=True;return stats

PRIME_CERTS={2:{'prime':2,'base_case':True}}
def prove_prime(n):
 if n in PRIME_CERTS:return PRIME_CERTS[n]
 ff=trial_factor(n-1)
 assert prod(q**e for q,e in ff.items())==n-1
 for q in ff:prove_prime(q)
 for a in range(2,10000):
  if pow(a,n-1,n)==1 and all(gcd(pow(a,(n-1)//q,n)-1,n)==1 for q in ff):
   z={'prime':n,'witness':a,'minus_one_factors':ff}
   PRIME_CERTS[n]=z;return z
 raise AssertionError('No Lucas witness within finite budget')
def cert(n,f):
 assert prod(p**e for p,e in f.items())==n
 for p in f:prove_prime(p)
 return f

def fallback():
 A,b,U,V=1,9,7,6;r0=N(A,b);s0=T(A,b)//2;gg=gcd(r0,s0);r,s=r0//gg,s0//gg
 u,v=U*U,V*V;B=r*r-432*s*s;P=(s*v*v-r*u*u)**2-432*s*s*u**4
 coefficients={'X4':-s*u*u,'X3Z':8*s*u*u,'X2Z2':s*v*v-r*u*u,'XY2Z':-2*s*v*v,'XZ3':16*s*u*u,'Y4':s*v*v,'Z4':4*s*u*u}
 assert gcd(*coefficients.values())==1
 expected={'u':{7:2},'v':{2:2,3:2},'s':{3:2,5:1,41:1,73:1},'B':{2:4,11:12},'P':{2:4,947:1,155209:1,120389309267:1}}
 factors={k:cert(n,expected[k]) for k,n in [('u',u),('v',v),('s',s),('B',B),('P',P)]}
 support={k:{p for p in f if p>=5} for k,f in factors.items()}
 assert all(not support[x]&support[y] for i,x in enumerate(support) for y in list(support)[i+1:])
 assert Fraction(1,10)<=Fraction(A,b)<=Fraction(1,9)
 assert 1<=Fraction(u,v)<=2
 H=2*log(7)+sum(e*log(p)/2 for p,e in factors['s'].items() if p>=5)
 D0=sum(e*log(p) for p,e in factors['s'].items() if p>=5)
 D1=sum(e*log(p)/3 for p,e in factors['B'].items() if p>=5)+sum(e*log(p)/6 for p,e in factors['P'].items() if p>=5)
 diff=sum((1-gcd(2,e)/2)*log(p) for p,e in factors['s'].items() if p>=5)+sum((1-gcd(6,e)/6)*log(p) for p,e in factors['P'].items() if p>=5)+sum((1-gcd(6,e)/6)*log(p) for p,e in factors['B'].items() if p>=5)
 assert H>0
 return {'status':'actual_smooth_Q_curve_partial_arithmetic_ledger','A':A,'b':b,'U':U,'V':V,'r':r,'s':s,'a':str(Fraction(u,v)),'c':str(Fraction(r,s)),'B':B,'P':P,'primitive_quartic':coefficients,'factors':factors,'prime_certification':'recursive Lucas primality certificates: complete n-1 factorization, integer witnesses and gcd conditions','discriminant_nonzero':True,'discriminant_factor_formula':'-2^34*s^15*v^18*u^28*B^4*P^2','tame_H':H,'tame_D0':D0,'tame_D1':D1,'forced_tame_different':diff,'tame_field_generators':'Q(zeta6, cube_root(2), sixth_root(P/16), sqrt(14965))','tame_field_degree':72,'whole_tame_field_different_upper':diff+(8/3)*log(2)+(5/2)*log(3),'tame_field_wild_upper_increment':(8/3)*log(2)+(5/2)*log(3),'predicted_cost_numerator_beta3':2*D0+2.25*diff,'raw_cost_over_tame_H':(2*D0+2.25*diff)/H,'stress_admitted':False,'pending':['explicit wild 2,3 stable model','whole semistabilizing field including wild different','actual metric/normalization constants','intrinsic height bound']}

start=time.monotonic();sources=[]
for A in range(1,25):
 for b in range(9*A,10*A+1):
  if gcd(A,b)==1:sources.append((A,b))
  if len(sources)>=128:break
 if len(sources)>=128:break
rows=[]
for i,(A,b) in enumerate(sources):
 row=source_search(A,b);rows.append(row)
 if (i+1)%16==0:print('sources',i+1,'pairs',sum(r['pairs_inspected'] for r in rows),'U_hits',sum(r['fourth_U_hits'] for r in rows),'V_hits',sum(r['fourth_V_hits'] for r in rows),flush=True)
result={'kind':'executed_exact_bounded_search_not_stress_campaign','search_seconds':time.monotonic()-start,'sources':len(rows),'source_limit':128,'height_box':12000,'candidate_pair_budget_per_source':4096,'search_coverage':'exact compact real profile; two reciprocal C/D branches; other regions are outside declared compact a box','rows':rows,'passing_four_chunk_norm_seeds':[dict(A=r['A'],b=r['b'],**z) for r in rows for z in r['seeds'] if not z['failed_gates']],'fallback':fallback(),'prime_certificates':PRIME_CERTS}
OUT.write_text(json.dumps(result,indent=2)+'\n')
print('FINAL',json.dumps({k:result[k] for k in ['search_seconds','sources','passing_four_chunk_norm_seeds']}),flush=True)
print('FALLBACK',json.dumps(result['fallback']),flush=True)
