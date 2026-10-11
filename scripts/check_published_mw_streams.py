#!/usr/bin/env python3
"""Replay published elliptic streams with exact rational arithmetic; never overwrite input data."""
from fractions import Fraction as F
from pathlib import Path
import json, math
ROOT=Path(__file__).resolve().parents[1]
SRC=ROOT/'docs/Parshin/sources/stress_mw_twist_20261011'
OUT=ROOT/'docs/Parshin/sources/mw_twist_20261011'
def sqrtq(q):
 n,d=math.isqrt(q.numerator),math.isqrt(q.denominator)
 assert n*n==q.numerator and d*d==q.denominator
 return F(n,d)
def replay(c,a0):
 A=c*432
 qa,qb,qc,qd,qe=A,4*A*a0,6*A*a0*a0,4*A*a0**3,A*a0**4-c
 s=sqrtq(qe)
 a1,a2,a3,a4=qd/s,qc-qd**2/(4*s*s),2*s*qb,-4*s*s*qa
 a6=a2*a4
 def on(P):
  if P is None: return True
  x,y=P
  return y*y+a1*x*y+a3*y==x**3+a2*x*x+a4*x+a6
 def add(P,Q):
  if P is None: return Q
  if Q is None: return P
  x,y=P; z,w=Q
  if x==z and y+w+a1*x+a3==0: return None
  if P==Q:
   lam=(3*x*x+2*a2*x+a4-a1*y)/(2*y+a1*x+a3)
  else: lam=(w-y)/(z-x)
  nu=y-lam*x
  xx=lam*lam+a1*lam-a2-x-z
  R=(xx,-(lam+a1)*xx-nu-a3)
  assert on(R)
  return R
 x,y=-2*a0,s
 Q=((2*s*(y+s)+qd*x)/x**2,(4*s*s*(y+s)+2*s*(qd*x+qc*x*x)-qd*qd*x*x/(2*s))/x**3)
 assert on(Q)
 rows=json.loads((SRC/f'stream2_c{c}.json').read_text())
 R=None; results=[]
 for n in range(1,max(r['n'] for r in rows)+1):
  R=add(R,Q)
  if n==1: continue
  published=next(r for r in rows if r['n']==n)
  U,W=R
  x=(2*s*(U+qc)-qd*qd/(2*s))/W
  y=-s+x*(U*x-qd)/(2*s)
  a=x+a0
  assert c*(432*a**4-1)==y*y
  u,v=abs(a.numerator),a.denominator
  P=432*u**4-v**4
  assert P%c==0
  w=math.isqrt(P//c)
  assert 432*u**4-v**4==c*w*w and math.gcd(u,v)==1
  assert len(str(u))==published['digits_U']
  assert round(math.log(u),2)==published['J']
  if not published['S_exact']:
   stripped=w
   for p in (2,3,13 if c==26 else c):
    while stripped%p==0: stripped//=p
   assert round(2/3*math.log(stripped),2)==published['S'], (c,n,round(2/3*math.log(stripped),2),published['S'])
  results.append(dict(c=c,n=n,u=str(u),v=str(v),w=str(w),published_S_exact=published['S_exact'],full_ledger_complete=False,stress_admitted=False))
 return results
rows=[]
for c,a in [(26,F(1,2)),(11,F(1,4)),(23,F(131,275))]:
 r=replay(c,a);rows.extend(r);print(c,len(r),'exact rows reproduced')
OUT.mkdir(parents=True,exist_ok=True)
(OUT/'published_exact_streams.json').write_text(json.dumps(dict(rows=rows,scope='Exact points and published digit/height/cost-upper columns; published factorizations and ranks not certified'),indent=2)+'\n')
lines=['import Mathlib.Tactic','set_option autoImplicit false','set_option maxRecDepth 10000','set_option maxHeartbeats 0','namespace ArithCoh.Parshin.MWTwist']
names=[]
for r in rows:
 u,v,w,c=r['u'],r['v'],r['w'],r['c'];name=f'published_c{c}_n{r["n"]}'
 names.append(name)
 lines += [f'theorem {name} :',f'    432*({u}:ℤ)^4-({v}:ℤ)^4={c}*({w}:ℤ)^2 ∧',f'    Nat.Coprime {u} {v} ∧ 0<({u}:ℕ) ∧ 0<({v}:ℕ) ∧ 0<({w}:ℕ) := by decide']
lines+=['end ArithCoh.Parshin.MWTwist']+['#print axioms ArithCoh.Parshin.MWTwist.'+n for n in names]
(ROOT/'RequestProject/Parshin/MWTwist/PublishedCertificates.lean').write_text('\n'.join(lines)+'\n')
print('Generated',len(rows),'published kernel certificates')
