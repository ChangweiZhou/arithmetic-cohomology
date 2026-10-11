#!/usr/bin/env python3
"""Independent standard-library rational group-law replay of the shipped MW streams.
No PARI rank computation and no large integer factorization are performed.
"""
from fractions import Fraction as F
from math import gcd,isqrt,log
from pathlib import Path
import json
import argparse
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--source',type=Path,default=Path(__file__).resolve().parent/'claude_input'/'stress_mw_twist_20261011')
parser.add_argument('--output',type=Path,required=True)
args=parser.parse_args()
SRC=args.source
OUT=args.output
def sqrt_rat(z):
 assert z>=0;a,b=isqrt(z.numerator),isqrt(z.denominator)
 assert a*a==z.numerator and b*b==z.denominator
 return F(a,b)
def val(n,p):
 z=0
 while n and n%p==0:n//=p;z+=1
 return z
def vrat(x,p):return val(abs(x.numerator),p)-val(x.denominator,p)
def strip(n,ps):
 for p in ps:
  while n and n%p==0:n//=p
 return n

def get_model(c,a0):
 qa,qb,qc,qd,qe=432*c,4*432*c*a0,6*432*c*a0*a0,4*432*c*a0**3,432*c*a0**4-c
 ss=sqrt_rat(qe)
 aa1=qd/ss;aa2=qc-qd*qd/(4*ss*ss);aa3=2*ss*qb;aa4=-4*ss*ss*qa;aa6=aa2*aa4
 coeff=(aa1,aa2,aa3,aa4,aa6)
 def fw(x,y):return ((2*ss*(y+ss)+qd*x)/x**2,(4*ss*ss*(y+ss)+2*ss*(qd*x+qc*x*x)-qd*qd*x*x/(2*ss))/x**3)
 def bw(X,Y):
  x=(2*ss*(X+qc)-qd*qd/(2*ss))/Y
  return x+a0,-ss+x*(X*x-qd)/(2*ss)
 return coeff,fw(-2*a0,ss),bw

def on(P,a):
 if P is None:return True
 x,y=P;a1,a2,a3,a4,a6=a
 return y*y+a1*x*y+a3*y==x**3+a2*x*x+a4*x+a6

def add(P,Q,a):
 if P is None:return Q
 if Q is None:return P
 x,y=P;X,Y=Q;a1,a2,a3,a4,a6=a
 if x==X and y+Y+a1*x+a3==0:return None
 if P==Q:
  den=2*y+a1*x+a3
  ll=(3*x*x+2*a2*x+a4-a1*y)/den
 else:ll=(Y-y)/(X-x)
 nu=y-ll*x
 xx=ll*ll+a1*ll-a2-x-X
 yy=-(ll+a1)*xx-nu-a3
 R=(xx,yy);assert on(R,a)
 return R

def bdisc(a):
 a1,a2,a3,a4,a6=a
 b2=a1*a1+4*a2;b4=a1*a3+2*a4;b6=a3*a3+4*a6
 b8=a1*a1*a6+4*a2*a6-a1*a3*a4+a2*a3*a3-a4*a4
 return -b2*b2*b8-8*b4**3-27*b6*b6+9*b2*b4*b6

rows=[]
for c,a0,NMAX in [(26,F(1,2),16),(11,F(1,4),12),(23,F(131,275),9)]:
 model,Q,bw=get_model(c,a0);assert on(Q,model);disc=bdisc(model)
 shipped=json.loads((SRC/('stream2_c'+str(c)+'.json')).read_text())
 P=None;stream=[];torsion_cert=None
 bad=[2,3]+([13] if c==26 else [c])
 for n in range(1,NMAX+1):
  P=add(P,Q,model)
  assert P is not None
  if torsion_cert is None:
   for p in [5,7,11,13,17,19,23,29,31,37,41,43,47,53]:
    if all(vrat(x,p)>=0 for x in model) and vrat(disc,p)==0 and vrat(P[0],p)<0:
     assert vrat(P[0],p)%2==0 and 2*vrat(P[1],p)==3*vrat(P[0],p)
     torsion_cert={'n':n,'prime':p,'x_valuation':vrat(P[0],p),'y_valuation':vrat(P[1],p),'discriminant_valuation':vrat(disc,p),'point':list(map(str,P)),'reason':'nonzero point in torsion-free formal group of good integral model over unramified Qp, p>=5'}
     break
  if n<2:continue
  aa,yy=bw(*P);assert yy*yy==c*(432*aa**4-1)
  u,v=abs(aa.numerator),aa.denominator;PP=432*u**4-v**4
  assert PP>0 and PP%c==0
  ww=isqrt(PP//c);assert ww*ww*c==PP
  wv=strip(ww,bad);J=log(u);Sup=(2/3)*log(wv)
  arc=log(v**4)-log(PP)
  source=shipped[n-2]
  assert len(str(u))==source['digits_U']
  assert round(J,2)==source['J']
  # Every false-S_exact row should reproduce the actual unconditional upper bound.
  if not source['S_exact']:
   assert round(Sup,2)==source['S']
   assert round(2.25*Sup/J,4)==source['rho3_twisted']
  arch_coded=-log(abs(432*float(aa)**4-1)) if abs(aa)<10 else 0
  assert round(arch_coded,2)==source['cusp_proximity']
  z={'n':n,'a':str(aa),'quartic_y':str(yy),'digits_u':len(str(u)),'log_u':J,'h_rational':log(max(u,v)),'S_upper_tame_away_c':Sup,'source_S_exact':source['S_exact'],'source_S':source['S'],'exact_P_equals_c_w_squared':True,'true_raw_arch_proximity':arc,'source_arch_proximity':source['cusp_proximity'],'arch_was_artificially_zeroed':abs(aa)>=10,'upper_rho_using_log_u':2.25*Sup/J}
  if n<=2:z['w']=str(ww);z['P']=str(PP)
  stream.append(z)
 rows.append({'c':c,'initial_a':str(a0),'model_coefficients':list(map(str,model)),'Q':list(map(str,Q)),'discriminant':str(disc),'non_torsion_certificate':torsion_cert,'rows':stream})
 print('REPLAYED',c,'rows',len(stream),'non_torsion',torsion_cert['n'] if torsion_cert else None,flush=True)
# Exact minimal tame indices for the chosen sigma quadratic twist.
ks=[]
for k in range(6):
 e0=6//gcd(6,k)
 et=6//gcd(6,(k+3)%6)
 ee=et*2//gcd(et,2)
 ks.append({'k_mod6':k,'original_e':e0,'sigma_twisted_e':ee,'original_cost':str(F(e0-1,e0)),'sigma_twisted_cost':str(F(ee-1,ee))})
 assert ee>=e0
result={'kind':'exact_rational_stream_replay_not_rank_or_metric_certification','streams':rows,'sigma_cusp_inertia_table':ks,'all_rows':sum(len(r['rows']) for r in rows),'source_error_notes':['false S_exact rows carry only unconditional S upper bounds','raw log arch expression is overwritten by zero whenever abs(a)>=10','shipped rank script computes analytic ranks on c11,c23,c26, not certified algebraic rank intervals']}
OUT.write_text(json.dumps(result,indent=2)+'\n')
print('JSON',OUT,flush=True)
