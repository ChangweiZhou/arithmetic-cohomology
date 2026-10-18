#!/usr/bin/env python3
"""Pure-integer outward intervals for the 36 even theta constants.
The finite theta sum has 17^3 terms. The infinite tail is bounded separately.
No floating-point computation, mpmath, NumPy, or external interval library is used.
"""
from fractions import Fraction as F
from itertools import product
from math import factorial
from collections import Counter
from pathlib import Path
import json
BITS=128; SCALE=1<<BITS

def ceildiv(a,b):return -((-a)//b)
def Q(x):
 x=F(x);return (x.numerator*SCALE//x.denominator,ceildiv(x.numerator*SCALE,x.denominator))
def add(x,y):return (x[0]+y[0],x[1]+y[1])
def neg(x):return (-x[1],-x[0])
def sub(x,y):return add(x,neg(y))
def mul(x,y):
 a=[u*v for u in x for v in y];return min(a)//SCALE,ceildiv(max(a),SCALE)
def scale(x,n):return (x[0]*n,x[1]*n) if n>=0 else (x[1]*n,x[0]*n)
def divint(x,n):assert n>0;return x[0]//n,ceildiv(x[1],n)
def power(x,n):
 r=Q(1)
 while n:
  if n&1:r=mul(r,x)
  x=mul(x,x);n//=2
 return r

def arctan_bounds(q,n=100):
 a=sum(((-1)**j*F(1,(2*j+1)*q**(2*j+1)) for j in range(n)),F(0))
 b=a+(-1)**n*F(1,(2*n+1)*q**(2*n+1))
 return min(a,b),max(a,b)
a,b=arctan_bounds(5);c,d=arctan_bounds(239)
plo=16*a-4*d;phi=16*b-4*c
assert 3<plo<phi<4
PI=(Q(plo)[0],Q(phi)[1])

def widen(x,r):
 q=Q(r)[1];return x[0]-q,x[1]+q

def expminus_small(x):
 # 0 <= x <= 1/8. Taylor remainder bounded by 2(1/8)^61/61!.
 assert 0<=x[0] and x[1]<=Q(F(1,8))[1]
 total=Q(1);term=Q(1)
 for n in range(1,61):
  term=divint(mul(term,neg(x)),n);total=add(total,term)
 return widen(total,F(2,8**61*factorial(61)))

q=expminus_small(divint(PI,32))

def sincos(t):
 # Taylor polynomials through degrees 121 and 120, |t|<8.
 xx=neg(mul(t,t));ct=Q(1);st=t;C=ct;S=st
 for j in range(1,61):
  ct=divint(mul(ct,xx),(2*j-1)*(2*j));C=add(C,ct)
  st=divint(mul(st,xx),(2*j)*(2*j+1));S=add(S,st)
 return (widen(S,F(8**122,factorial(122))),widen(C,F(8**121,factorial(121))))
trig=[sincos(divint(scale(PI,j),32))for j in range(64)]

# Omega = X/8 + i Y/8, verified by check_kzero.py from the polarized lattice.
X=[[4,5,6],[5,8,6],[6,6,12]]
Y=[[2,1,2],[1,2,2],[2,2,4]]
period=json.loads(Path(__file__).with_name('period_certificate.json').read_text())
assert period['real_times_8']==X and period['imag_times_8']==Y
assert period['positive_lower_minors']==[3,5,3]
def quadratic(z,A):return sum(z[i]*A[i][j]*z[j]for i in range(3)for j in range(3))
coeff={};maxpow=0
for a in product(range(2),repeat=3):
 bs=[b for b in product(range(2),repeat=3)if sum(a[i]*b[i]for i in range(3))%2==0]
 cs={b:Counter()for b in bs}
 for n in product(range(-8,9),repeat=3):
  z=[2*n[i]+a[i]for i in range(3)];e=quadratic(z,Y);r=quadratic(z,X)%64
  assert e>=0
  maxpow=max(maxpow,e)
  for b in bs:
   sign=1 if (sum(n[i]*b[i]for i in range(3))+sum(a[i]*b[i]for i in range(3))//2)%2==0 else -1
   cs[b][(e,r)]+=sign
 for b,c in cs.items():coeff[(a,b)]=c
powers={n:power(q,n)for n in {e for c in coeff.values()for e,r in c}}

# Y(Im Omega) >= I/16; exact positive leading minors of 16ImOmega-I.
Z=[[3,2,4],[2,3,4],[4,4,7]]
assert Z[0][0]==3 and Z[0][0]*Z[1][1]-Z[0][1]**2==5
assert 3*(21-16)-2*(14-16)+4*(8-12)==3
# Absolute tail <= 3*6^2*2*exp(-pi*(8.5)^2/16)/(1-exp(-pi*18/16)).
# exp(27/8)>16, exp(867/64)>230400 imply this is <1/1000.
assert sum((F(27,8)**j/F(factorial(j))for j in range(4)),F(0))>16
assert sum((F(867,64)**j/F(factorial(j))for j in range(31)),F(0))>230400
rows=[]
for (a,b),cs in sorted(coeff.items()):
 re=Q(0);im=Q(0)
 for (e,r),multiplicity in sorted(cs.items()):
  if not multiplicity:continue
  sn,co=trig[r]
  re=add(re,scale(mul(powers[e],co),multiplicity))
  im=add(im,scale(mul(powers[e],sn),multiplicity))
 assert all(type(t) is int for t in (*re,*im)), 'noninteger endpoint'
 def lower_abs(x):return max(x[0],-x[1],0)
 axis='real' if lower_abs(re)>=lower_abs(im)else 'imag'
 lo=max(lower_abs(re),lower_abs(im))
 assert 20*lo>11*SCALE # selected component of partial sum > 11/20
 assert F(11,20)-F(1,1000)>F(1,2)
 rows.append({'a':a,'b':b,'real_interval':list(map(str,re)),'imag_interval':list(map(str,im)),
              'selected_axis':axis,'lower_component_numerator':str(lo)})
assert len(rows)==36
out={'scope':'Exact integer outward intervals and analytic tail; not a Lean proof or Arakelov score.',
     'interval_bits':BITS,'scale':str(SCALE),'cube_radius':8,'terms_per_characteristic':17**3,
     'tail_upper':'1/1000','partial_component_lower':'11/20','all_full_theta_moduli_lower':'1/2',
     'period_real_times_8':X,'period_imag_times_8':Y,
     'pi_interval':list(map(str,PI)),'q_interval':list(map(str,q)),'rows':rows}
Path(__file__).with_name('theta_certificate.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({k:v for k,v in out.items()if k!='rows'},indent=2))
