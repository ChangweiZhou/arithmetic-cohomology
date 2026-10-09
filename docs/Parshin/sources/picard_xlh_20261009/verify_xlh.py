#!/usr/bin/env python3
"""Exact algebraic audit for Picard XL-H Petri-index mechanism.

Scope: identities, component Laurent coefficients, dimension counts, Fitting
ideals, sample valuation ledgers. Does NOT construct the proper stable curve,
relative dualizing sheaf, global divided sections, or Lean proof.
"""
import json
from pathlib import Path
from fractions import Fraction
from itertools import combinations
from math import gcd
import sympy as S

z,q,u,v,s,alpha,beta,t=S.symbols('z q u v s alpha beta t')
H=z**2+alpha*z+beta
C=(1-q**2)*H
M=S.expand(z*S.diff(C,z)-q*S.diff(C,q))
E=S.expand(C+2*M)
assert S.expand(E-((1+3*q**2)*H+2*z*(1-q**2)*S.diff(H,z)))==0
assert C.subs({z:0,q:0})==beta
assert E.subs({z:0,q:0})==beta

# Coefficients of theta_i in the generator eta=du/u=-dv/v of omega.
A=[3*C*v/E,3*u**2/(C*E),3*u/E]
# Six new sections, coefficients in eta^2; multiplication by s cancels exactly.
B=[S.cancel(A[0]**2),S.cancel(A[1]**2),S.cancel(A[1]*A[2]),
   S.cancel(A[2]**2),9*u/E**2,9*C/E**2]
assert S.cancel(A[0]*A[1]-s*B[4]).subs(s,u*v).cancel()==0
assert S.cancel(A[0]*A[2]-s*B[5]).subs(s,u*v).cancel()==0

# On main v=0, eta^2=(du/u)^2; multiply coefficients by u^-2.
main=[S.cancel(b.subs(v,0)/u**2) for b in B]
# On tail u=0, eta^2=(dv/v)^2; multiply coefficients by v^-2.
tail=[S.cancel(b.subs(u,0)/v**2) for b in B]
assert main[0]==0
assert all(a==0 for a in tail[1:5])

# Laurent leading constants at node in branch coordinates; C,E -> beta.
# On main, the five classes B1,B2,B3,B4,B5 have orders 2,1,0,-1,-2.
main_leading=[S.cancel(expr.subs({z:0,q:0})*u**(i-2)) for i,expr in enumerate(main[1:])]
assert [S.cancel(x) for x in main_leading]==[
    9/beta**4,9/beta**3,9/beta**2,9/beta**2,9/beta]
# Tail: B0 regular, B5 double pole; the leading double coefficient agrees.
assert S.cancel(tail[0].subs({z:0,q:0}))==9
assert S.cancel(tail[5].subs({z:0,q:0})*v**2)==9/beta
assert S.cancel(main[5].subs({z:0,q:0})*u**2)==9/beta

# h^0 for genus2 M with degrees K_M^2=4, +P=5, +2P=6; for elliptic tail E.
genus2=[3,4,5]
elliptic=[1,1,2]
assert genus2[2]+elliptic[2]-1==6
assert genus2[0]+elliptic[0]==4

# The Petri matrix in the ordered bases [theta_1^2, theta_2^2,
# theta_2 theta_3, theta_3^2,theta_1 theta_2,theta_1 theta_3]
# and [B0,B1,B2,B3,B4,B5].
P=S.diag(1,1,1,1,s,s)
assert S.factor(P.det())==s**2
fitting={}
for size in (4,5,6):
  minors=[]
  for rows in combinations(range(6),size):
    for cols in combinations(range(6),size):
      f=S.factor(P.extract(rows,cols).det())
      if f!=0:minors.append(f)
  assert minors
  g=minors[0]
  for f in minors[1:]:g=S.gcd(g,f)
  fitting[f'Fitt_{6-size}']=str(S.monic(g,s))
assert fitting=={'Fitt_2':'1','Fitt_1':'s','Fitt_0':'s**2'}

# de Jong Proposition 9.3: ord chi18' = 2 Ind + 2 delta; here Ind=2n,delta=n.
n=S.symbols('n',nonnegative=True,integer=True)
assert S.expand(2*(2*n)+2*n-6*n)==0
# Across base change index e, n=e*k/6 => ord chi18'/e = k.
e,k=S.symbols('e k',positive=True,integer=True)
assert S.cancel((6*(S.Rational(1,6)*e*k))/e-k)==0

samples=[]
for tt in (3,23,98,348,1598,7848):
   delta=abs(256*tt**3-27)
   kk=0
   while delta%5==0:delta//=5;kk+=1
   ee=6//gcd(6,kk)
   nn=ee*kk//6
   samples.append(dict(t=tt,k=kk,minimum_e=ee,thickness=nn,
                       Petri_index=2*nn,chi18_order=6*nn,
                       normalized_chi18_order=str(Fraction(6*nn,ee))))
assert [a['k'] for a in samples]==[1,2,3,4,5,6]
assert all(a['normalized_chi18_order']==str(a['k']) for a in samples)

# Numeric scalar identity: Noether and de Jong reduce E to Petri surplus.
h,W,D,deltaF,arch,Ind=S.symbols('h W D deltaF arch Ind')
# 18 h=2 Ind+2D-arch; W=12h-D-deltaF+const
const=S.symbols('const')
Wexpr=12*((2*Ind+2*D-arch)/18)-D-deltaF+const
Eexpr=S.factor(Wexpr-3*(D+deltaF))
assert S.expand(Eexpr - (S.Rational(4,3)*(Ind-2*D)-S.Rational(2,3)*arch-4*deltaF+const))==0

receipt={
 'status':'PASS',
 'scope':'symbolic node-product certificates, component Laurent orders, Petri Fitting ideals, de Jong/Noether algebra; geometric gluing remains external',
 'C_at_node':'beta','E_at_node':'beta',
 'ordered_bicanonical_generators':['theta1^2','theta2^2','theta2*theta3','theta3^2','theta1*theta2/s','theta1*theta3/s'],
 'Petri_matrix':'diag(1,1,1,1,s,s)',
 'main_laurent_orders':{'theta2^2':2,'theta2*theta3':1,'theta3^2':0,'theta1*theta2/s':-1,'theta1*theta3/s':-2},
 'tail_orders':{'theta1^2':0,'theta1*theta3/s':-2},
 'double_pole_matching':'9/beta',
 'Fitting_ideals':fitting,
 'Petri_cokernel':'(R/(s))^2 under global model/section hypotheses',
 'Horikawa_index':'2*v_R(s)',
 'chi18_order':'6*v_R(s)',
 'normalized_chi18_order':'v_p(256*t^3-27)',
 'samples':samples,
 'generic_defect_formula':'4/3*(Ind-2*D)-2/3*arch-4*deltaF+const'
}
out=Path(__file__).with_name('verification_xlh.json')
out.write_text(json.dumps(receipt,indent=2,ensure_ascii=False)+'\n')
print('PASS: Petri XL-H exact algebraic certificate; 6 bicanonical forms and 3 Fitting ideals')
print('Fitting:',fitting)
for a in samples:print(a)
