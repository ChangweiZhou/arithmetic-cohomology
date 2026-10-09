#!/usr/bin/env python3
"""Symbolic and exact integer stress-test for rational covers, with no curve-model claims."""
import sympy as S
from math import log,prod
u=S.symbols('u')

def polys(d):
 k=d//2
 U=sum(S.binomial(d,2*j)*S.Rational(1,2)**j*u**(d-2*j) for j in range(d//2+1))
 V=sum(S.binomial(d,2*j+1)*S.Rational(1,2)**j*u**(d-2*j-1) for j in range((d-1)//2+1))
 A=S.expand(2**k*U); B=S.expand(2**k*V)
 assert S.Poly(A,u).domain == S.ZZ and S.Poly(B,u).domain == S.ZZ
 assert S.expand(B**2-2*A**2 + (1 if d%2 else 2)*(2*u*u-1)**d)==0
 return A,B

def radical_ge5(x):
 fs=S.factorint(abs(int(x)))
 return prod(int(p) for p in fs if p>=5)

print('d u A B gcd(A,B) h(phi)/log(u) R_ge5/log(u) weighted_thickness_ge5/log(u)')
for d in [1,2,3,4]:
 A,B=polys(d)
 for m in [5,29,169]:
  aa=int(A.subs(u,m)); bb=int(B.subs(u,m))
  import math
  gcd=math.gcd(aa,bb)
  vals=[bb*bb-2*aa*aa,bb*bb-aa*aa,3*bb*bb-2*aa*aa,bb*bb+2*aa*aa]
  weights=[6,1,4,2]
  R=sum(w*log(radical_ge5(x)) for w,x in zip(weights,vals))
  D=sum(w*sum(e*log(int(p)) for p,e in S.factorint(abs(x)).items() if p>=5) for w,x in zip(weights,vals))
  h=log(max(abs(aa),abs(bb))/gcd)
  print(f'{d} {m} {aa} {bb} {gcd} {h/log(m):.5f} {R/log(m):.5f} {D/log(m):.5f}')
print('ALL ARITHMETIC PULLBACK CHECKS PASSED')
