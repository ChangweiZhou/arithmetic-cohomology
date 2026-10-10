#!/usr/bin/env python3
"""Exact symbolic checks for extremal rational base-changes.
No arithmetic surface/cohomology claim is certified here.
"""
import sympy as S
u=S.symbols('u'); alpha2=S.Rational(1,2)
# Rational coefficients of (u +/- sqrt(1/2))^d
def UV(d):
 U=S.Poly(sum(S.binomial(d,2*j)*alpha2**j*u**(d-2*j) for j in range(d//2+1)),u)
 V=S.Poly(sum(S.binomial(d,2*j+1)*alpha2**j*u**(d-2*j-1) for j in range((d-1)//2+1)),u)
 return U.as_expr(),V.as_expr()

print('d degU degV deg(g1) repeated_roots_g1 squarefree_roots_other max_weighted_distinct resultantUV')
for d in range(1,9):
 U,V=UV(d)
 assert S.simplify(U**2-alpha2*V**2-(u*u-alpha2)**d)==0
 g=[S.expand(V**2-2*U**2),S.expand(V**2-U**2),S.expand(3*V**2-2*U**2),S.expand(V**2+2*U**2)]
 assert S.simplify(g[0]+2*(u*u-alpha2)**d)==0
 assert S.degree(g[0],u)==2*d
 # distinct complex roots counted via squarefree-part degrees
 nroots=[S.degree(gx,u)-S.degree(S.gcd(S.Poly(gx,u), S.Poly(S.diff(gx,u),u)).as_expr(),u) for gx in g]
 assert nroots==[2,2*d,2*d,2*d],(d,nroots)
 assert S.resultant(U,V,u)!=0
 # cross-factors are coprime
 assert all(S.gcd(S.Poly(g[i],u),S.Poly(g[j],u)).degree()==0 for i in range(4) for j in range(i+1,4))
 weighted=sum(v*w for v,w in zip(nroots,[6,1,4,2]))
 assert weighted==14*d+12
 print(d,S.degree(U,u),S.degree(V,u),S.degree(g[0],u),nroots[0],nroots[1:],weighted,S.resultant(U,V,u))

# Pell congruence statements
s,t=S.symbols('s t',integer=True)
print('pell_at_s5:', 2*5*5-1, 'pell t=',7)
# quadratic s-projection from negative Pell conic
m=S.symbols('m')
sp=(m*m-2*m+2)/(m*m-2)
tp=(-m*m+4*m-2)/(m*m-2)
assert S.factor(tp**2-2*sp**2+1)==0
print('Pell conic rational map s(m)=',sp,'; t(m)=',tp)
# ramification of that double cover
phi=S.factor((u*u+S.Rational(1,2))/(2*u))
assert S.factor(S.diff(phi,u))==(2*u*u-1)/(4*u*u)
print('extremal degree-two map:',phi,'; derivative:',S.factor(S.diff(phi,u)))
print('CHECKS PASSED')
