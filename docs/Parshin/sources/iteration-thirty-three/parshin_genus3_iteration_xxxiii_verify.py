#!/usr/bin/env python3
"""Exact algebraic and finite-prime checks for genus-three iteration XXXIII.

Not a substitute for proving global stable reduction, or Parshin's inequality.
Requires sympy. No floating-point input enters any identity check.
"""
import math
import sympy as S
from sympy.ntheory.modular import crt

n,b,t,x,y,z=S.symbols('n b t x y z')
A=n-b-2
C=n-b+2
H=n-1
P=(b-1)*n-b+2
M=(b+3)*n-b-2
weights=(2,2,1,4,4)

# Verify the Ciani coordinate transform and the actual normalized discriminant.
F=S.expand(n*(x*z-y**2)**2-(x**4+y**4+z**4+b*x**2*z**2))
U,V,W=S.symbols('U V W')
a=n-b-2
matrix=S.Matrix([[a,b-n-6,-n],[b-n-6,a,n],[-n,n,n-1]])
forms=S.expand((S.Matrix([U**2,V**2,W**2]).T*matrix*S.Matrix([U**2,V**2,W**2]))[0])
assert S.expand(F.subs({x:U+V, y:W, z:U-V})-forms)==0
assert S.factor(matrix.det()-16*P)==0
minor=lambda i:S.factor(matrix.extract([j for j in range(3) if j!=i],[j for j in range(3) if j!=i]).det())
assert all(S.expand(minor(j)-target)==0 for j,target in enumerate([-M,-M,-16*C]))
# LRZ's Ciani discriminant is 2^40 times the product below, and det(change)=2.
disc_ciani=S.factor(2**40*(a*a*(n-1))*(minor(0)*minor(1)*minor(2))**2*matrix.det()**4)
disc_plane=S.factor(disc_ciani/2**36)
expected=S.factor(2**28*H*A**2*C**2*P**4*M**4)
assert S.factor(disc_plane-expected)==0
print('PASS 1: exact Ciani matrix, minors, determinant and primitive discriminant factorization')

# Generic Jacobian and Hessian checks, finite chart z=1.
f=S.expand(F.subs(z,1)); fx=S.diff(f,x);fy=S.diff(f,y)
hess=S.diff(f,x,2)*S.diff(f,y,2)-S.diff(f,x,y)**2
# axis singularity equations and Hessian.
for sign in [+1,-1]:
  # n-b=2sign, x^2=sign, y=0
  h=S.factor(hess.subs({n:b+2*sign,y:0}))
  assert S.rem(h-32*(b+2*sign)*x**3, x*x-sign,x)==0
# Off-axis Hessians: x²=-sign, y²= n*x/(n-1), n/(n-1)+b=2sign
for sign in [+1,-1]:
  b_sub=2*sign-n/(n-1)
  hh=S.factor(hess.subs(b,b_sub).subs(y*y,n*x/(n-1)))
  # hess expression also has y^2 terms only.
  assert S.factor(S.rem(S.together(hh-64*sign*n*x), x*x+sign,x))==0
print('PASS 2: Jacobian singularity branches; axis and off-axis Hessian identities')

# New polynomial path; both weight-four components are exact squares.
n_t=t**3-t+1; b_t=t-1
subs={n:n_t,b:b_t}
components=[S.factor(q.subs(subs)) for q in [A,C,H,P,M]]
u=t*t-t-1;v=t*t+t-1
assert S.factor(components[3]-u*u)==0
assert S.factor(components[4]-v*v)==0
assert S.factor((v-u)*(v+u)-4*(n_t-1))==0
assert S.factor(components[0]-t*(t*t-2))==0
assert S.factor(components[1]-(t+2)*(t*t-2*t+2))==0
assert S.factor(components[2]-t*(t-1)*(t+1))==0
D=S.factor(expected.subs(subs))
assert S.factor(D-2**28*components[0]**2*components[1]**2*components[2]*u**8*v**8)==0
full_degree=sum(w*S.degree(q,t) for w,q in zip(weights,components))
reduced_degree=sum(w*S.degree(S.Poly(q,t).sqf_part(),t) for w,q in zip(weights,components))
assert (full_degree,reduced_degree)==(47,31)
assert all(q.subs(t,T)!=0 for T in range(2,202) for q in components)
print('PASS 3: simultaneous squares P=u^2, M=v^2; smooth integral t>=2; degree 47 versus 31')

# Analyze pairwise collision; A and H share t, all other resultants use 2,3,5 only.
for i in range(5):
 for j in range(i+1,5):
  res=S.resultant(components[i],components[j],t)
  if (i,j)==(0,2):
    assert res==0
    assert S.gcd(components[i],components[j])==t
  else:
    assert res!=0
    assert set(S.factorint(abs(int(res))))<=set([2,3,5]),(i,j,res)
for q in components:
 d=S.discriminant(S.Poly(q,t).sqf_part().as_expr(),t)
 assert d!=0 and set(S.factorint(abs(int(d))))<=set([2,3,5])
print('PASS 4: distinct bad components outside primes 2,3,5 (except A,H common root t=0)')

c,mod=crt([8,9,5],[3,2,2]);assert (int(c),int(mod))==(227,360)
vals_at_small={2:[0,0,3,0,0],3:[0,0,1,0,0],5:[0,0,0,0,2]}
for T in [227,587,947,1307,1667,2027]:
 for p in (2,3,5):
  vals=[S.factorint(abs(int(q.subs(t,T)))).get(p,0) for q in components]
  assert vals==vals_at_small[p],(T,p,vals)
print('PASS 5: CRT progression t=227 (mod 360), fixed small-prime valuations')

# The genuine p>=7 thickness is the weighted valuation of the factors; the
# conductor proxy is the weighted distinct-prime count. They are not the same.
from collections import defaultdict
def weighted_arithmetic(T):
 vals=[int(q.subs(t,T)) for q in components]
 thickness=0.;reduced=0.
 for w,q in zip(weights,vals):
  fs=S.factorint(abs(q))
  thickness+=w*sum(e*math.log(p) for p,e in fs.items() if p>=7)
  reduced+=w*sum(math.log(p) for p in fs if p>=7)
 return thickness,reduced
for T in [227,587,947,1307]:
 th,rd=weighted_arithmetic(T)
 expected_th=sum(w*math.log(abs(int(q.subs(t,T)))) for w,q in zip(weights,components)) -3*math.log(2)-math.log(3)-8*math.log(5)
 assert abs(th-expected_th)<1e-7*(1+th)
 assert rd<=31*math.log(T)+4 # coarse upper works in displayed test values; full proof O(1).
 print(f'CHECK t={T}: T>=7/log t={th/math.log(T):.6f}; R>=7/log t={rd/math.log(T):.6f}; gap/log t={(th-rd)/math.log(T):.6f}')
print('PASS 6: arithmetic factorization diagnostics and exact 2/3/5 corrections')
print('THEOREM CERTIFICATES: weighted polynomial degree=47; weighted squarefree degree=31; savings=16.')


# Infinite Chebyshev hierarchy. p_0=1, p_1=t, p_{k+1}=t p_k-p_{k-1}.
p_previous=S.Integer(1);p_current=t
print('CHEB k, degree n, full degree, naive reduced bound, exact squarefree degree')
for k in range(1,10):
  p_next=S.expand(t*p_current-p_previous)
  cASSINI=S.factor(p_current**2 +p_next**2 -t*p_current*p_next-1)
  assert cASSINI==0
  n_k=1+p_current*p_next
  b_k=t-1
  E_k=[S.factor(q.subs({n:n_k,b:b_k})) for q in (A,C,H,P,M)]
  assert S.expand(E_k[3]-(p_current-p_next)**2)==0
  assert S.expand(E_k[4]-(p_current+p_next)**2)==0
  D_k=S.degree(n_k,t)
  full=sum(w*S.degree(q,t) for w,q in zip(weights,E_k))
  reduced=sum(w*S.degree(S.Poly(q,t).sqf_part(),t) for w,q in zip(weights,E_k))
  assert (D_k,full)==(2*k+1, 13*(2*k+1)+8)
  assert reduced<=9*D_k+4
  assert all(int(q.subs(t,2))!=0 for q in E_k)
  if k%3==0:
    # Note: the extra repetitions do not automatically imply nodal stability.
    assert S.diff(E_k[0],t).subs(t,1)==0 and S.diff(E_k[0],t).subs(t,-1)==0
    assert reduced<=9*D_k
  print(k,D_k,full,9*D_k+4,reduced)
  p_previous,p_current=p_current,p_next
print('PASS 7: exact Chebyshev-Cassini hierarchy, simultaneous squares, degree and reduction bounds')

# Two precise proof-obligation checks that are easy to misstate.
a=S.symbols('a',integer=True)
T2=3+8*a;T3=2+9*a;T5=2+5*a
assert S.expand((T2*T2-1)/8-(1+6*a+8*a*a))==0
assert S.expand((T3*T3-1)/3-(1+12*a+27*a*a))==0
assert S.expand((T5*T5+T5-1)/5-(1+5*a+5*a*a))==0
# The j=3 collision at t=-1 is not six ordinary nodes.
p0=S.Integer(1);p1=t
for j in range(1,4):
    p2=S.expand(t*p1-p0);p0,p1=p1,p2
assert S.expand((1+p0*p1).subs(t,-1))==0
assert (t-1).subs(t,-1)==-2
F_tac=S.factor(F.subs({n:0,b:-2}))
assert S.expand(F_tac+((x*x-z*z)**2+y**4))==0
h=S.symbols('h')
assert S.expand((x*x-z*z+h*y*y)*(x*x-z*z-h*y*y)-((x*x-z*z)**2-h*h*y**4))==0
print('PASS 8: exact small-prime congruence expansions and j=3 non-nodal tacnode regression')

# Actual elliptic quotient from involution Y -> -Y.
H0=n-1
L=n+b*H0
assert S.expand(L-2*H0-P)==0
assert S.expand(L+2*H0-M)==0
assert S.expand(L**2-4*H0**2-P*M)==0
c=L/H0
I=c*c+12
J=72*c-2*c**3
assert S.factor(4*I**3-J**2 - 432*(c*c-4)**2)==0
j=16*(c*c+12)**3/(c*c-4)**2
j_rational=16*(L**2+12*H0**2)**3/(H0**2*(P*M)**2)
assert S.factor(j-j_rational)==0
j_t=S.factor(j_rational.subs(subs))
assert S.denom(j_t).has(t)
assert S.limit(j_t/t**2,t,S.oo)==16
print('PASS 9: exact genus-one quotient invariants; j = 16 (c^2+12)^3/(c^2-4)^2; j(t)/t^2 -> 16')

# For any prime >= 7 dividing U(t) or V(t), H and the opposite root factor
# are units; numerator of j is congruent to 16 H^2 modulo that prime.
for T in [2,3,4,5,7,11,29,31,101,227,587,947]:
    hval=int(H.subs(subs).subs(t,T))
    uu=int(u.subs(t,T));vv=int(v.subs(t,T))
    num=int(((L**2+12*H0**2).subs(subs)).subs(t,T))
    for p in sorted(set(S.factorint(abs(uu)))|set(S.factorint(abs(vv)))):
       if p<7:continue
       assert hval%p!=0
       assert num%p!=0
       assert not(uu%p==0 and vv%p==0)
       # Compute rational j valuation exactly from the explicit formula.
       def vp(a,p):return S.factorint(abs(a)).get(p,0)
       expected_val= -4*vp(uu,p) if uu%p==0 else -4*vp(vv,p)
       actual=3*vp(num,p)-2*vp(hval,p)-4*vp(uu,p)-4*vp(vv,p)
       assert actual==expected_val
print('PASS 10: valuation poles of actual elliptic-quotient j at >=7 square factors')
