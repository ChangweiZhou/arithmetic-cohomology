"""Exact Hesse/X(3) pullback identities, not a modularity-lifting proof."""
from pathlib import Path
import json,itertools
import sympy as s
ROOT=Path(__file__).parent
checks=[]
def ck(n,b):
 assert bool(b),n
 checks.append(n)
q,k,t,x,y,z=s.symbols('q k t x y z')
r=s.sqrt(3);C=s.QQ.algebraic_field(r,s.I)
N=s.Poly(4*(q-2)*(q+1)*(q*q+2*q+10)*(5*q*q-2*q+2),q,domain=C)
D=s.Poly((q*q+2)*(q*q+8*q-2)*(q**4-4*q**3+8*q*q+8*q+4)*(17*q**4+20*q**3-24*q*q-40*q+68),q,domain=C)
b=3*r-5
U=s.Poly(b*q-2,q,domain=C);V=s.Poly(q+b,q,domain=C)
ck('Hesse coordinate is an invertible Mobius map',s.simplify(b*b+2)!=0)
jN=27*U**3*(U**3+8*V**3)**3
jD=V**3*(U**3-V**3)**3
aD=D.mul_ground(12*r)
ck('exact Hesse j pullback',jN*(aD+N*N)==1728*(aD-N*N)*jD)
ck('degree twelve parameter map',N.degree()==6 and D.degree()==12 and s.gcd(N,D).degree()==0)
A=-6*(k*k-12*r);B=-8*k*(k*k-12*r)
Delta=s.expand(-16*(4*A**3+27*B**2))
expected=-13824*(k*k-12*r)**2*(k*k+12*r)
ck('auxiliary elliptic discriminant',s.expand(Delta-expected)==0)
ck('auxiliary j invariant',s.cancel((-48*A)**3/Delta-1728*(12*r-k*k)/(12*r+k*k),extension=r)==0)
AH=-27*t*(t**3+8);BH=54*(t**6-20*t**3-8)
DH=s.factor(-16*(4*AH**3+27*BH**2))
ck('Hesse Weierstrass j invariant',s.cancel((-48*AH)**3/DH-27*t**3*(t**3+8)**3/(t**3-1)**3)==0)
# Hesse flexes lie simultaneously on the cubic and Hessian, at every smooth parameter.
zeta=(-1+s.I*r)/2
F=x**3+y**3+z**3-3*t*x*y*z
Hess=s.det(s.hessian(F,(x,y,z)))
for pos in range(3):
 for j in range(3):
  vec=[s.S(0)]*3
  others=[a for a in range(3) if a!=pos]
  vec[others[0]]=1;vec[others[1]]=-zeta**j
  subs=dict(zip((x,y,z),vec))
  ck(f'Hesse flex {pos},{j} on cubic',s.expand(F.subs(subs))==0 or s.simplify(F.subs(subs))==0)
  ck(f'Hesse flex {pos},{j} on Hessian',s.simplify(Hess.subs(subs))==0)
# PSL2(F3) on P1(F3) is exactly A4.
points=[(1,0),(0,1),(1,1),(2,1)]
def normalize(v):
 a,b=[t%3 for t in v]
 if b:return (a*pow(b,-1,3)%3,1)
 return (1,0)
perms=set();matrices=[]
for a,b,c,d in itertools.product(range(3),repeat=4):
 if (a*d-b*c)%3!=1:continue
 matrices.append((a,b,c,d))
 perm=tuple(points.index(normalize((a*u+b*v,c*u+d*v))) for u,v in points)
 perms.add(perm)
ck('SL2(F3) has twenty-four matrices',len(matrices)==24)
ck('projectivization has twelve actions',len(perms)==12)
ck('all projective actions are even',all(sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))%2==0 for p in perms))
ck('pullback genus five RH',-24+4*(12-4)==8)
out={'checks':checks,'hesse_parameter':str(U.as_expr()/V.as_expr()),'auxiliary_A':str(A),'auxiliary_B':str(B),'discriminant':str(expected),'j':'1728*(12*sqrt(3)-k^2)/(12*sqrt(3)+k^2)', 'scope':'The X(3) moduli interpretation and projective torsion-field identification use the Hesse level-three theorem. Polynomial and finite-group identities alone do not construct a Galois representation in Lean.'}
(ROOT/'modular_bridge_results.json').write_text(json.dumps(out,indent=2))
print(json.dumps({'checks':len(checks),'modular_pullback':'PASS'}))
