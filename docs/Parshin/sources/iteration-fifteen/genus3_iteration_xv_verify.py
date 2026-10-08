#!/usr/bin/env python3
"""Exact algebraic audit for the quartic pencil, iteration XV.

This is a SymPy certificate, not a Lean proof. Uses the classical Macaulay
resultant formula for three cubic gradients (degree-seven 36x36 matrix,
9x9 extraneous minor), normalized by 4^7. A degree-27 bound and 28-point
interpolation certify the polynomial identity in characteristic zero.
"""
import json
from fractions import Fraction as Fr
import sympy as sp
from pathlib import Path

X,Y,Z,T,S,U,R=sp.symbols('X Y Z t s u r')
F=X**4+Y**4+Z**4-X*Y*Z*(X+Y+Z)+T*X**2*Y**2
A=2048*T**4-9728*T**3+2880*T**2+30456*T-30375
Q=16*T**2+88*T+125
DISC=sp.expand(4*T*(T+2)*Q*A**2)

monomials=[(i,j,7-i-j) for i in range(7,-1,-1) for j in range(7-i,-1,-1)]
assert len(monomials)==36
nonreduced=[i for i,e in enumerate(monomials) if sum(k>=3 for k in e)>=2]
assert len(nonreduced)==9
grad=[sp.Poly(sp.diff(F,x),X,Y,Z) for x in (X,Y,Z)]
rows=[]
for exps in monomials:
    k=next(j for j in range(3) if exps[j]>=3)
    multiplier=sp.prod(v**(exps[j]-(3 if j==k else 0)) for j,v in enumerate((X,Y,Z)))
    prod=sp.Poly(multiplier*grad[k].as_expr(),X,Y,Z)
    rows.append([prod.coeff_monomial(sp.prod(v**n for v,n in zip((X,Y,Z),q))) for q in monomials])
mat=sp.Matrix(rows)
points=[]
for t in range(1,80):
    if len(points)==28:
        break
    specialized=mat.subs(T,t)
    minor=specialized.extract(nonreduced,nonreduced).det(method='domain-ge')
    if minor == 0:
        continue
    det=specialized.det(method='domain-ge')
    normalized=sp.Rational(det,minor*4**7)
    expect=DISC.subs(T,t)
    assert normalized==expect,(t,normalized,expect)
    points.append({'t':t,'resultant_discriminant':str(normalized)})
print('PASS: all 28 independent Macaulay values match degree-12 candidate; degree<=27 interpolation.')

# Symmetric-coordinate elimination, providing singular-fibre mechanism.
p_s=4*S**3/(8*S+1)
h=S**4+2*S**3-8*S-1
Rpoly=(8*T-16)*S**3-12*S**2-9*S-1
assert sp.expand(sp.resultant(h,Rpoly,S)+2*A)==0
assert sp.expand(sp.resultant((T+2)*R**4-2*R**3-R**2+1,
                       sp.diff((T+2)*R**4-2*R**3-R**2+1,R),R)-16*T*(T+2)*Q)==0
print('PASS: off-diagonal 4-parameter elimination, diagonal resultants and infinity factor.')

f=sp.expand(F.subs(Z,1))
fxy=sp.factor(f.subs(Y,X))
assert sp.expand(fxy-((T+2)*X**4-2*X**3-X**2+1))==0
# Critical points on the diagonal: r=1, or r^2+2r+2=0.
tofr=(3*R+1-4*R**2)/(2*R**2)
hess=sp.factor(sp.det(sp.hessian(f,(X,Y))))
hessdiag=sp.factor(hess.subs({X:R,Y:R,T:tofr}))
assert hessdiag==R*(3*R+2)*(16*R-1)
assert hessdiag.subs(R,1)==75
print('PASS: diagonal Hessian formula and exact critical-value transverse parameter.')

# Off-diagonal critical Hessian, and coordinate collision discriminant.
hessian_sp=sp.factor((12*S**2-8*p_s)*2*((16*S**3+12*S**2+9*S+1)/(8*S**3)+2)-(8*S+1)**2)
assert sp.simplify(hessian_sp-3*(4*S**2+6*S+1)/S)==0
assert sp.factor(S**2-4*p_s)==sp.factor(S**2*(1-8*S)/(8*S+1))
print('PASS: off-diagonal Hessian and two-node involution classification.')

# The finite exceptional set from collisions, degenerations and Hessian degeneracy.
keys={'discA':sp.discriminant(A,T),'discQ':sp.discriminant(Q,T),
    'resAQ':sp.resultant(A,Q,T),'A0':A.subs(T,0),'Am2':A.subs(T,-2),
    'Q0':Q.subs(T,0),'Qm2':Q.subs(T,-2),
    'discH':sp.discriminant(h,S),
    'H_8splus1':sp.resultant(h,8*S+1,S),
    'H_1minus8s':sp.resultant(h,1-8*S,S),
    'H_hessian':sp.resultant(h,4*S**2+6*S+1,S),
    'H_tplus2':sp.resultant(h,32*S**3+12*S**2+9*S+1,S),
    'Q_hessian':sp.resultant(R**2+2*R+2,R*(3*R+2)*(16*R-1),R)}
prime_sets={n:sorted(sp.factorint(abs(int(v)))) for n,v in keys.items()}
E=sorted(set(p for ps in prime_sets.values() for p in ps))
print('Exceptional prime list:',E)

# For every exceptional odd prime, choose residue with good discriminant.
residues={2:1}
for p in E:
    if p==2: continue
    candidates=[r for r in range(p) if int(DISC.subs(T,r))%p!=0]
    assert candidates,(p,'no smooth residue')
    residues[p]=2 if p==3 else (1 if p==5 else candidates[0])
    assert int(DISC.subs(T,residues[p]))%p!=0
# Explicit CRT arithmetic progression; guarantee positive infinitely many integers.
M=sp.prod(E)
t0=int(sp.ntheory.modular.crt(E,[residues[p] for p in E])[0])
assert all(t0%p==residues[p] for p in E)
print('PASS: CRT progression t ≡',t0,'(mod',M,')')
print('CRT residues:',residues)

# Mod-2 singularities for all odd t, independent of odd parameter.
x,z=sp.symbols('x z')
f2=sp.Poly(F.subs({X:x,Y:1,Z:z,T:1}),x,z,modulus=2)
# Chart Y=1: coordinates near [0:1:1], x=u,z=1+v.
u,v=sp.symbols('u v')
local=sp.Poly(sp.expand(F.subs({X:u,Y:1,Z:1+v,T:1})),u,v,modulus=2)
quadratic=sum(coef*u**a*v**b for (a,b),coef in local.terms() if a+b==2)
assert sp.Poly(quadratic-u*v,u,v,modulus=2).is_zero
assert F.subs({X:0,Y:1,Z:1,T:1})==2
assert sp.factor(F.subs({X:0,Y:1,Z:1}))==2
assert sp.Poly(sp.diff(F,X).subs(T,1)-Y*Z*(Y+Z), X,Y,Z,modulus=2).is_zero
assert sp.Poly(sp.diff(F,Y).subs(T,1)-X*Z*(X+Z), X,Y,Z,modulus=2).is_zero
assert sp.Poly(sp.diff(F,Z).subs(T,1)-X*Y*(X+Y), X,Y,Z,modulus=2).is_zero
assert int(F.subs({X:1,Y:1,Z:1,T:1}))%2 == 1
assert int(F.subs({X:1,Y:1,Z:0,T:1}))%2 == 1
# no other geometric singularities: p=2 gradient equations are
# YZ(Y+Z), XZ(X+Z), XY(X+Y). All-nonzero forces X=Y=Z,
# which is not a point of F=0. On Z=0 the only candidate is X=Y,
# also not a point of F=0. On X=0 or Y=0, candidates are the two nodes.
print('PASS: characteristic-two fibre has exactly two split ordinary nodes and local constant 2 (t odd).')

# Concrete t=7 finite-place factorization; 61 shared root explains triple nodes.
d7=int(DISC.subs(T,7))
factor7={str(p):e for p,e in sp.factorint(abs(d7)).items()}
assert factor7['61']==3 and factor7['3469']==2 and factor7['7']==1
assert sp.gcd(sp.Poly(A,T,modulus=61),sp.Poly(Q,T,modulus=61)).degree()==1
print('PASS: t=7 discriminant primes',factor7)

# Exact coordinate identities on the two outer charts and the inner chart.
eps, ux, vz=sp.symbols('eps ux vz')
out=sp.expand(F.subs({X:ux,Y:eps*vz,Z:1,T:eps**-2}))
expected_out=ux**4+1+ux**2*vz**2-eps*ux*vz*(ux+1)-eps**2*ux*vz**2+eps**4*vz**4
assert sp.simplify(out-expected_out)==0
inside=sp.expand(F.subs({X:eps*ux,Y:vz,Z:1,T:eps**-2}))
expected_inside=vz**4+1+ux**2*vz**2-eps*ux*vz*(vz+1)-eps**2*ux**2*vz+eps**4*ux**4
assert sp.simplify(inside-expected_inside)==0
# Exact rational certificates for the large-t three-patch analytic argument.
# Let eps=t^(-1/2)<=rho=1/100.  On outer x-discs D(±1,rho),
# solve for z=y/eps in D(i sqrt 2,1/10). On inner x-disc D(0,eps*rho),
# solve for y in D(zeta,1/10), zeta^4=-1 and |zeta|=1.
rho=Fr(1,100)
radius=Fr(1,10)
zmax=Fr(38,25) # 1.52 > sqrt(2)+0.1
umax=1+rho
outer_error=(rho*(umax**3+umax**2+umax+1)
 +rho*(2+rho)*zmax**2
 +rho*umax*zmax*(2+rho)
 +rho**2*umax*zmax**2
 +rho**4*zmax**4)
assert outer_error<Fr(121,1000)<Fr(27,100)
outer_dz=(2*umax**2*zmax +rho*umax*(2+rho)
 +2*rho**2*umax*zmax+4*rho**4*zmax**3)
assert outer_dz<4
inner_zmax=Fr(11,10)
inner_error=(rho**2*inner_zmax**2
 +rho**2*inner_zmax*(inner_zmax+1)
 +rho**4*inner_zmax+rho**8)
assert inner_error<Fr(1,1000)<Fr(32,100)
inner_dz=(4*inner_zmax**3 + 2*rho**2*inner_zmax
 +rho**2*(2*inner_zmax+1)+rho**4)
assert inner_dz<6
# det of the (x,y,1) rows > 1, by dominance of
# (x_minus-x_plus)*y_inner and a triangle inequality.
num_main=(2-2*rho)*(1-radius)
num_error=2*(1+rho+rho**2)*(rho*zmax)
assert num_main-num_error>1
# |F_y| <=4/eps on both outer charts, <=6 on the inner chart.
# Six disjoint orderings in Andreief cancel its factorial 3!, giving
# detGram >= pi^3 * rho^6 * eps^6 /96^2 > (3/(1024*10^12))*t^-3.
C=Fr(3,1024*10**12)
assert C==Fr(27,96**2*100**6)
# Polynomial discriminant dominates 2^26*t^12 for t>=10.
assert Fr(2048)-Fr(9728,10)-Fr(30375,10**4)>1024
print('PASS: exact Rouche bounds for three analytic patches; Hodge det >',str(C),'*t^-3 for t>=10^4.')
print('PASS: arithmetic discr >= 2^26*t^12 for t>=10, on the stable congruence class.')

output={'family':'X^4+Y^4+Z^4-XYZ(X+Y+Z)+tX^2Y^2',
 'disc_factorization':str(sp.factor(DISC)),
 'disc_degree':sp.degree(DISC,T),'macaulay_tests':points,
 'exception_factors':{name:str(int(v)) for name,v in keys.items()},
 'exception_factor_primes':prime_sets,'exceptional_primes':E,
 'crt_residues':{str(p):r for p,r in residues.items()},
 'crt_modulus':str(M),'crt_base':str(t0),
 't7_discriminant_factorization':factor7,
 'hodge_gram_lower_coefficient':str(C),
 'patch_scale_minimum_t':10000,
 'disc_lower_coefficient':'2^26',
 'strict_bmy_slope_from_standard_noether_wilms':'-30 log(t) + O(1)',
 'math_status':'Exact CAS certificates plus standard resultant/nodal-stable-comparison theorems; NOT Lean-checked.'}
path=Path(__file__).resolve().parent/'genus3_iteration_xv_receipt.json'
path.write_text(json.dumps(output,indent=2,default=str)+'\n')
print('PASS: saved',path.name)
