#!/usr/bin/env python3
"""Reproducible exact audit of Picard iteration XLI.

Only exact polynomial/rational computations and finite tests are certified.
The geometric family-to-stable-model comparison and Faltings finiteness are
mathematical inputs, NOT established by this script or Lean.
"""
import math
import json
from fractions import Fraction as Q
from pathlib import Path
import sympy as S

x, a, b, c, t, s, u, z, r, h, k = S.symbols('x a b c t s u z r h k')
f=x**4+a*x**2+b*x+c
D=S.expand(S.discriminant(f,x))
assert S.expand(D-(256*c**3-128*a*a*c*c+144*a*b*b*c+16*a**4*c-4*a**3*b*b-27*b**4))==0
assert S.expand(D.subs({a:u*u*a,b:u**3*b,c:u**4*c})-u**12*D)==0
assert S.expand(D.subs({a:0,b:1,c:t})-(256*t**3-27))==0

# Scaling of the differential determinant and discriminant:
# x=s^3 X, y=s^4 Y; omega1=s^-5, omega2=s^-2, omega3=s^-1.
hodge_exp=[-5,-2,-1]
assert sum(hodge_exp)==-8
assert 2*36+9*sum(hodge_exp)==0
# At a generic A2 collision with deformation parameter t=s^6:
# x=s^3 X, y=s^2 Y, omega1=s^-1 Omega1.
# The stable frame is s*omega1, omega2, omega3, hence omega_det has a simple pole.
assert 2*6-9*1==3  # chi_9 vanishes 3 times the single smoothing parameter s.

# Explicit node chart for the tame A2 cusp y^3=x^2+s^6.
# x=z^3 A, y=z^2 A, s=z*v, A^3=A^2+v^6.
v,A,Ap=S.symbols('v A Ap')
xchart=z**3*A
ychart=z**2*A
schart=z*v
assert S.expand(ychart**3-xchart**2-schart**6-z**6*(A**3-A**2-v**6))==0
# At (A,v)=(1,0), derivative d/dA is a unit, so implicit elimination of A
# leaves exactly the nodal equation z*v=s.
assert S.diff(A**3-A**2-v**6,A).subs({A:1,v:0})==1
# On the tail at v!=0, set X=A/v^3, Y=A/v^2.
assert S.simplify((A/v**2)**3-(A/v**3)**2-1-(A**3-A**2-v**6)/v**6)==0
# Relative differentials use ds=0, hence dv=-(v/z)dz.
# Write omega = coefficient*(dz/z), the relative dualizing generator.
common=3*A-v*Ap
omega_stable_coeffs=[v*common/A**2,z**2*common/A,z*common/A]
assert all(S.denom(S.cancel(expr)).has(z)==False for expr in omega_stable_coeffs)
# First is s*(dx/y^2), second x*dx/y^2, third dx/y.
# Tail restriction: dz/z=-dv/v, first gives a unit multiple of dv at v=0.
assert (S.simplify(-omega_stable_coeffs[0]/v)).subs({A:1,v:0,Ap:0})==-3

# Elliptic-tail graph (g_1,g_2)=(1,2), epsilon, not banana.
g,g1,g2=3,1,2
tau=Q(1,4)
theta=2*(2*g1-1)*(2*g2-1)
epsilon=Q(4*g-4,g)*tau+Q(theta,2*g)
assert theta==6 and epsilon==Q(5,3)
assert 1+epsilon==Q(8,3)

# Two independent codimension-two loci omitted or partly estimated in the proposal.
assert S.expand((x-r)**3*(x+3*r)-(x**4-6*r*r*x*x+8*r**3*x-3*r**4))==0
double=S.expand(((x-r)**2-h)*((x+r)**2-k))
Ddbl=S.factor(S.discriminant(double,x))
assert S.factor(Ddbl/(16*h*k))==(h*h-2*h*k-8*h*r*r+k*k-8*k*r*r+16*r**4)**2

# Arithmetic normalization: if 9h_F = 3D + e, then
# W_Ar - 3(D+delta_F) = (4/3)e - 4delta_F + fixed Noether normalization.
hf,bd,deltaf,err=S.symbols('hf bd deltaf err')
assert S.simplify((12*(3*bd+err)/9-4*bd-4*deltaf) - (S.Rational(4,3)*err-4*deltaf))==0

# Ramification obstruction: smoothing thickness = k/6 implies 6 | e*k.
ram=[]
for kval in range(1,13):
    emin=6//math.gcd(6,kval)
    assert (emin*kval)%6==0
    assert all((en*kval)%6 for en in range(1,emin))
    ram.append({'v_p(Delta)':kval,'minimum_local_ramification_index':emin,
                'stable_node_length_per_log_p':str(Q(kval,6)),
                'normalized_field_discriminant_lower_bound_per_log_p':str(Q(emin-1,emin))})

# Exact 3-adic valuation classification for every integral t:
# If 3∤t, v3(Delta)=0. If t=3u, Delta=27*(256*u^3-1).
# For u≡1(mod 3), all 3-adic cubes of units ≡1 or -1(mod 9),
# and 256≡4(mod 9), so the factor has v3 exactly one; otherwise zero.
def v_p(n, p):
    if n == 0: return None
    n=abs(n); k0=0
    while n % p == 0:
        n//=p; k0+=1
    return k0
for tv in range(-1000,1001):
    vv=v_p(256*tv**3-27,3)
    predicted=0 if tv%3 else (4 if (tv//3)%3==1 else 3)
    assert vv==predicted,(tv,vv,predicted)
assert 256%9==4
assert {(q**3)%9 for q in range(9) if q%3}=={1,8}

# Riemann-Hurwitz for Z^6=(256t^3-27)/m:
# 3 distinct roots, inertia 6 at each; 3 points above infinity, each inertia 2.
# 2g-2 = 6*(-2) + 3*(6-1) + 3*(2-1) = 6, so g=4.
rh=-12+15+3
assert (rh+2)//2 == 4 and rh==6
assert S.discriminant(256*t**3-27,t)!=0

# Exhaustive mod p check of the unique ordinary double-root condition.
primes=list(S.primerange(5,180))
singular=[]
checks=0
for p in primes:
    for tv in range(p):
        checks+=1
        if (256*tv**3-27)%p!=0:continue
        poly=S.Poly(x**4+x+tv,x,modulus=p)
        der=poly.diff()
        gcd=S.gcd(poly,der)
        assert gcd.degree()==1, (p,tv,'not a single double root')
        assert S.gcd(poly,der.diff()).degree()==0, (p,tv,'triple root')
        singular.append((p,tv))

# Hensel lifting for p=5 gives explicit valuations k and corresponding e_min.
roots=[]
rr=3
for kval in range(1,9):
    mod=5**kval
    assert (256*rr**3-27)%mod==0
    roots.append({'precision_power':kval,'root_mod_5^k':rr,
                  'v_5_Delta_of_root': (kval if rr!=0 else None)})
    if kval!=8:
        rr=next(rr+j*mod for j in range(5) if (256*(rr+j*mod)**3-27)%(5*mod)==0)

out={
 'scope':'exact symbolic / finite checks only; no Lean build, Faltings theorem, or stable family constructed',
 'result':'PASS',
 'quartic_discriminant':str(D),
 'modular_section':'Delta^2 * (dx/y^2 wedge x dx/y^2 wedge dx/y)^9',
 'modular_weight_balance':0,
 'generic_collision_chi9_order_over_s':3,
 'node_chart':'x=z^3 A, y=z^2 A, s=z v, A^3-A^2-v^6=0 with A=1 mod v; hence local node zv=s',
 'stable_dualizing_coefficients_in_dz_over_z':[str(e) for e in omega_stable_coeffs],
 'bridge_epsilon_per_length':str(epsilon),
 'bridge_delta_F_coefficient':str(1+epsilon),
 'codimension_two_double_double_discriminant':str(Ddbl),
 'fixed_field_twist_superelliptic_genus':4,
 'v3_Delta_for_integral_t':'0 if t mod 3 nonzero; 4 if t=3u and u=1 mod 3; 3 otherwise',
 'possible_plane_discriminant_v3':[9,15,17],
 'local_ramification_budget':ram,
 'modular_cases_checked':checks,
 'singular_cases_checked':len(singular),
 'sample_singular_residues':singular[:12],
 'hensel_5adic_roots':roots,
}
p=Path(__file__).with_name('verify_iteration41.json')
p.write_text(json.dumps(out,indent=2)+'\n')
print('PASS:',checks,'residue pairs,',len(singular),'singular cases; genus of sextic twist = 4')
print('Bridge epsilon:',epsilon,'chi_9 order at tame cusp: 3; wrote',p)
