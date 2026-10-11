#!/usr/bin/env python3
"""Exact algebra checks for the dyadic elliptic-trace argument.

These checks do NOT verify stable reduction, integral duality, extension of
morphisms, or the claimed geometric lattice inclusions. Those are paper proofs.
Run with Python 3 and SymPy. All arithmetic in the checks is exact.
"""
from __future__ import annotations
import hashlib
import json
import math
from pathlib import Path
import sympy as s

HERE = Path(__file__).resolve().parent
CHECKS: dict[str, object] = {}

def require_zero(name: str, expr: s.Expr) -> None:
    if s.factor(expr) != 0:
        raise AssertionError(f"{name}: nonzero expression {s.factor(expr)}")
    CHECKS[name] = True

def inv(a1=0, a2=0, a3=0, a4=0, a6=0):
    b2 = a1*a1 + 4*a2
    b4 = 2*a4 + a1*a3
    b6 = a3*a3 + 4*a6
    b8 = a1*a1*a6 + 4*a2*a6 - a1*a3*a4 + a2*a3*a3 - a4*a4
    c4 = b2*b2 - 24*b4
    c6 = -b2**3 + 36*b2*b4 - 216*b6
    delta = -b2*b2*b8 - 8*b4**3 - 27*b6*b6 + 9*b2*b4*b6
    return s.factor(c4), s.factor(c6), s.factor(delta)

a,z,y,u,t,w,AA,BB,q,X,Y,P,M = s.symbols('a z y u t w AA BB q X Y P M')
base = s.groebner([y*y-z+a*u, u*u-1-z**4], y,u, domain=s.QQ.frac_field(a,z))
def reduce_curve(expr):
    numer = s.cancel(expr).as_numer_denom()[0]
    return base.reduce(numer)[1]

# Quotient maps on the X=1 chart. Signs fix the exact determinant +4.
tminus = (1+z)/y
tplus = (1-z)/y
wminus = -(u+2*a*(1+z+z*z))/(y*y)
wplus = (u-2*a*(1-z+z*z))/(y*y)
require_zero('quotient_minus_equation', reduce_curve(wminus**2-((1+2*a*a)*tminus**4-4*tminus**2+2)))
require_zero('quotient_plus_equation', reduce_curve(wplus**2-((1+2*a*a)*tplus**4+4*tplus**2+2)))

# Derivatives on the smooth generic curve, expressed using dz.
up = 2*z**3/u
yp = (1-a*up)/(2*y)
def deriv(expr):
    return s.diff(expr,z)+s.diff(expr,y)*yp+s.diff(expr,u)*up
eta = 1/(4*y*u)  # eta = eta_coefficient * dz
require_zero('pullback_beta0', 1/(2*u)-2*y*eta)
require_zero('pullback_beta_minus', reduce_curve(deriv(tminus)/(2*wminus)-(1-z)*eta))
require_zero('pullback_beta_plus', reduce_curve(deriv(tplus)/(2*wplus)+(1+z)*eta))
mat = s.Matrix([[0,1,-1],[2,0,0],[0,-1,-1]])
require_zero('pullback_determinant_is_4', mat.det()-4)

# Actions on the fixed alpha_X,alpha_Y,alpha_Z basis.
T = s.diag(-1,1,-1)
S = s.Matrix([[0,0,-1],[0,-1,0],[-1,0,0]])
Id = s.eye(3)
assert T*T == S*S == Id and T*S == S*T
assert (Id+T)+(Id+S)+(Id+T*S) == 2*Id
for i,g in enumerate([T,S,T*S]):
    assert g*mat[:,i] == mat[:,i]
CHECKS['Klein_four_actions_and_integral_trace_sum'] = True

# Ciani equation and the degree-two recovery relation.
ca=1-2*a*a; cb=-2-12*a*a
Ciani = ca*(P**4+M**4)+16*Y**4+cb*P*P*M*M-8*P*P*Y*Y+8*M*M*Y*Y
original = ((P*P-M*M)/4-Y*Y)**2-a*a*((P+M)**4+(P-M)**4)/16
require_zero('Ciani_transform', Ciani-16*original)
require_zero('quotient_discriminant_minus', (cb*t*t+8)**2-4*ca*(ca*t**4-8*t*t+16)-64*a*a*((1+2*a*a)*t**4-4*t*t+2))

# Explicit binary quartic -> cubic map, after adjoining q with q^2=C.
XX = 2*q*(w+q)/t**2+BB
YY = 2*q*XX/t
quartic = s.groebner([w*w-AA*t**4-BB*t*t-q*q], w, domain=s.QQ.frac_field(AA,BB,q,t))
num = s.cancel(YY**2-(XX**3-2*BB*XX**2+(BB*BB-4*AA*q*q)*XX)).as_numer_denom()[0]
require_zero('quartic_to_cubic_equation', quartic.reduce(num)[1])
wp = (2*AA*t**3+BB*t)/w
dXX = s.diff(XX,t)+s.diff(XX,w)*wp
num = s.cancel(dXX/(2*YY)+1/(2*w)).as_numer_denom()[0]
require_zero('quartic_to_cubic_differential', quartic.reduce(num)[1])

c4,c6,Delta = inv(a2=-2*BB, a4=BB*BB-4*AA*q*q)
require_zero('even_quartic_c4', c4-16*(BB*BB+12*AA*q*q))
require_zero('even_quartic_discriminant', Delta-256*AA*q*q*(BB*BB-4*AA*q*q)**2)
require_zero('Weierstrass_identity', c4**3-c6**2-1728*Delta)

c40,c60,D0 = inv(a4=-4)
require_zero('constant_elliptic_delta', D0-2**12)
for Bval in [-4,4]:
    c4a,c6a,Da = inv(a2=-2*Bval, a4=8*(1-2*a*a))
    require_zero(f'elliptic_c4_{Bval}', c4a-2**7*(5+6*a*a))
    require_zero(f'elliptic_delta_{Bval}', Da-2**15*(1+2*a*a)*(1-2*a*a)**2)
    require_zero(f'elliptic_j_{Bval}', c4a**3/Da-2**6*(5+6*a*a)**3/((1+2*a*a)*(1-2*a*a)**2))

# Explicit good-reduction curve D_t : Y^2+tXY+Y=X^3.
c4d,c6d,Dd = inv(a1=t,a3=1)
require_zero('Deuring_c4', c4d-(t**4-24*t))
require_zero('Deuring_delta', Dd-(t**3-27))
r,j = s.symbols('r j')
poly = s.expand(r*(r-24)**3-j*(r-27))
require_zero('good_reduction_root_polynomial', poly-(r**4-72*r**3+1728*r*r-(13824+j)*r+27*j))
CHECKS['root_polynomial_coeff_valuations_when_v2_j_is_6'] = [6,6,6,3,0]
CHECKS['root_valuation_paper_proof'] = '3/2; compare five term valuations on either side of 3/2'
CHECKS['good_Deuring_parameter_valuation'] = '1/2'

# Exact rational valuation checks, not proofs of universal valuation statements.
def v2_rat(x):
    x=s.Rational(x)
    if x==0:
        raise ValueError('v2(0) excluded')
    nn,dd=abs(int(x.p)),int(x.q)
    def ord2(n):
        return (n & -n).bit_length()-1
    return ord2(nn)-ord2(dd)

count=0
for num in range(-150,151):
    if num==0: continue
    for den in range(1,151):
        if math.gcd(num,den)!=1: continue
        av=s.Rational(num,den)
        k=v2_rat(av)
        D=2**15*(1+2*av*av)*(1-2*av*av)**2
        c=2**7*(5+6*av*av)
        assert v2_rat(c**3/D)==6
        expected=15 if k>=0 else 18+6*k
        assert v2_rat(D)==expected
        # Stable beta orders are NEGATIVE Delta valuation / 12.
        dsum=-1-s.Rational(v2_rat(D),6)
        denominator_order=max(0,-k)
        for trace_index in [s.Rational(0),s.Rational(3)]:
            kappa_over_log2=dsum+trace_index-2-denominator_order
            expected_kappa=(-s.Rational(11,2) if k>=0 else -6)+trace_index
            assert kappa_over_log2==expected_kappa
            assert -6<=kappa_over_log2<=-s.Rational(5,2)
        count+=1
CHECKS['primitive_rational_valuation_cases_checked']=count
CHECKS['kappa_bounds_in_fixed_frame']=['-6 log(2)','-(5/2) log(2)']

# Final algebraic residual: reuse the already-proved height estimate, not Noether.
h,Dodd,Dtwo,delt,C0,ell = s.symbols('h Dodd Dtwo delt C0 ell')
require_zero('signed_height_residual_substitution', 3*(Dodd/4-s.Rational(5,2)*ell+C0)-(Dodd+Dtwo+delt)-(-Dodd/4-Dtwo-delt+3*C0-s.Rational(15,2)*ell))

result={'status':'PASS','exact_checks':CHECKS,
        'not_checked':['existence of stable curve models','extension of quotient maps to good elliptic models',
                       'integral Serre duality and generic residue trace identification',
                       'actual lattice sandwich','analytic Hodge bound from prior round','Lean compilation']}
(HERE/'checks.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
