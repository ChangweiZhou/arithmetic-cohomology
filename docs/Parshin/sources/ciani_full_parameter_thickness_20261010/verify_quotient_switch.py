#!/usr/bin/env python3
"""Exact algebra/arithmetic checks for the Ciani quotient-switch iteration.

These checks do NOT construct curves, skeleta, Jacobians, Neron models,
Arakelov metrics, or Lean proofs. All regression inequalities use integers
or fractions. Python >= 3.10; SymPy is needed for the symbolic checks.
"""
from __future__ import annotations
import hashlib
import json
import math
from fractions import Fraction as F
from pathlib import Path
import sympy as sp

K = 2**12 * 5**3
OUT = Path(__file__).resolve().parent
checks: list[dict] = []

def record(name: str, count: int = 1, **extra) -> None:
    checks.append({'name': name, 'passed': True, 'cases': count, **extra})

def zero(expr, name: str) -> None:
    assert sp.cancel(expr) == 0, name
    record(name)

def val2(n: int) -> int:
    if n == 0:
        raise ValueError('valuation of zero is deliberately undefined')
    n = abs(n)
    return (n & -n).bit_length() - 1

def jfixed(a: F) -> F:
    if a*a == 4:
        raise ValueError('singular first quotient')
    return 16*(a*a+12)**3/(a*a-4)**2

def jold(x: F) -> F:
    if x in (0, 1):
        raise ValueError('singular moving quotient')
    return 64*(1+3*x)**3/(x*(1-x)**2)

def jstar(y: F) -> F:
    if y in (0, 1):
        raise ValueError('singular moving quotient')
    return 64*(4-3*y)**3/((1-y)*y*y)

def check_fixed_pair(m: int, n: int) -> tuple[F, int]:
    assert n > 0 and math.gcd(m, n) == 1 and m*m != 4*n*n
    T = m*m+12*n*n
    D = n*abs(m*m-4*n*n)
    N = 16*T**3
    g = math.gcd(N, D*D)
    assert g & (g-1) == 0 and g <= 2**16
    assert T <= 5*D
    j = F(N, D*D)
    assert j.denominator*g == D*D
    assert j*j <= K*K*j.denominator
    return j, g

def check_moving_pair(P: int, Q: int) -> tuple[F, int]:
    assert P > 0 and Q > 0 and math.gcd(P, Q) == 1 and 2*P >= Q and P != Q
    M = 4*Q-3*P
    D = (Q-P)*P*P
    N = 64*M**3
    g = math.gcd(N, abs(D))
    assert g & (g-1) == 0 and g <= 2**12
    if P % 2:
        c = 0 if Q % 2 == 0 else min(6, val2(Q-P))
    else:
        k = val2(P)
        c = 2 if k == 1 else 4 if k == 2 else min(12, 2*k)
    assert g == 2**c
    assert abs(M) <= 5*P
    j = F(N, D)
    assert j.denominator*g == abs(D)
    assert j*j <= K*K*j.denominator
    # Squared logarithmic consumer, without numerical logarithms.
    assert (1+abs(j))**2 <= (K+1)**2*j.denominator
    return j, g

# Symbolic identities, on explicitly excluded singular denominators.
a, s, x, X, Y, Z, zeta = sp.symbols('a s x X Y Z zeta')
L = 1-(a+2)*s**2
R = 1-(a-2)*s**2
xx = (a+2)*R/4
old = 64*(10+3*a-3*(a*a-4)*s*s)**3/((a+2)*(a-2)**2*R*L**2)
J = 64*(1+3*x)**3/(x*(1-x)**2)
Js = 64*(4-3*x)**3/((1-x)*x*x)
J0 = 16*(a*a+12)**3/(a*a-4)**2
zero(1-xx-(2-a)*L/4, 'parameter_complement')
zero(old-J.subs(x, xx), 'old_j_in_modular_coordinate')
zero(old.subs({s: sp.I*s, a: -a}, simultaneous=True)-Js.subs(x, xx), 'rotated_j')
zero(J-Js.subs(x, 1-x), 'switch_by_parameter_complement')
zero(J0-J0.subs(a, -a), 'fixed_j_rotation')
quartic = lambda q,b,xx,yy,zz: (xx*zz-yy**2)**2-q*(xx**4+b*xx**2*zz**2+zz**4)
expr = sp.cancel(zeta**4*(quartic(s*s,a,zeta*X,Y,Z/zeta)-quartic(-s*s,-a,X,Y,Z)))
zero(sp.rem(sp.Poly(expr,zeta), sp.Poly(zeta**4+1,zeta)).as_expr(), 'actual_plane_equation_rotation')
zero(quartic(s*s,a,sp.I*Z,Y,-sp.I*X)-quartic(s*s,a,X,Y,Z), 'alternate_involution_preserves_equation')
tau = sp.diag(1,-1,1)
sig = sp.Matrix([[0,0,sp.I],[0,1,0],[-sp.I,0,0]])
assert sig*sig == sp.eye(3) and tau*sig == sig*tau
record('alternate_Klein_four_matrix_relations')
A, B, C = 16*L, sp.Integer(16), 2-a
quarticj = 16*(B*B+12*A*C)**3/(A*C*(B*B-4*A*C)**2)
zero(quarticj-Js.subs(x,xx), 'alternate_actual_quartic_j')
zero(B*B-4*A*C-256*xx, 'alternate_branch_discriminant')
P,Q,m,n = sp.symbols('P Q m n')
zero(Js.subs(x,P/Q)-64*(4*Q-3*P)**3/((Q-P)*P**2), 'moving_integral_presentation')
zero(J0.subs(a,m/n)-16*(m*m+12*n*n)**3/(n*n*(m*m-4*n*n)**2), 'fixed_integral_presentation')
zero((5*n-1)*(2*n+1)**2-20*n**3-12*n*n-(4*n*n+n-1), 'fixed_arch_upper_side_certificate')
zero(20*n**3-12*n*n-(5*n+1)*(2*n-1)**2-(4*n*n-n-1), 'fixed_arch_lower_side_certificate')
d0,d,H,c,c3,delta,D0,D1,W = sp.symbols('d0 d H c c3 delta D0 D1 W')
zero(sp.Rational(3,2)*(d0+2*d)-(d0+2*d+sp.Rational(1,2)*d0+d), 'height_coefficient_aggregation')
zero((3*D0+c)-(D0+D1)-delta+c3-(2*D0-D1-delta+c+c3), 'Noether_coefficient_two')
zero(6-56*sp.log(2)-18*sp.log(sp.pi)-26*sp.log(2)-sp.Rational(35,8)
     -(sp.Rational(13,8)-82*sp.log(2)-18*sp.log(sp.pi)), 'Zhou_genus_three_lower_wall_specialization')

# Primitive fixed-quotient parameters: universal proof is in the note.
count_fixed=0; maxg0=0
for n0 in range(1,181):
    for m0 in range(-360,361):
        if math.gcd(m0,n0) == 1 and m0*m0 != 4*n0*n0:
            _,g = check_fixed_pair(m0,n0)
            maxg0=max(maxg0,g); count_fixed+=1
record('fixed_quotient_exact_regressions', count_fixed, largest_cancel_gcd=maxg0)

count_moving=0; maxgs=0; zeroj=0
for Q0 in range(1,241):
    for P0 in range((Q0+1)//2,481):
        if math.gcd(P0,Q0) == 1 and P0 != Q0:
            j,g = check_moving_pair(P0,Q0)
            maxgs=max(maxgs,g); zeroj += int(j==0); count_moving+=1
record('moving_quotient_exact_regressions',count_moving,largest_cancel_gcd=maxgs,zero_j_cases=zeroj)

# Both real choices, negative/large a, poles approached, no real-band cutoff.
AA=sorted({F(m0,n0) for n0 in range(1,9) for m0 in range(-16,17) if F(m0,n0) not in (-2,2)})
SS=sorted({F(u,v) for v in range(1,8) for u in range(-14,15) if u})
counts={'all':0,'original_choice':0,'rotated_choice':0,'outside_old_a_band':0,'excluded_singular':0}
for a0 in AA:
    j0,_=check_fixed_pair(a0.numerator,a0.denominator)
    for s0 in SS:
        l=1-(a0+2)*s0*s0; r=1-(a0-2)*s0*s0
        if not l or not r:
            counts['excluded_singular']+=1; continue
        xc=(a0+2)*r/4
        assert xc not in (0,1)
        if xc>=F(1,2):
            yy=xc; selected=jstar(xc); counts['rotated_choice']+=1
        else:
            yy=1-xc; selected=jold(xc); counts['original_choice']+=1
        tested,_=check_moving_pair(yy.numerator,yy.denominator)
        assert tested==selected
        assert (1+abs(j0))**2 <= (K+1)**2*j0.denominator
        counts['all']+=1
        counts['outside_old_a_band'] += int(abs(a0)>1)
record('full_rational_two_parameter_regressions',counts['all'],details=counts)

# The earlier Pell degeneration: quotient modulus remains unbounded, but paid.
pell=[]
U,V=1,0
for step in range(1,17):
    U,V=3*U+4*V,2*U+3*V
    assert U*U-2*V*V==1
    xx0=F(2*U*U-1,2*U*U)
    js,_=check_moving_pair(xx0.numerator,xx0.denominator)
    assert js==F(64*(2*U*U+3)**3,(2*U*U-1)**2)
    assert js.denominator==(2*U*U-1)**2
    assert js*js<=K*K*js.denominator
    pell.append({'step':step,'U':str(U),'V':str(V),'selected_j_den':str(js.denominator)})
record('Pell_cusp_cost_is_paid',len(pell))

# Rational certificates for the coarse modular constant and final ceiling.
def exp_lower(z: F, order: int) -> F:
    term = F(1)
    total = term
    for k in range(1, order+1):
        term *= z/k
        total += term
    return total
assert exp_lower(F(5), 6)>100 and exp_lower(F(3), 3)>10
record('exponential_product_cutoffs',2)
assert F(88,7)+F(2400,9801)+1 < 14
record('modular_small_y_constant_certificate')
assert F(240,9984) < F(1,2)
record('modular_large_y_E4_tail_certificate')
assert exp_lower(F(13147,1000),60)>512001
assert exp_lower(F(6932,10000),12)>2
assert exp_lower(F(1146,1000),14)>F(22,7)
record('logarithm_upper_certificates',3)
ceiling=3*F(13147,1000)+112*F(6932,10000)+30*F(1146,1000)+F(323,8)
assert ceiling < 192
record('full_thickness_constant_192_certificate',certified_upper=str(ceiling))

result={'status':'ALL_EXACT_CHECKS_PASSED','arithmetic_constant_K':K,
        'check_groups':len(checks),'checks':checks,'Pell':pell,
        'scope':'Symbolic and rational-arithmetic checks only. No geometric, analytic, or Lean certification.',
        'python_script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
(OUT/'verification.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:result[k] for k in ['status','arithmetic_constant_K','check_groups']},indent=2))
print('fixed pairs',count_fixed,'moving pairs',count_moving,'two-parameter pairs',counts['all'])
print('choices',counts)
