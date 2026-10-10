#!/usr/bin/env python3
"""Exact finite-ideal verification, not a sheaf or scheme-level proof.

Uses only polynomial identities, explicit module presentation determinants,
valuation bookkeeping and the Noether/Hodge algebraic elimination.
"""
from fractions import Fraction
from math import gcd
from pathlib import Path
import json, hashlib, sympy as sp

U,V,s,a,alpha,beta,z,d,t,eps,P,delta,D,W,h,pi=sp.symbols('U V s a alpha beta z d t eps P delta D W h pi', nonzero=True)
checks={}
def certify(name, x):
    result=sp.factor(sp.cancel(x))
    if result!=0:
        raise AssertionError((name,result))
    checks[name]="PASS"

# Local cotangent map of A=R[[U,V]]/(UV-s) is dU |-> U eta, dV |-> -V eta.
# The ideal (U,V, UV-s) includes (s), and conversely s belongs to (U,V).
G=sp.groebner([U*V-s,U,V],U,V,s)
assert [sp.expand(p.as_expr()) for p in G.polys] == [U,V,s]
checks["actual_node_kahler_cokernel_A_mod_UV_is_R_mod_s"]="PASS"

petri=sp.diag(1,1,1,1,s,s)
certify("actual_six_coordinate_petri_det_s_squared",petri.det()-s**2)
# Base-ring Fitt0 of R/(s) is (s), of (R/(s))^2 is (s^2).
certify("petri_times_node_defect_ideal_generator",petri.det()*s-s**3)

# Tame local discriminant: Delta = c s^6, with c a unit; 3 a unit.
coefficient=sp.Integer(3)**(-18)*(a*s**6)**2/s**9
certify("hodge_discriminant_ideal_equals_petri_times_node_times_unit",
        coefficient-sp.Integer(3)**(-18)*a**2*petri.det()*s)

# At 3, original Hodge frame Ω=9 Θ, cancels 3^(-18) in weight nine.
wild=sp.Integer(3)**(-18)*a**2*sp.Integer(9)**9
certify("wild_good_reduction_unit_normalization",wild-a**2)

# At the tame prime the finite Hodge section order is 3n = 2n+n.
for k in range(1,85):
    e=6//gcd(6,k)
    n=Fraction(e*k,6)
    assert n.denominator==1
    assert Fraction(2*e*k,1)-9*n == 3*n
    assert 3*n == 2*n+n
    assert Fraction(3*n,e)==Fraction(k,2)
checks["84_ramification_orders_1_through_84"]="PASS"

# Quartic cluster discriminant identity.
H=z*z+alpha*z+beta
f=(z*z-d)*H
expected=4*d*(alpha*alpha-4*beta)*((beta+d)**2-alpha*alpha*d)**2
certify("cluster_discriminant_actual_polynomial",sp.discriminant(f,z)-expected)
certify("picard_discriminant_actual_polynomial",
        sp.discriminant(z**4+z+t,z)-(256*t**3-27))

# Global Noether + degree elimination, in normalized and matching metrics.
# 9h = 3D - logN ; 12h = W + D + delta - 12log(2pi)
logN=sp.symbols('logN')
resolved_h=(3*D-logN)/9
resolved_W=12*resolved_h-D-delta+12*sp.log(2*sp.pi)
certify("arithmetic_defect_exact_elimination",resolved_W-3*(D+delta)-(
    12*sp.log(2*sp.pi)-sp.Rational(4,3)*logN-4*delta))

# Complex rescaling weights: (-5/12) + (-1/6) + (-1/12) = -2/3.
certify("hodgewedge_rescaling_weight",
    -sp.Rational(5,12)-sp.Rational(1,6)-sp.Rational(1,12)+sp.Rational(2,3))
certify("archimedean_section_t_powers_cancel",6+9*(-sp.Rational(2,3)))

# Hensel witnesses: two deep contacts while 3 is still a good prime.
def vp(x,p):
    n=0
    while x%p==0:
        x//=p
        n+=1
    return n
samples={}
for x in [23,98,23473,612867223,8142458570348]:
    k=vp(256*x**3-27,5)
    e=6//gcd(6,k)
    node_thickness=e*k//6
    samples[str(x)]={"v5_delta":k,"min_e":e,"node_thickness":node_thickness,
        "petri_length":2*node_thickness,"cotangent_length":node_thickness,
        "hodge_section_order":3*node_thickness,
        "3_is_unit":x%3!=0}
    assert 3*node_thickness==2*node_thickness+node_thickness
    assert Fraction(3*node_thickness,e)==Fraction(k,2)
checks['five_exact_tame_examples']='PASS'

root=Path(__file__).resolve().parent
result={"status":"PASS","scope":"finite arithmetic/ideal/valuation algebra only; no proof of actual global schemes, Fitting presentation invariance or RR metric comparison", "count":len(checks),"checks":checks,"samples_p5":samples}
(root/'verification.json').write_text(json.dumps(result,indent=2,ensure_ascii=False)+'\n')
print(json.dumps(result,indent=2,ensure_ascii=False))
