#!/usr/bin/env python3
"""Focused exact regression for the 2026-10-11 Parshin torsion-channel note.

This script checks algebraic coefficients and sample polynomial base changes.
It does NOT construct relative Jacobians or prove any number-field inequality.
"""
from fractions import Fraction as Q
from math import gcd
from sympy import symbols, Poly, factor_list

T = symbols("T")

# M: y^2=x(x-1)(x-2)(x-3)(x-4), P0=(0,0), local parameter u=y.
Fprime0, Fprime1 = 24, -6
x_u2 = Q(1, Fprime0)
omega0_0 = Q(2, Fprime0)
omega1_u2 = omega0_0 * x_u2
wr_u = omega0_0 * 2 * omega1_u2
rho12_u = (Q(-1) - Q(-1,2)) * 2 * x_u2
me_wedge = omega0_0 * Q(2, Fprime1)
assert x_u2 == Q(1,24)
assert wr_u == Q(1,1728)
assert rho12_u == Q(-1,24)
assert rho12_u / wr_u == -72
assert me_wedge == Q(-1,36)

# E: z^2=X(X-1)(X-2), O=infinity; v=-X/z.
# T_E=1/X=v^2-3v^4+..., f_E=(1-T_E)/(1-2T_E)
# hence f_E=1+v^2-v^4+...
fe_v1, fe_v2 = Q(0), Q(1)
assert fe_v1 == 0 and fe_v2 == 1

# The chosen actual coefficients are 5-adic units.
for val in [wr_u,rho12_u,me_wedge,fe_v2,rho12_u/wr_u]:
    assert val.numerator % 5 and val.denominator % 5, val

# Sample polynomial compositions, including a sharp degree-five one.
for phi in [T, T**2, T**3+T, T**3-3*T,
            (T**2-1)**3, T**5+T**2+1, 5*T-110592*T**5]:
    d = Poly(phi,T).degree()
    factors = factor_list(432*phi**4-1)[1]
    total = sum(Poly(f,T).degree()*e for f,e in factors)
    R = sum(Poly(f,T).degree()*(e-1) for f,e in factors)
    S = sum(Q(Poly(f,T).degree()*(6-gcd(6,e)),6) for f,e in factors)
    assert total == 4*d and R <= d-1
    assert S >= Q(7*d,3)+1
    print(f"phi={phi}, d={d}, R={R}, S={S}, S/(4d)={S/Q(4*d)}")

sharp=5*T-110592*T**5
factors=factor_list(432*sharp**4-1)[1]
assert sorted((Poly(f,T).degree(), e) for f,e in factors) == [(4,2),(12,1)]
S=sum(Q(Poly(f,T).degree()*(6-gcd(6,e)),6) for f,e in factors)
assert S == Q(38,3) and S/Q(20) == Q(19,30)
print("PASS: good-reduction coefficients, arithmetic units, and sharp degree-five regression")
