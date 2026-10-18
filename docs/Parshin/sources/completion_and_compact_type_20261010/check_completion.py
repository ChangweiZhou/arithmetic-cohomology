#!/usr/bin/env python3
"""Exact algebra checks for the Parshin completion audit.

This checks polynomial identities and constant accounting, NOT Neron models,
Picard comparison, stable reduction, analytic bounds, or a Lean build.
"""
from __future__ import annotations
import json
from pathlib import Path
import sympy as sp

OUT = Path(__file__).resolve().parent
checks: dict[str, bool] = {}

def check(name: str, expr: sp.Expr) -> None:
    value = sp.simplify(expr)
    checks[name] = bool(value == 0)
    if not checks[name]:
        raise AssertionError(f"{name}: nonzero residual {value}")

z, w, a = sp.symbols("z w a")
# Exact full Klein-four quotient: t=z+1/z, r=w/z.
t, r = z + 1/z, w/z
check("full_quotient_conic", (t*t-r*r-2).subs(w*w, 1+z**4))
s = t+r
sigma_s = s.subs({z: 1/z, w: w/z**2}, simultaneous=True)
check("full_quotient_parameter_sigma_invariant", sigma_s-s)
S = sp.symbols("S", nonzero=True)
tS, rS = (S+2/S)/2, (S-2/S)/2
check("rational_parametrization_conic", tS*tS-rS*rS-2)
check("rational_parameter_recovers_s", tS+rS-S)

# Recheck the actual elliptic quotient polynomial relations, after clearing y^4.
y2 = z-a*w
num_minus = ((w+2*a*(1+z+z*z))**2 - (1+2*a*a)*(1+z)**4
             +4*(1+z)**2*y2 - 2*y2**2)
num_plus = ((w-2*a*(1-z+z*z))**2 - (1+2*a*a)*(1-z)**4
            -4*(1-z)**2*y2 - 2*y2**2)
for name, poly in [("elliptic_quotient_minus", num_minus),
                   ("elliptic_quotient_plus", num_plus)]:
    check(name, sp.rem(sp.Poly(sp.expand(poly), w),
                       sp.Poly(w*w-1-z**4, w)).as_expr())

# Residue action. These matrices act only on generic-fibre coordinates.
I = sp.eye(3)
tau = sp.diag(-1,1,-1)
sigma = sp.Matrix([[0,0,-1],[0,-1,0],[-1,0,0]])
checks["commuting_involutions"] = tau*tau == I and sigma*sigma == I and tau*sigma == sigma*tau
checks["full_character_sum_zero"] = I+tau+sigma+tau*sigma == sp.zeros(3)
checks["three_norm_sum_two"] = (I+tau)+(I+sigma)+(I+tau*sigma) == 2*I
P = sp.Matrix([[0,1,-1],[2,0,0],[0,-1,-1]])
check("pullback_wedge_factor_four", P.det()-4)

# Group-ring identity is stronger than its tangent-space specialization.
full = sp.Matrix([1,1,1,1])
three_norms = sp.Matrix([3,1,1,1])
checks["group_ring_identity"] = three_norms-2*sp.Matrix([1,0,0,0]) == full

# Cubic discriminants and c4, y^2=x^3+a2*x^2+a4*x.
a4 = 8*(1-2*a*a)
for sign in (-1, 1):
    a2 = sign*8
    delta = 16*a4*a4*(a2*a2-4*a4)
    c4 = 16*(a2*a2-3*a4)
    check(f"elliptic_discriminant_sign_{sign}", delta-2**15*(1+2*a*a)*(1-2*a*a)**2)
    check(f"elliptic_c4_sign_{sign}", c4-2**7*(5+6*a*a))
check("elliptic_zero_discriminant", -64*(-4)**3-2**12)

# Exact normalization and valuation ledger.
th, k = sp.symbols("theta k", real=True)
check("integral_parameter_kappa", (-1-sp.Rational(5,4)*2+th-2)-(-sp.Rational(11,2)+th))
check("denominator_parameter_kappa", (-1+2*(-sp.Rational(3,2)+k/2)+th-2-k)-(-6+th))

C0, c3, L, Dodd, D2, deltaF = sp.symbols("C0 c3 L Dodd D2 deltaF", real=True)
A = C0-sp.Rational(5,2)*sp.log(2)
CW = 12*A-L+c3
L3 = sp.Rational(13,8)-82*sp.log(2)-18*sp.log(sp.pi)
# This equality checks accounting; its inequality uses the input height bound.
Wceiling = 12*(Dodd/4+A)-Dodd-D2-deltaF+c3
check("self_intersection_identity", Wceiling-(2*Dodd-D2+CW-(deltaF-L)))
check("strong_bound_constant", CW.subs(L,L3)-(12*C0+52*sp.log(2)+18*sp.log(sp.pi)-sp.Rational(13,8)+c3))
check("parshin_margin", (2*Dodd-D2+CW)-3*(Dodd+D2+deltaF)
      -(CW-Dodd-4*D2-3*deltaF))

if not all(checks.values()):
    raise AssertionError("A matrix or group-ring check failed")
report = {
    "scope": "Exact algebra only; no geometric, analytic, or Lean certification",
    "checks": checks,
    "all_passed": True,
    "number_of_checks": len(checks),
    "L3_decimal": str(sp.N(L3, 24)),
    "wilms_comparison_only": str(sp.N(-6*sp.log(2*sp.pi**4), 24)),
}
(OUT / "exact_checks.json").write_text(json.dumps(report, indent=2)+"\n", encoding="utf-8")
print(json.dumps(report, indent=2))
