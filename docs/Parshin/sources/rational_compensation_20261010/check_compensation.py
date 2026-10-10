#!/usr/bin/env python3
"""Exact arithmetic/symbolic checks for the double-conic compensation note.

These checks certify the displayed finite identities and test an explicit finite
set of integer inputs. They are NOT a Lean proof, stable-model verification,
analytic estimate, or a verification of the arithmetic thickness inequality.
Run: python3 check_compensation.py
Requires Python 3 and SymPy. Output is written beside this script.
"""
from __future__ import annotations

import hashlib
import json
import math
from pathlib import Path

import sympy as sp

ROOT = Path(__file__).resolve().parent


def v2(n: int) -> int:
    if n == 0:
        raise ValueError("v2 is only used for nonzero integers")
    n = abs(n)
    return (n & -n).bit_length() - 1


def assert_zero(expr: sp.Expr) -> None:
    assert sp.expand(expr) == 0, sp.factor(expr)


def main() -> None:
    u, v, w = sp.symbols("u v w", integer=True)
    a, y, z, nu, W = sp.symbols("a y z nu W")
    q = 4 * u**4 - v**4
    assert_zero(q - (2*u**2-v**2)*(2*u**2+v**2))
    assert_zero(q.subs(v, 2*w) - 4*(u**2-2*w**2)*(u**2+2*w**2))
    assert_zero((3*u+4*w)**2-2*(2*u+3*w)**2-(u**2-2*w**2))

    tested = 0
    min_ratio = None
    min_pair = None
    for ui in range(-120, 121):
        if ui == 0:
            continue
        for vi in range(1, 201):
            if math.gcd(abs(ui), vi) != 1:
                continue
            qi = 4*ui**4-vi**4
            assert qi != 0
            assert v2(qi) == (0 if vi % 2 else 2)
            qodd = abs(qi) >> v2(qi)
            # B = max(|u|, v/2); avoid any floating point in the assertion.
            b2_times_four = max(4*ui**2, vi**2)
            assert 4*qodd >= b2_times_four
            if vi % 2:
                assert qodd == abs(2*ui**2-vi**2)*(2*ui**2+vi**2)
            else:
                wi = vi//2
                assert ui % 2
                assert qodd == abs(ui**2-2*wi**2)*(ui**2+2*wi**2)
            ratio = sp.Rational(4*qodd, b2_times_four)
            if min_ratio is None or ratio < min_ratio:
                min_ratio, min_pair = ratio, [ui, vi]
            tested += 1

    pell_rows = []
    ui, wi = 1, 0
    for n in range(1, 13):
        ui, wi = 3*ui+4*wi, 2*ui+3*wi
        vi = 2*wi
        assert ui**2-2*wi**2 == 1
        assert ui > wi > 0
        assert math.gcd(ui, vi) == 1 and ui % 2
        qi = 4*ui**4-vi**4
        assert v2(qi) == 2
        qodd = abs(qi)//4
        assert qodd == 2*ui**2-1
        pell_rows.append({
            "n": n, "u": str(ui), "v": str(vi), "Q_odd": str(qodd),
            "H_num_over_D_odd_illustrative": math.log(ui)/(2*math.log(qodd)),
        })

    # Exact equality for the retained signed residual.
    Hnum, H2, ku, ell2, Dodd, D2, J, delta, L = sp.symbols(
        "Hnum H2 ku ell2 Dodd D2 J delta L")
    Hodd = Hnum-ku*ell2
    R = Hodd+H2-2*(Dodd+D2)-2*delta-L
    E2 = H2-ku*ell2-2*D2
    Psi = J+2*delta+L
    S = Dodd/4-Hnum-J
    assert_zero(R-(-sp.Rational(7,4)*Dodd-S+E2-Psi))

    # Infinity chart and determinant transition: actual polynomial identities.
    F = (z-y**2)**2-a**2*(1+z**4)
    transformed = sp.cancel(nu**4 * F.subs({a: nu**-2, y: W/nu}))
    assert_zero(transformed-((nu**2*z-W**2)**2-(1+z**4)))
    Etrans = sp.diag(nu, 1, nu)
    Ftrans = sp.diag(nu**2, nu, 1, nu, nu**2, nu**4)
    Ftrans[2,5] = -nu**2
    assert Etrans.det() == nu**2
    assert Ftrans.det() == nu**10
    assert sp.cancel(Ftrans.det()/Etrans.det()**4) == nu**2
    assert sp.cancel((-nu**-2)*Ftrans.det()/Etrans.det()**4) == -1

    # Node Hessian and residue rank, using zeta^2=2*a0^2 and a0^4=1/4.
    aa, zz, rp, rm = sp.symbols("aa zz rp rm")
    Hyy = sp.diff(F, y, 2).subs(y, 0)
    Hzz = sp.diff(F, z, 2).subs(y, 0)
    assert Hyy == -4*z
    assert_zero(Hzz.subs(z**2, 2*a**2).subs(a**4, sp.Rational(1,4))+4)
    assert sp.diff(F,y,z).subs(y,0) == 0
    residue_minor = sp.Matrix([[rp, zz*rp],[rm, -zz*rm]]).det()
    assert_zero(residue_minor+2*zz*rp*rm)

    # Leading Gram determinant in a residue-adapted basis.
    s, A, b, c, d, e, f, k = sp.symbols("s A b c d e f k")
    G = sp.Matrix([[A,b,c],[b,k*s+d,e],[c,e,k*s+f]])
    det_poly = sp.Poly(G.det(),s)
    assert det_poly.degree() == 2
    assert_zero(det_poly.coeff_monomial(s**2)-A*k**2)

    results = {
        "status": "PASS",
        "scope": "Exact arithmetic identities and finite tests; no Lean, geometry, or analytic certification",
        "coprime_pairs_tested": tested,
        "test_rectangle": {"u": [-120,120], "v": [1,200], "u_zero_excluded": True},
        "minimum_Qodd_over_Bsquared_in_sample": str(min_ratio),
        "minimum_pair": min_pair,
        "exact_checks": [
            "homogeneous quartic factorization", "even-denominator factorization",
            "Pell norm recurrence", "Q dyadic order 0 or 2 on every tested primitive pair",
            "Qodd >= B^2 on every tested primitive pair", "signed-residual equality",
            "infinity quartic chart", "Hodge determinant transition nu^2",
            "quadratic determinant transition nu^10", "Petri determinant section remains -1 at infinity",
            "node Hessian", "rank-two residue minor", "Gram determinant leading coefficient A*k^2",
        ],
        "pell_examples": pell_rows,
        "important_exclusions": [
            "The finite enumeration does not prove the universal arithmetic inequality; the written proof does.",
            "The residue and Gram checks do not prove the collar integration estimates; those are in the proof note.",
            "The actual dyadic stable-model correction remains uncomputed.",
            "No actual metrized Mumford identity or Faltings-delta lower bound is proved by this script.",
        ],
    }
    (ROOT/'checks.json').write_text(json.dumps(results,indent=2)+'\n')
    print(json.dumps({k: results[k] for k in ["status","scope","coprime_pairs_tested",
        "minimum_Qodd_over_Bsquared_in_sample","minimum_pair"]},indent=2))


if __name__ == "__main__":
    main()
