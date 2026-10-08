#!/usr/bin/env python3
"""Reproduce 406 exact CAS comparisons and retain each raw value.

This is a computational diagnostic, not a Lean proof. The affine Poisson
formula for the ternary resultant and its universal degree bound are
mathematical bridges not established by this script or the Lean package.
The actual computation never reads the expected polynomial until comparison.
Requires SymPy 1.14.0. Run from any directory; outputs live beside this file.
"""
import hashlib
import json
from pathlib import Path
import time
import sympy as sp

HERE = Path(__file__).resolve().parent
M, x, y = sp.symbols("M x y")


def compute(a, c):
    f = (x**4+y**4+1+x**3*y+2*x*y+3*y+y**3+c*x**2
         - a*(y**4-2*x*y**2))
    fx, fy = sp.diff(f, x), sp.diff(f, y)
    gb = sp.groebner([fx, fy], x, y, order="lex", domain=sp.QQ)
    assert len(gb.polys) == 2
    linear, univariate = (p.as_expr() for p in gb.polys)
    assert sp.Poly(linear, x).degree() == 1
    assert sp.Poly(linear, x).coeff_monomial(x) == 1
    p = sp.Poly(univariate, y, domain=sp.QQ)
    assert p.degree() == 9 and p.LC() == 1
    rx = -linear.subs(x, 0)
    assert all(sp.Poly(g.subs(x, rx), y, domain=sp.QQ).rem(p).is_zero
               for g in (fx, fy))
    value = sp.Poly(f.subs(x, rx), y, domain=sp.QQ).rem(p)
    norm = sp.resultant(p, value)
    infinity = sp.resultant(4*x**3+3*x**2, x**3+4*(1-a), x)
    result = sp.cancel(infinity**3*4**9*norm/4**7)
    assert result.q == 1
    return {"a": a, "c": c, "affine_norm": str(norm),
            "infinity_resultant": str(infinity), "actual": str(result)}


def main():
    coefficients_path = HERE.parent / "critical_coefficients.json"
    coefficients = json.loads(coefficients_path.read_text())
    polynomials = [sp.Poly(sp.sympify(coefficients[str(i)]), M)
                   for i in range(14)]
    candidate_degree = max(p.degree()+13-i for i, p in enumerate(polynomials))
    assert candidate_degree <= 27
    started = time.monotonic()
    records = []
    for j in range(28):
        for i in range(28-j):
            a, c = 2+i, j
            record = compute(a, c)
            expected = -sum(int(p.eval(a+c))*a**(13-r)
                            for r, p in enumerate(polynomials))
            record["expected"] = str(expected)
            assert int(record["actual"]) == expected, record
            records.append(record)
    assert len(records) == 406
    output = {"scope": "Exact CAS grid diagnostic; not a kernel proof",
              "sympy_version": sp.__version__, "grid_degree": 27,
              "candidate_total_degree": int(candidate_degree),
              "coefficient_sha256": hashlib.sha256(coefficients_path.read_bytes()).hexdigest(),
              "points": records}
    (HERE / "RESULTANT_GRID.json").write_text(json.dumps(output, indent=2)+"\n")
    print(f"PASS: all {len(records)} exact grid comparisons; {time.monotonic()-started:.3f}s")
    print("Raw per-point values written to RESULTANT_GRID.json.")
    print("Universal ternary discriminant recognition and degree bound remain outside Lean.")


if __name__ == "__main__":
    main()
