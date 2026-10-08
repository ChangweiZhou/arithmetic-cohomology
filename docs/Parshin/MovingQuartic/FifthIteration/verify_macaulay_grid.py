#!/usr/bin/env python3
"""Independent homogeneous determinant diagnostic from iteration VI.

Reconstructs the actual three cubic gradients and retains the full and
auxiliary determinants at each grid point. Neither the Macaulay resultant
theorem nor these 406 determinant evaluations are Lean proofs here.
"""
import hashlib
import json
from pathlib import Path
import time
import sympy as sp

HERE = Path(__file__).resolve().parent
X, Y, Z, a, c, M = sp.symbols("X Y Z a c M")
variables = (X, Y, Z)
monomials = [(i, j, 7-i-j) for i in range(7, -1, -1)
             for j in range(7-i, -1, -1)]
assert len(monomials) == 36
nonreduced = [i for i, e in enumerate(monomials)
              if sum(v >= 3 for v in e) >= 2]
assert len(nonreduced) == 9
quartic = (a*Y**2*(Y**2-2*X*Z) - (X**4+Y**4+Z**4+X**3*Y
           +2*X*Y*Z**2+3*Y*Z**3+Y**3*Z+c*X**2*Z**2))
gradients = [sp.Poly(sp.diff(quartic, v), *variables) for v in variables]
rows = []
for e in monomials:
    pick = next(i for i in range(3) if e[i] >= 3)
    factor = [e[i]-(3 if i == pick else 0) for i in range(3)]
    product = sp.Poly(sp.prod(v**d for v, d in zip(variables, factor)),
                      *variables) * gradients[pick]
    rows.append([product.coeff_monomial(sp.prod(v**d for v, d in zip(variables, q)))
                 for q in monomials])
universal_matrix = sp.Matrix(rows)
constant = universal_matrix.subs({a: 0, c: 0})
linear_a = universal_matrix.subs({a: 1, c: 0})-constant
linear_c = universal_matrix.subs({a: 0, c: 1})-constant
assert universal_matrix == constant+a*linear_a+c*linear_c


def main():
    started = time.monotonic()
    coefficients_path = HERE.parent / "critical_coefficients.json"
    coefficients = json.loads(coefficients_path.read_text())
    polynomials = [sp.Poly(sp.sympify(coefficients[str(i)]), M)
                   for i in range(14)]
    poisson = json.loads((HERE / "RESULTANT_GRID.json").read_text())["points"]
    records = []
    for point in poisson:
        av, cv = point["a"], point["c"]
        matrix = constant+av*linear_a+cv*linear_c
        minor = matrix.extract(nonreduced, nonreduced)
        det_minor = minor.det(method="domain-ge")
        assert det_minor != 0
        det_full = matrix.det(method="domain-ge")
        result = sp.Rational(det_full, det_minor*4**7)
        assert result.q == 1
        expected = sum(int(p.eval(av+cv))*av**(13-i)
                       for i, p in enumerate(polynomials))
        assert int(result) == expected == -int(point["actual"])
        records.append({"a": av, "c": cv, "full_determinant": str(det_full),
                        "minor_determinant": str(det_minor), "actual": str(result),
                        "expected": str(expected)})
    assert len(records) == 406
    output = {"scope": "Exact homogeneous CAS diagnostic; not a kernel proof",
              "sympy_version": sp.__version__, "grid_degree": 27,
              "coefficient_sha256": hashlib.sha256(coefficients_path.read_bytes()).hexdigest(),
              "points": records}
    (HERE / "MACAULAY_GRID.json").write_text(json.dumps(output, indent=2)+"\n")
    print(f"PASS: 406 homogeneous determinant comparisons; {time.monotonic()-started:.3f}s")
    print("Both producers agree, with the opposite-quartic sign accounted for.")
    print("The universal resultant theorem and the 406 kernel proofs remain unimplemented.")


if __name__ == "__main__":
    main()
