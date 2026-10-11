#!/usr/bin/env python3
"""Replay exact algebra and rational streams behind the saturation audit.

Requires SymPy. This produces a research receipt, not a Lean proof, an
arithmetic metric computation, or a complete stable-model construction.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

import sympy as sp

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "docs/Parshin/sources/stress_saturation_audit_20261011"


def exact_additional_checks():
    x, y, z, u, v, V = sp.symbols("x y z u v V")
    f0 = (x*x + 2*z*z)*(x*x - 8*x*z - 2*z*z)
    assert sp.discriminant(f0.subs(z, 1), x) == -2**14*3**6
    # The unfactored denominator twist d=v gives an actual integral equation.
    original = (x*z - v*y*y)**2 - (u/v)**2*f0
    integral = (v*x*z - V*V)**2 - u*u*f0
    assert sp.cancel(v*v*original.subs(y, V/v) - integral) == 0
    assert sp.expand(integral.subs(v, 0) - (V**4 - u*u*f0)) == 0

    # An actual smooth rational plane quartic, in ALL projective charts.
    control = sp.expand(4*(x*z - y*y)**2 - f0)
    charts = {}
    for coordinate in (x, y, z):
        variables = [a for a in (x, y, z) if a != coordinate]
        ideal = [sp.diff(control, a).subs(coordinate, 1) for a in (x, y, z)]
        basis = list(sp.groebner(ideal, *variables, domain=sp.QQ))
        assert basis == [1], (coordinate, basis)
        charts[str(coordinate)] = "unit derivative ideal over QQ"

    # The multiplication kernel on the remaining conic space is precisely one.
    conics = (z*z, x*x, x*y, y*y)
    monomials = [x**i*y**j*z**(4-i-j) for i in range(5) for j in range(5-i)]
    columns = []
    for i in range(4):
        for j in range(i, 4):
            product = sp.Poly(conics[i]*conics[j], x, y, z)
            columns.append(sp.Matrix([product.coeff_monomial(m) for m in monomials]))
    multiplication = sp.Matrix.hstack(*columns)
    assert multiplication.rank() == 9
    assert len(multiplication.nullspace()) == 1

    # Exact Lagrange coefficient ratios, independent of conic-square independence.
    t0, t5, t = sp.symbols("t0 t5 t")
    ti = sp.symbols("t1:5")
    common = sp.prod(t0-s for s in ti)/sp.prod(t5-s for s in ti)
    ratios = []
    for i, s in enumerate(ti):
        Li = sp.prod((t-other)/(s-other) for j, other in enumerate(ti) if j != i)
        ratio = Li.subs(t, t0)/Li.subs(t, t5)
        assert sp.cancel(ratio - common*(t5-s)/(t0-s)) == 0
        ratios.append(ratio/common)
    for i in range(4):
        for j in range(i):
            expected = (t5-t0)*(ti[i]-ti[j])/((t0-ti[i])*(t0-ti[j]))
            assert sp.cancel(ratios[i]-ratios[j]-expected) == 0

    return {
        "binary_discriminant": "-2^14*3^6",
        "unfactored_denominator_twist_identity": True,
        "control_curve": "4(XZ-Y^2)^2=(X^2+2Z^2)(X^2-8XZ-2Z^2)",
        "control_curve_projective_charts": charts,
        "restricted_veronese_multiplication_rank": 9,
        "restricted_kernel_dimension": 1,
        "lagrange_ratio_identities": 4,
        "lagrange_pairwise_difference_identities": 6,
    }


def run_json(script):
    run = subprocess.run([sys.executable, str(SOURCE / script)],
                         capture_output=True, text=True)
    assert run.returncode == 0, run.stderr
    return json.loads(run.stdout)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    files = sorted(p for p in SOURCE.rglob("*") if p.is_file())
    files += [Path(__file__).resolve(),
              ROOT / "docs/Parshin/STRESS_SATURATION_AUDIT_2026-10-11.txt"]
    before = {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
              for p in files}
    provenance = json.loads((SOURCE / "PINNED_INPUTS.json").read_text())
    for item in provenance["inputs"]:
        assert hashlib.sha256((SOURCE / item["archived_path"]).read_bytes()).hexdigest() == item["sha256"]

    degree_two = run_json("check_degree_two.py")
    cubic = run_json("check_cubic.py")
    additional = exact_additional_checks()
    with tempfile.TemporaryDirectory(prefix="stress-mw-replay-") as temporary:
        output = Path(temporary) / "mw.json"
        replay = subprocess.run([sys.executable, str(SOURCE / "replay_mw.py"),
                                 "--output", str(output)], capture_output=True, text=True)
        assert replay.returncode == 0, replay.stderr
        mw = json.loads(output.read_text())
    assert mw["all_rows"] == 34
    for stream in mw["streams"]:
        certificate = stream["non_torsion_certificate"]
        assert certificate is not None and certificate["prime"] >= 5
        assert certificate["x_valuation"] == -2 and certificate["y_valuation"] == -3
        assert certificate["discriminant_valuation"] == 0
    assert all(r["sigma_twisted_e"] >= r["original_e"]
               for r in mw["sigma_cusp_inertia_table"])

    after = {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
             for p in files}
    assert before == after, "Frozen research inputs changed during checking"
    receipt = {
        "status": "PASS",
        "kind": "exact_symbolic_and_rational_research_checks_not_Lean",
        "source_commit": provenance["source_commit"],
        "source_branch": provenance["source_branch"],
        "degree_two": degree_two,
        "cubic": cubic,
        "additional_checks": additional,
        "mw": mw,
        "hashes_unchanged": True,
        "input_sha256": before,
        "limits": [
            "The universal algebraic arguments are supplied in the reviewed prose proofs.",
            "A4 bookkeeping assumes the stated standard local stable chart.",
            "No exact algebraic rank-one assertion or complete large factorization.",
            "No actual stable/Petri/metric ledger or finite BMY admission.",
            "No Lean source changes or Lake build.",
        ],
    }
    args.output.write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({"status": "PASS", "mw_rows": 34,
                      "non_torsion_certificates": 3,
                      "control_curve_projective_charts": 3,
                      "hashes_unchanged": True,
                      "output": str(args.output)}))


if __name__ == "__main__":
    main()
