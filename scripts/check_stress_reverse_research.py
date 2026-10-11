#!/usr/bin/env python3
"""Replay the finite search and check the exact algebra behind the reverse report.

Requires SymPy for symbolic identities. This is a computational research receipt,
not a Lean certificate, a stable-model construction, or a metric computation.
"""
import argparse
import hashlib
import json
from fractions import Fraction
from math import gcd, prod
from pathlib import Path
import subprocess
import sys
import tempfile

import sympy as sp

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "docs/Parshin/sources/stress_reverse_20261011"


def verify_primes(certificates):
    """Check recursive Lucas certificates, without probable-prime assumptions."""
    proved = set()
    for p in sorted(map(int, certificates)):
        certificate = certificates[str(p)]
        assert certificate["prime"] == p
        if p == 2:
            assert certificate["base_case"] is True
        else:
            factors = {int(q): e for q, e in certificate["minus_one_factors"].items()}
            assert all(q in proved and e > 0 for q, e in factors.items())
            assert prod(q**e for q, e in factors.items()) == p - 1
            a = certificate["witness"]
            assert pow(a, p - 1, p) == 1
            assert all(gcd(pow(a, (p - 1)//q, p) - 1, p) == 1 for q in factors)
        proved.add(p)
    return proved


def symbolic_checks():
    x, c = sp.symbols("x c")
    N = x**6 + 45*x**4 + 135*x**2 + 27
    Q = x*(x**2 + 1)*(x**2 + 9)
    numerator = c*Q - 2*N
    assert sp.expand(sp.diff(N, x)*Q - N*sp.diff(Q, x) - (x*x-3)**5) == 0
    assert sp.resultant(N, Q, x) == 2**24 * 3**9
    assert sp.resultant(numerator, Q, x) == -2**29 * 3**9
    assert sp.expand(sp.discriminant(numerator, x) - 2**16*3**6*(c*c-432)**5) == 0
    assert sp.expand(sp.resultant(numerator, sp.diff(numerator, x), x)
                     - 2**17*3**6*(c*c-432)**5) == 0
    f = x**4 - 8*x**3 + c*x*x - 16*x - 4
    assert sp.expand(sp.discriminant(f, x) + 64*(c*c-432)**2) == 0
    A, b = sp.symbols("A b")
    real = A**6 + 45*A**4*b*b + 135*A*A*b**4 + 27*b**6
    source = A*b*(A*A+b*b)*(A*A+9*b*b)
    assert sp.expand(real*real - 108*source*source - (A*A-3*b*b)**6) == 0
    # Exact eliminations of the radical inequalities; these do not prove abc or RH.
    t, u, h = sp.symbols("t u h")
    eps = sp.symbols("eps")
    lhs = (4-eps)*(t/6 + 2*u/3 - h) - (t-6*h+u)
    rhs = ((5-2*eps)/3)*u - ((2+eps)/6)*t + (2+eps)*h
    assert sp.expand(lhs-rhs) == 0
    degree_difference = 4*(t+4*u-6*h)/6 + 1 - (t-6*h+u)
    assert sp.expand(6*degree_difference-(10*u-2*t+12*h+6)) == 0
    assert -2*4 + 12*(4-1) == 2*15 - 2
    return 10


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    files = [SOURCE / name for name in
             ("search_norm_seeds.py", "bounded_search.json", "REVERSE_PROOF.txt",
              "ACTUAL_CURVE_AND_SEARCH.txt", "INDEPENDENT_REVIEW.txt")]
    files.append(Path(__file__).resolve())
    files.extend(ROOT / "docs/Parshin" / name for name in
                 ("STRESS_REVERSE_OBSTRUCTION_2026-10-11.txt",
                  "STRESS_TEST_CONSTRUCTION_2026-10-11.md"))
    before = {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest() for p in files}
    identities = symbolic_checks()
    with tempfile.TemporaryDirectory(prefix="stress-reverse-") as temporary:
        output = Path(temporary) / "replayed.json"
        replay = subprocess.run([sys.executable, str(SOURCE / "search_norm_seeds.py"),
                                 "--output", str(output)], capture_output=True, text=True)
        assert replay.returncode == 0, replay.stderr
        actual = json.loads(output.read_text())
    archived = json.loads((SOURCE / "bounded_search.json").read_text())
    actual.pop("search_seconds")
    archived.pop("search_seconds")
    assert actual == archived, "The replay disagrees with the archived exact records"
    rows = actual["rows"]
    assert len(rows) == 128
    assert sum(row["pairs_inspected"] for row in rows) == 524288
    assert sum(row["fourth_U_hits"] for row in rows) == 0
    assert actual["passing_four_chunk_norm_seeds"] == []
    assert all(row["status"] == "allocation_budget_exhausted" and not row["complete_in_box"]
               for row in rows)
    proved = verify_primes(actual["prime_certificates"])
    control = actual["fallback"]
    factors = control["factors"]
    for name, n in (("u", 49), ("v", 36), ("s", 134685), ("B", control["B"]),
                    ("P", control["P"])):
        assert prod(int(p)**e for p, e in factors[name].items()) == n
        assert all(int(p) in proved for p in factors[name])
    assert gcd(*control["primitive_quartic"].values()) == 1
    assert Fraction(control["a"]) == Fraction(49, 36)
    assert Fraction(control["c"]) == Fraction(7619144, 134685)
    assert control["B"] != 0 and control["P"] != 0
    assert control["stress_admitted"] is False
    r, s, u, v = 7619144, 134685, 49, 36
    assert r*r-432*s*s == control["B"]
    assert (s*v*v-r*u*u)**2-432*s*s*u**4 == control["P"]
    # Independent exact binary-discriminant specialization for the actual curve.
    x = sp.symbols("x")
    f = x**4 - 8*x**3 + sp.Rational(r, s)*x*x - 16*x - 4
    assert sp.discriminant(f, x) != 0
    assert sp.discriminant(f - sp.Rational(v*v, u*u)*x*x, x) != 0
    after = {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest() for p in files}
    assert before == after, "Frozen research inputs changed during verification"
    receipt = {
        "status": "PASS",
        "kind": "exact_symbolic_and_integer_research_checks_not_Lean",
        "sources": 128,
        "pairs_inspected": 524288,
        "seeds_found": 0,
        "search_exhaustive": False,
        "symbolic_identity_checks": identities,
        "recursive_prime_certificates": len(proved),
        "curve_smoothness_binary_discriminants": True,
        "full_thickness_retained": True,
        "field_coefficient": 3,
        "stress_admitted": False,
        "unconditional_all_integer_exclusion": False,
        "uniform_integer_bound_requires_abc": True,
        "RH_and_Faltings_are_standard_math_inputs_not_kernel_verified": True,
        "wild_stable_models_and_metrics_verified": False,
        "focused_Lean_build": "not needed; no Lean source changed",
        "full_Lake_build": "not run",
        "frozen_sha256": before,
    }
    args.output.write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({k: receipt[k] for k in ("status", "pairs_inspected", "seeds_found",
                                            "recursive_prime_certificates", "stress_admitted")}))


if __name__ == "__main__":
    main()
