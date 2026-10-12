#!/usr/bin/env python3
"""Validate the design, or explicitly construct algebraic seeds for a future run.

The default operation never enumerates curves. --construct requires a seed
file. Neither operation computes stable models, periods, field discriminants,
stress scores, or admissions. Integer identities validate emitted seeds only.
"""

import argparse
from collections import Counter
from fractions import Fraction
from itertools import product
import json
import sys
from math import gcd, isqrt, prod
from pathlib import Path


MANIFEST = Path(__file__).resolve().parents[1] / "docs/Parshin/STRESS_TEST_CAMPAIGN_2026-10-11.json"


def sixth_parts(x, y):
    """Return p,q with (x+y*sqrt(3))**6 = p+q*sqrt(3)."""
    p = x**6 + 45*x**4*y**2 + 135*x**2*y**4 + 27*y**6
    q = 6*x*y*(x*x+y*y)*(x*x+9*y*y)
    return p, q


def fourth_root(n):
    if n <= 0:
        return None
    root = isqrt(isqrt(n))
    return root if root**4 == n else None


def remove_exceptional_part(n):
    n = abs(n)
    if not n:
        return 0
    for prime in (2, 3):
        while n % prime == 0:
            n //= prime
    return n


def exact_integer(value, label):
    if type(value) is not int:
        raise ValueError(label + " must be an integer")
    return value


def block_divisors(blocks, target, divisor_budget):
    """Exact blocks give a safe subset; completeness needs certified primes."""
    bases = [exact_integer(base, "factor base") for base, _ in blocks]
    exponents = [exact_integer(exponent, "factor exponent") for _, exponent in blocks]
    if any(base < 2 for base in bases) or any(e < 1 for e in exponents):
        raise ValueError("Factor blocks need bases >=2 and positive exponents")
    if prod(e+1 for e in exponents) > divisor_budget:
        return None
    if any(gcd(x, y) != 1 for i, x in enumerate(bases) for y in bases[i+1:]):
        raise ValueError("Factor blocks must be pairwise coprime")
    if any(base > target or (base.bit_length()-1)*e > target.bit_length()
           for base, e in zip(bases, exponents)):
        raise ValueError("Factor blocks exceed T0")
    if prod(base**e for base, e in zip(bases, exponents)) != target:
        raise ValueError("Factor block product differs from T0")
    return sorted(prod(base**e for base, e in zip(bases, powers))
                  for powers in product(*(range(e+1) for e in exponents)))


def diagonal_pairs(divisors):
    """Visit both divisor extremes and both coordinates within finite budgets."""
    ordered = []
    low, high = 0, len(divisors)-1
    while low <= high:
        ordered.append(divisors[low])
        if low < high:
            ordered.append(divisors[high])
        low, high = low+1, high-1
    count = len(ordered)
    for diagonal in range(2*count-1):
        for i in range(max(0, diagonal-count+1), min(count-1, diagonal)+1):
            yield ordered[i], ordered[diagonal-i]


def validate_design(path):
    data = json.loads(path.read_text())
    if data["purpose"] != "design_only" or data["execution_performed"]:
        raise ValueError("Expected a design-only manifest")
    if data["target"]["kind"] != "full_stable_thickness":
        raise ValueError("Reduced nodes are a different target")
    if Fraction(data["target"]["field_coefficient"]) != 3:
        raise ValueError("This pressure table is calibrated at beta=3")
    for row in data["planned_pressure"]:
        ratio = Fraction(row["ratio_ceiling"])
        scale = Fraction(row["minimum_log_U_over_log_s"])
        if scale != Fraction(25, 16)/ratio - Fraction(1, 4):
            raise ValueError("Inconsistent denominator-budget pressure scale")
    budgets = data["finite_budgets"]
    if any(budgets[key] < 1 for key in
           ("source_seeds_per_scale", "allocations_per_seed", "materialized_divisors_per_seed",
            "frontier_rows_per_scale", "intrinsic_height_bins_required")):
        raise ValueError("Finite budgets must be positive")
    if data["admission"]["construction_milestone_completes_stress"]:
        raise ValueError("Milestones cannot substitute for near-critical rows")
    if data["constructor"]["chunk_log_weights"] != [1, 1, 2, 2]:
        raise ValueError("Expected the declared four-channel capacity profile")
    constructor = data["constructor"]
    if (constructor["alpha_ratio"] != ["1/10", "1/9"]
            or constructor["a_square_ratio"] != ["1", "2"]
            or constructor["kappa"] != [-1]):
        raise ValueError("Generator requires its declared compact box and sign")
    if not all(data["admission"][key] for key in
               ("uniform_constants_required", "require_complete_different",
                "require_actual_stable_lattices", "require_all_embeddings")):
        raise ValueError("Admission requires the complete invariant ledger")
    return {"status": "design_validated", "curve_enumeration": False,
            "stress_execution": False, "manifest": str(path)}


def construct(seed, allocation_budget, divisor_budget, coefficient_bit_cap):
    """Finite allocations for one externally supplied source and four chunks."""
    A, b = exact_integer(seed["A"], "A"), exact_integer(seed["b"], "b")
    chunks = [exact_integer(x, "chunk") for x in seed["U_chunks"]]
    if any(abs(x).bit_length() > coefficient_bit_cap for x in (A, b, *chunks)):
        raise ValueError("Source input exceeds the coefficient bit cap")
    if A <= 0 or b <= 0 or gcd(A, b) != 1:
        raise ValueError("A,b must be positive and coprime")
    if not Fraction(1, 10) <= Fraction(A, b) <= Fraction(1, 9):
        raise ValueError("Source is outside the declared compact box")
    if len(chunks) != 4 or any(x <= 1 for x in chunks):
        raise ValueError("Supply four nontrivial moving chunks")
    if any(gcd(x, y) != 1 for i, x in enumerate(chunks) for y in chunks[i+1:]):
        raise ValueError("Chunks must be pairwise coprime")
    U = prod(chunks)
    r0, qalpha = sixth_parts(A, b)
    if qalpha % 12:
        raise ValueError("Nonintegral source denominator")
    s0 = qalpha // 12
    T0 = 2*s0
    if gcd(U, 6*T0) != 1:
        raise ValueError("Contact chunks must avoid 6*T0")
    common = gcd(r0, s0)
    if 54 % common:
        raise ValueError("Source has an unpriced normalization factor")
    r, s = r0//common, s0//common
    Bnorm = r*r - 432*s*s
    if Bnorm*common**2 != (A*A-3*b*b)**6:
        raise ValueError("Source norm identity failed")
    divisors = block_divisors(seed["T0_factor_blocks"], T0, divisor_budget)
    if divisors is None:
        return {"status": "divisor_budget_exhausted", "pairs_inspected": 0,
                "seeds": [], "completeness_claim": False}
    UC, UD, UE, UF = chunks
    checked, rows, losses = 0, [], Counter()
    for C0, D0 in diagonal_pairs(divisors):
        if checked == allocation_budget:
            return {"status": "allocation_budget_exhausted",
                    "pairs_inspected": checked, "seeds": rows,
                    "losses": dict(losses),
                    "completeness_claim": False}
        checked += 1
        if T0 % (C0*D0):
            losses["coefficient_product_not_divisor"] += 1
            continue
        C, D = C0*UC**4, D0*UD**4
        E, F = C*C+D*D, C*C+9*D*D
        if E % UE**4 or F % UF**4:
            losses["quadratic_chunk_divisibility"] += 1
            continue
        E0, F0 = E//UE**4, F//UF**4
        if C0*D0*E0*F0 != T0:
            losses["coefficient_product_mismatch"] += 1
            continue
        # kappa=-1 in the declared real box; C,D have the same sign.
        pdelta, qdelta = sixth_parts(C, D)
        if qdelta != qalpha*U**4:
            raise ValueError("Allocation anti-invariant identity failed")
        numerator = r0*U**4 - pdelta
        if numerator <= 0 or numerator % s0:
            losses["nonpositive_or_nonintegral_V_fourth"] += 1
            continue
        V = fourth_root(numerator//s0)
        if V is None or gcd(U, V) != 1 or not V <= U or U*U > 2*V*V:
            losses["V_fourth_or_primitive_or_compact_gate"] += 1
            continue
        if remove_exceptional_part(gcd(U*V, s*Bnorm)) != 1:
            losses["lost_primitive_contact"] += 1
            continue
        Pnorm = (s*V**4-r*U**4)**2 - 432*s*s*U**8
        if not Pnorm or Pnorm*common**2 != (C*C-3*D*D)**6:
            raise ValueError("Recovered curve norm identity failed")
        if remove_exceptional_part(gcd(Bnorm, Pnorm)) != 1:
            losses["support_B_P_intersection"] += 1
            continue  # The initial atlas excludes the three-cusp corner.
        quartic = {
            "X4": -s*U**4, "X3Z": 8*s*U**4,
            "X2Z2": s*V**4-r*U**4, "XY2Z": -2*s*V**4,
            "XZ3": 16*s*U**4, "Y4": s*V**4, "Z4": 4*s*U**4
        }
        content = gcd(*quartic.values())
        primitive = {m: c//content for m, c in quartic.items()}
        if max(abs(c).bit_length() for c in primitive.values()) > coefficient_bit_cap:
            losses["coefficient_bit_cap"] += 1
            continue
        rows.append({
            "status": "algebraic_seed_only",
            "A": A, "b": b, "C": C, "D": D,
            "U": U, "V": V, "r": r, "s": s,
            "B": Bnorm, "P": Pnorm, "normalization_factor": common,
            "quartic_content": content,
            "primitive_quartic": primitive,
            "coefficient_bit_cap": coefficient_bit_cap,
            "pending": ["wild_neighborhood", "stable_lattices",
                        "actual_field", "metric_bounds", "intrinsic_height"]
        })
    return {"status": "finite_allocations_finished", "pairs_inspected": checked,
            "losses": dict(losses),
            "seeds": rows, "completeness_claim": False,
            "scope": "supplied factor blocks and prescribed chunk allocation only"}


def main():
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(100000)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--manifest", type=Path, default=MANIFEST)
    parser.add_argument("--construct", action="store_true",
                        help="Explicitly enumerate algebraic seeds for future execution")
    parser.add_argument("--seed-file", type=Path)
    args = parser.parse_args()
    design = validate_design(args.manifest)
    if not args.construct:
        if args.seed_file:
            parser.error("--seed-file requires --construct")
        print(json.dumps(design, indent=2))
        return
    if args.seed_file is None:
        parser.error("--construct requires --seed-file")
    config = json.loads(args.manifest.read_text())
    seed = json.loads(args.seed_file.read_text())
    caps = config["finite_budgets"]["coefficient_bit_caps"]
    cap = exact_integer(seed.get("coefficient_bit_cap", max(caps)), "coefficient bit cap")
    if cap not in caps:
        parser.error("coefficient_bit_cap must be a manifest scale")
    result = construct(seed, config["finite_budgets"]["allocations_per_seed"],
                       config["finite_budgets"]["materialized_divisors_per_seed"], cap)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
