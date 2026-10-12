#!/usr/bin/env python3
"""Execute a bounded, deterministic prefix of the shipped norm constructor.

Prescribed prime-power chunks have certified small prime bases. This is a
partial search, not an exhaustive search for chunks, twists, or genus-3 curves.
Algebraic outputs remain pending the full stable/field/metric admission ledger.
"""
import argparse
from collections import Counter
from fractions import Fraction
from hashlib import sha256
import json
from math import ceil, gcd, isqrt, log2, prod
from pathlib import Path
import time
import sys

import design_genus3_norm_stress as design
if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(100000)

ROOT = Path(__file__).resolve().parents[1]


def small_primes(limit=5000):
    primes = []
    for n in range(2, limit+1):
        if all(n % p for p in primes if p*p <= n):
            primes.append(n)
    return primes


PRIMES = small_primes()


def factor_blocks(A, b, seconds):
    """Exact coprime blocks; unfactored residuals are explicitly uncertified."""
    known = Counter()
    residuals = []
    deadline = time.monotonic()+seconds
    for value in [A, b, A*A+b*b, A*A+9*b*b]:
        n = value
        for p in (2, 3):
            while n % p == 0:
                n //= p
                known[p] += 1
        for p in PRIMES[2:]:
            if p*p > n or time.monotonic() >= deadline:
                break
            while n % p == 0:
                n //= p
                known[p] += 1
        if n > 1:
            if n <= PRIMES[-1]**2:
                # All potential small divisors must actually have been visited.
                if time.monotonic() < deadline:
                    p = PRIMES[-1]+2
                    while p*p <= n:
                        while n % p == 0:
                            n //= p
                            known[p] += 1
                        p += 2
                    if n > 1:
                        known[n] += 1
                else:
                    residuals.append(n)
            else:
                residuals.append(n)
    blocks = [[p, e] for p, e in sorted(known.items())]
    blocks += [[n, 1] for n in residuals]
    target = A*b*(A*A+b*b)*(A*A+9*b*b)
    assert prod(n**e for n, e in blocks) == target
    assert all(gcd(x[0], y[0]) == 1
               for i, x in enumerate(blocks) for y in blocks[i+1:])
    return blocks, not residuals


def prescribed_chunks(s0, s, B, index, gamma):
    """Profile 1:1:2:2 with exact Euler-character checks at proven primes."""
    chosen, chunks = [], []
    candidates = [p for p in PRIMES if p >= 5]
    offset = (17*index) % len(candidates)
    candidates = candidates[offset:]+candidates[:offset]
    residues = [-3*s0, -s0, s0, -3*s0]
    for role, weight in enumerate([1, 1, 2, 2]):
        p = next((p for p in candidates
                  if p not in chosen and gcd(p, 6*s0*B) == 1
                  and (role < 2 or p % 4 == 1)
                  and pow(residues[role] % p, (p-1)//2, p) == 1), None)
        if p is None:
            raise ValueError("Small-prime base pool exhausted")
        exponent = max(1, ceil(float(gamma)*log2(s)*weight/(6*log2(p))))
        chosen.append(p)
        chunks.append(p**exponent)
    return chunks, chosen


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--scale-wall-seconds", type=float, default=60)
    args = parser.parse_args()
    if args.scale_wall_seconds <= 0:
        parser.error("Positive scale wall budget required")
    design.validate_design(design.MANIFEST)
    manifest = json.loads(design.MANIFEST.read_text())
    budget = manifest["finite_budgets"]
    gamma = Fraction(523, 408)
    start = time.monotonic()
    rows, scales = [], []
    first_input = None
    for cap in budget["coefficient_bit_caps"]:
        scale_start = time.monotonic()
        lower_A = 1 << max(0, cap//40-4)
        begin = len(rows)
        for index in range(budget["source_seeds_per_scale"]):
            if time.monotonic()-scale_start >= args.scale_wall_seconds:
                break
            A = lower_A+index
            b = 9*A+1
            assert gcd(A, b) == 1 and Fraction(1, 10) <= Fraction(A, b) <= Fraction(1, 9)
            r0, qalpha = design.sixth_parts(A, b)
            s0 = qalpha//12
            g = gcd(r0, s0)
            r, s = r0//g, s0//g
            B = r*r-432*s*s
            chunks, bases = prescribed_chunks(s0, s, B, index, gamma)
            U = prod(chunks)
            row = {"cap": cap, "source_index": index, "A": A, "b": b,
                   "s": s, "chunk_bases": bases, "U_chunks": chunks,
                   "planned_log_U_over_log_s": log2(U)/log2(s)}
            # V^2 <= U^2 <= 2V^2, hence the Y4 coefficient is >= s*U^4/4.
            if s*U**4 > 4*((1 << cap)-1):
                row.update(status="coefficient_capacity_exclusion", pairs_inspected=0,
                           completeness_claim=False)
                rows.append(row)
                continue
            blocks, complete = factor_blocks(A, b, budget["factorization_wall_seconds_per_seed"])
            seed = {"A": A, "b": b, "U_chunks": chunks,
                    "T0_factor_blocks": blocks, "coefficient_bit_cap": cap}
            row["input"] = seed
            row["certified_full_T0_factorization"] = complete
            if first_input is None:
                first_input = seed
            result = design.construct(seed, budget["allocations_per_seed"],
                                      budget["materialized_divisors_per_seed"], cap)
            assert sum(result.get("losses", {}).values())+len(result["seeds"]) == result["pairs_inspected"]
            row.update(result)
            rows.append(row)
        selected = rows[begin:]
        info = {"cap": cap, "sources_inspected": len(selected),
                "generator_calls": sum("input" in row for row in selected),
                "pairs_inspected": sum(row["pairs_inspected"] for row in selected),
                "algebraic_seeds": sum(len(row.get("seeds", [])) for row in selected),
                "statuses": dict(Counter(row["status"] for row in selected)),
                "losses": dict(sum((Counter(row.get("losses", {})) for row in selected), Counter())),
                "seconds": time.monotonic()-scale_start,
                "source_budget_exhausted": len(selected) == budget["source_seeds_per_scale"],
                "wall_budget_exhausted": len(selected) < budget["source_seeds_per_scale"]}
        scales.append(info)
        print(json.dumps(info), flush=True)
    total_losses = sum((Counter(row.get("losses", {})) for row in rows), Counter())
    output = {
        "kind": "executed_partial_norm_constructor_campaign",
        "execution_performed": True,
        "target_field_coefficient": "3",
        "planned_pressure_ceiling": "51/50",
        "planned_minimum_log_U_over_log_s": str(gamma),
        "scope": "128 consecutive primitive sources per bit scale; one prescribed four-prime-power profile per source; low/high diagonal divisor prefix",
        "source_rule": "A=2^max(0,floor(cap/40)-4)+index; b=9*A+1",
        "prime_base_proof": "Trial division through sqrt(p), with p<=5000; exact Euler residue filters",
        "unfactored_T0_blocks_are_partial": True,
        "scale_wall_budget_seconds": args.scale_wall_seconds,
        "manifest_budgets": budget,
        "seconds": time.monotonic()-start,
        "sources_inspected": len(rows),
        "generator_calls": sum("input" in row for row in rows),
        "pairs_inspected": sum(row["pairs_inspected"] for row in rows),
        "algebraic_seeds": sum(len(row.get("seeds", [])) for row in rows),
        "certified_stress_rows": [],
        "admission": "No seed is admitted without complete wild, stable lattice, field, metric and intrinsic-height producers",
        "complete_search": False,
        "losses": dict(total_losses),
        "scales": scales,
        "rows": rows,
        "sha256": {str(p.relative_to(ROOT)): sha256(p.read_bytes()).hexdigest()
                   for p in [Path(__file__).resolve(), Path(design.__file__).resolve(), design.MANIFEST]}
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(output, indent=2)+"\n")
    if first_input is not None:
        args.output.with_name("first_input.json").write_text(json.dumps(first_input, indent=2)+"\n")
    print("FINAL "+json.dumps({key: output[key] for key in
          ["sources_inspected", "generator_calls", "pairs_inspected", "algebraic_seeds", "seconds"]}), flush=True)


if __name__ == "__main__":
    main()
