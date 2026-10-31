#!/usr/bin/env python3
"""Regression checks for vertical localization and spectral theta bounds.

Exact finite-field graph ranks are tested independently of the genus formula.
Theta computations are high-precision floating point, not interval or Lean proofs.
No arithmetic surface is constructed by this script.
Requires: Python 3.10+, mpmath.
"""
from __future__ import annotations
from itertools import combinations, product
from pathlib import Path
import json
import mpmath as mp

mp.mp.dps = 90


def rank_mod(matrix: list[list[int]], p: int, ncols: int) -> int:
    a = [[x % p for x in row] for row in matrix]
    r = 0
    for col in range(ncols):
        pivot = next((j for j in range(r, len(a)) if a[j][col]), None)
        if pivot is None:
            continue
        a[r], a[pivot] = a[pivot], a[r]
        inv = pow(a[r][col], -1, p)
        a[r] = [(x * inv) % p for x in a[r]]
        for j in range(len(a)):
            if j != r:
                k = a[j][col]
                a[j] = [(x - k * y) % p for x, y in zip(a[j], a[r])]
        r += 1
        if r == len(a):
            break
    return r


def component_count(vertices: tuple[int, ...], edges: list[tuple[int, int]]) -> int:
    parent = {v: v for v in vertices}
    def root(v: int) -> int:
        while parent[v] != v:
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v
    for u, v in edges:
        parent[root(u)] = root(v)
    return len({root(v) for v in vertices})


def theta_unit_parameter(u: mp.mpf) -> mp.mpf:
    if u <= 0:
        raise ValueError("positive theta parameter required")
    if u < 1:
        return theta_unit_parameter(1 / u) / mp.sqrt(u)
    # For u >= 1, the omitted two-sided tail is at most
    # 2 exp(-pi*u*13^2)/(1-exp(-pi*u*27)).
    return 1 + 2 * mp.fsum(mp.exp(-mp.pi * u * n * n) for n in range(1, 13))


def h(length: mp.mpf, temperature: mp.mpf = mp.mpf(1)) -> mp.mpf:
    return mp.log(theta_unit_parameter(temperature * length * length))


def fmt(x: mp.mpf) -> str:
    return mp.nstr(x, 40)


def main() -> None:
    graphs = [
        ("one_loop_g3", [2], [(0, 0)]),
        ("separating_1_2", [1, 2], [(0, 1)]),
        ("theta_with_genus_one_component", [1, 0], [(0, 1), (0, 1), (0, 1)]),
        ("rational_bridge", [1, 0, 2], [(0, 1), (1, 2)]),
        ("rational_chain", [1, 0, 0, 2], [(0, 1), (1, 2), (2, 3)]),
        ("K4", [0, 0, 0, 0], [(i, j) for i in range(4) for j in range(i + 1, 4)]),
        ("cycle_with_two_tails", [0, 0, 1, 1], [(0, 1), (0, 1), (0, 2), (1, 3)]),
    ]
    graph_results = []
    exact_count = 0
    for name, genera, edges in graphs:
        all_v = tuple(range(len(genera)))
        full_g = sum(genera) + len(edges) - len(genera) + component_count(all_v, edges)
        for size in range(1, len(genera) + 1):
            for subset in combinations(all_v, size):
                chosen = set(subset)
                subedges = [(i, j) for i, j in edges if i in chosen and j in chosen]
                c = component_count(subset, subedges)
                b1 = len(subedges) - size + c
                gd = sum(genera[i] for i in subset) + b1
                assert 0 <= gd <= full_g
                matrix = []
                for i, j in subedges:
                    row = [0] * size
                    row[subset.index(i)] -= 1
                    row[subset.index(j)] += 1
                    matrix.append(row)
                for p in (2, 3, 5, 7):
                    rk = rank_mod(matrix, p, size)
                    assert size - rk == c
                    assert len(subedges) - rk + sum(genera[i] for i in subset) == gd
                    # Euler length, degree-one component group and degree-two index.
                    assert (c - gd) == size - len(subedges) - sum(genera[i] for i in subset)
                    assert p**c == p * p**(c - 1)
                    exact_count += 1
                graph_results.append({"graph": name, "components": list(subset), "connected_components": c,
                                      "graph_cycles": b1, "boundary_h1_dimension": gd,
                                      "degree_one_torsion_dimension": c - 1})

    theta_cases = []
    max_error = mp.mpf(0)
    for a, m, t in product(("0.1", "1", "4"), (1, 2, 5, 13), ("0.01", "0.2", "1", "4", "100")):
        a, t = mp.mpf(a), mp.mpf(t)
        primal = h(a / m, t) - h(a, t)
        dual = h(1 / a, 1 / t) - h(m / a, 1 / t)
        err = abs(primal + dual - mp.log(m))
        assert primal >= -mp.mpf("1e-75") and dual >= -mp.mpf("1e-75")
        assert err < mp.mpf("1e-75")
        max_error = max(max_error, err)
        theta_cases.append({"length": fmt(a), "index": m, "temperature": fmt(t),
                            "primal_change": fmt(primal), "dual_change": fmt(dual)})

    cochain_cases = []
    for mults, source, target, source_kernel_dim in [
        ([7], [1], [1], 0), ([7], [1], [1], 99),
        ([3, 5], [1, 2], [2, 1], 3),
        ([2, 1], [10, 1], [1, 3], 2),
        ([1, 1], [5, 7], [1, 1], 0),
        ([4, 6], [1, 1], [1, 1, 2], 4),
        ([1], [mp.mpf("0.2")], [mp.mpf("0.1"), 5], 2),
    ]:
        source = list(map(mp.mpf, source)); target = list(map(mp.mpf, target))
        r = len(mults)
        sv = [mp.mpf(mults[i]) * target[i] / source[i] for i in range(r)]
        penalty = mp.fsum(mp.log(max(mp.mpf(1), s)) for s in sv)
        z_size = mp.fsum(h(v) for v in target)
        b_size = mp.fsum(h(mp.mpf(mults[i]) * target[i]) for i in range(r))
        q_dual = mp.fsum(h(1 / v) for v in source)
        bound = z_size - b_size + q_dual + penalty
        value = mp.fsum(h(v) for v in target[r:]) + mp.log(mp.fprod(mults))
        assert value <= bound + mp.mpf("1e-75")
        old_penalty = (r + source_kernel_dim) * mp.log(max([mp.mpf(1)] + sv))
        assert penalty <= old_penalty + mp.mpf("1e-75")
        cochain_cases.append({"multipliers": mults, "source_kernel_dimension": source_kernel_dim,
                              "cohomology_size": fmt(value), "refined_bound": fmt(bound),
                              "spectral_penalty": fmt(penalty), "old_operator_penalty": fmt(old_penalty)})
    assert cochain_cases[0]["refined_bound"] == cochain_cases[1]["refined_bound"]

    results = {"status": "all_checks_passed", "scope": "finite linear algebra and numerical regressions only; not an arithmetic-surface construction or Lean certificate",
               "exact_finite_field_rank_checks": exact_count, "induced_subcurve_cases": len(graph_results),
               "theta_complement_cases": len(theta_cases), "theta_identity_max_abs_error": fmt(max_error),
               "spectral_cochain_cases": len(cochain_cases),
               "theta_tail_bound_after_Poisson_parameter_reduction": fmt(2 * mp.exp(-mp.pi * 169) / (1 - mp.exp(-mp.pi * 27))),
               "graph_cases": graph_results, "theta_cases": theta_cases, "cochain_cases": cochain_cases}
    out = Path(__file__).with_name("localization_check_results.json")
    out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({k: v for k, v in results.items() if not k.endswith("cases") or isinstance(v, int)}, indent=2))


if __name__ == "__main__":
    main()
