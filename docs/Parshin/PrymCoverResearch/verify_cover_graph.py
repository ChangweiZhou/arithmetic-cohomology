"""Exact arithmetic checks for the maximal mod-2 cover research note.

This is a reproducible SymPy calculation, not a Lean formalization.
Run: python verify_cover_graph.py
"""

import json
from pathlib import Path
import sympy as S


def text(x):
    return str(S.simplify(x))


def check_complete_bipartite(m, n):
    """Unit edge lengths. Invert a grounded Laplacian over Q."""
    vertices = m + n
    lap = S.zeros(vertices)
    edges = [(a, m + b) for a in range(m) for b in range(n)]
    for a, b in edges:
        lap[a, a] += 1
        lap[b, b] += 1
        lap[a, b] -= 1
        lap[b, a] -= 1
    ground = vertices - 1
    inv = lap[:ground, :ground].inv()

    def resistance(a, b):
        v = S.zeros(ground, 1)
        if a != ground:
            v[a] += 1
        if b != ground:
            v[b] -= 1
        return (v.T * inv * v)[0]

    expected = S.Rational(m + n - 1, m * n)
    assert all(resistance(a, b) == expected for a, b in edges)
    x, y, u = S.Rational(n - 1, m * n), S.Rational(1, m), expected
    assert n * x == (n - 1) * y
    assert m * y == (m - 1) * x + u
    assert n * u - (n - 1) * y == 1
    assert u + (m - 1) * x == 1
    assert lap[:ground, :ground].det() == m ** (n - 1) * n ** (m - 1)
    # Integrate (d/dx r(x,y))^2 on each edge, y a vertex.
    # r(x,y) is the endpoint interpolation plus
    # x(1-x)(1-r(a,b)); the mixed term integrates to zero.
    tau = sum(
        (resistance(a, 0) - resistance(b, 0)) ** 2
        + (1 - resistance(a, b)) ** 2 / 3
        for a, b in edges
    ) / 4
    return lap, resistance, S.simplify(tau), expected


def main():
    # All 64 characters of (Z/2)^6. This checks only its regular lattice.
    hadamard = S.Matrix(64, 64, lambda a, b: (-1) ** ((int(a) & int(b)).bit_count()))
    assert hadamard * hadamard.T == 64 * S.eye(64)
    assert abs(hadamard.det()) == 2 ** 192

    m, n = 16, 4
    lap, resistance, tau, edge_r = check_complete_bipartite(m, n)
    q = [1] * m + [17] * n
    edges = m * n
    cycles = edges - (m + n) + 1
    genus = cycles + sum(q)
    canonical = [lap[v, v] - 2 + 2 * q[v] for v in range(m + n)]
    assert sum(canonical) == 2 * genus - 2
    theta = sum(
        canonical[a] * canonical[b] * resistance(a, b)
        for a in range(m + n) for b in range(m + n)
    )
    epsilon = S.Rational(4 * genus - 4, genus) * tau + theta / (2 * genus)
    phi = S.Rational(5 * genus - 2, genus) * tau + theta / (4 * genus) - S.Rational(edges, 4)
    graph_lambda = (S.Rational(3 * genus - 3, 4 * genus + 2) * tau
                    + theta / (16 * genus + 8)
                    + S.Rational((genus + 1) * edges, 16 * genus + 8))
    # Push-forward probability mass on the base interval [0,ell].
    mass_left = S.Rational(m, genus)
    mass_right = S.Rational(17 * n, genus)
    mass_edge = S.Rational(edges, genus) * (1 - edge_r)
    assert mass_left + mass_right + mass_edge == 1
    rho_left = mass_left - S.Rational(1, 3)
    rho_right = mass_right - S.Rational(2, 3)
    assert rho_left + rho_right + mass_edge == 0
    ell = S.symbols("ell", positive=True)
    x = S.symbols("x", real=True)
    gradient = -rho_left - mass_edge * x / ell
    # Delta u = -u'' dx - u'(0) delta_0 + u'(ell) delta_ell.
    assert -gradient.subs(x, 0) == rho_left
    assert gradient.subs(x, ell) == rho_right
    assert -S.diff(gradient, x) == mass_edge / ell
    energy = S.integrate(gradient ** 2, (x, 0, ell))
    assert energy == S.Rational(21, 1849) * ell
    assert cycles == 45 and genus == 129
    assert tau == S.Rational(107, 32)
    assert theta == 12672
    assert epsilon == S.Rational(8048, 129)
    base_delta_slope = S.Rational(8, 3)
    cover_delta_slope = S.simplify(edges + epsilon)
    delta_defect_slope = S.simplify(cover_delta_slope - 64 * base_delta_slope)
    assert cover_delta_slope == S.Rational(16304, 129)
    assert delta_defect_slope == -S.Rational(1904, 43)
    # Independent closed resistance formulas verify tau and theta.
    assert all(resistance(a, a) == 0 for a in range(m + n))
    assert all(resistance(a, b) == S.Rational(2, n)
               for a in range(m) for b in range(m) if a != b)
    assert all(resistance(a, b) == S.Rational(2, m)
               for a in range(m, m + n) for b in range(m, m + n) if a != b)
    closed_theta = (m * (m - 1) * 4 ** 2 * S.Rational(2, n)
                    + n * (n - 1) * 48 ** 2 * S.Rational(2, m)
                    + 2 * m * n * 4 * 48 * edge_r)
    assert theta == closed_theta

    general = []
    for g in range(2, 10):
        roots = 4 ** g - 1
        r = S.Rational(g * (g - 1), 2)
        target = 3 * (g - 1)
        assert target / r * g == 6
        general.append({"g": g, "roots": roots, "cover_genus": 4 ** g * (g - 1) + 1,
                        "lambda_coefficient": 7 * roots,
                        "delta0_coefficient": -(10 * 4 ** (g - 2) - 1)})

    # General one-separating-node formula, positive component genera.
    h, k = S.symbols("h k", positive=True)
    # Treat m=4^k, n=4^h as independent positive parameters for algebraic checks.
    a, b = S.symbols("m n", positive=True)
    cover_genus = a * b * (h + k - 1) + 1
    left = a * (b * (h - 1) + 1) / cover_genus
    right = b * (a * (k - 1) + 1) / cover_genus
    interior = (a - 1) * (b - 1) / cover_genus
    assert S.simplify(left + right + interior) == 1
    alpha = left - h / (h + k)
    beta = right - k / (h + k)
    assert S.simplify(alpha + beta + interior) == 0
    general_energy_coefficient = S.simplify((alpha ** 2 - alpha * beta + beta ** 2) / 3)
    assert general_energy_coefficient.subs({a: 16, b: 4, h: 1, k: 2}) == S.Rational(21, 1849)

    # Irreducible one-node base: two genus-49 components joined by 32 edges.
    banana_edges = 32
    banana_length = S.Rational(1, 2) * ell
    banana_lap = S.Matrix([[1, -1], [-1, 1]]) * banana_edges / banana_length
    banana_r = 1 / banana_lap[0, 0]
    assert banana_r == ell / 64
    banana_genus = 2 * 49 + banana_edges - 1
    assert banana_genus == 129
    banana_tau = banana_edges * (
        banana_r ** 2 / banana_length
        + (banana_length - banana_r) ** 2 / (3 * banana_length)) / 4
    banana_theta = 2 * 128 ** 2 * banana_r
    banana_epsilon = S.Rational(512, 129) * banana_tau + banana_theta / 258
    assert banana_tau == S.Rational(241, 192) * ell
    assert banana_epsilon == S.Rational(2696, 387) * ell
    ns_base_delta = S.Rational(11, 9)
    ns_cover_delta = S.Rational(16) + banana_epsilon / ell
    ns_defect = S.simplify(ns_cover_delta - 64 * ns_base_delta)
    assert ns_defect == -S.Rational(2376, 43)
    ns_rho_atom = S.Rational(98, 129) - S.Rational(2, 3)
    ns_rho_density = S.Rational(31, 129) / ell - 1 / (3 * ell)
    ns_gradient = S.Rational(4, 43) * (x / ell - S.Rational(1, 2))
    assert ns_gradient.subs(x, ell) - ns_gradient.subs(x, 0) == ns_rho_atom
    assert -S.diff(ns_gradient, x) == ns_rho_density
    assert S.integrate(ns_gradient, (x, 0, ell)) == 0
    ns_energy = S.integrate(ns_gradient ** 2, (x, 0, ell))
    assert ns_energy == S.Rational(4, 5547) * ell

    result = {
        "status": "exact symbolic verification; not Lean",
        "character_regular_lattice_index": str(2 ** 192),
        "character_regular_lattice_index_power_of_two": 192,
        "separating_1_plus_2": {
            "cover_degree": 64, "cover_genus": genus, "graph": "K_16,4",
            "component_genera": {"16_left": 1, "4_right": 17},
            "toric_cycles": cycles, "branch_length": "ell",
            "edge_effective_resistance": text(edge_r * ell),
            "spanning_trees": str(16 ** 3 * 4 ** 15),
            "push_probability": {"left_atom": text(mass_left), "right_atom": text(mass_right),
                                 "interval_density": text(mass_edge / ell)},
            "measure_difference": {"left_atom": text(rho_left), "right_atom": text(rho_right),
                                   "interval_density": text(mass_edge / ell)},
            "base_potential_gradient": text(gradient),
            "base_energy": text(energy),
            "cover_normalized_measure_energy": text(energy / 64),
            "cover_invariants": {"tau": text(tau * ell), "theta": text(theta * ell),
                                  "epsilon": text(epsilon * ell), "phi": text(phi * ell),
                                  "lambda": text(graph_lambda * ell)},
            "base_invariants": {"tau": "ell/4", "theta": "6*ell", "epsilon": "5*ell/3",
                                 "phi": "4*ell/3", "lambda": "2*ell/7"},
            "de_jong_delta_asymptotic": {
                "parameter": "L=log(1/abs(t)), every node xy=t",
                "base_linear_coefficient": text(base_delta_slope),
                "cover_linear_coefficient": text(cover_delta_slope),
                "cover_log_L_coefficient": -6 * cycles,
                "cover_minus_64_base_linear_coefficient": text(delta_defect_slope),
                "cover_minus_64_base_log_L_coefficient": -6 * cycles,
                "full_source_Sym2_log_determinant_norm_coefficient": text(S.Rational(3 * cycles, 2)),
                "status": "deduction from the cited degeneration theorem, conditional on the stated cover model",
            },
        },
        "all_genus_class_checks": general,
        "irreducible_one_node": {
            "cover_degree": 64, "cover_genus": banana_genus,
            "graph": "2 vertices of genus 49, 32 parallel edges",
            "edge_length": text(banana_length), "graph_cycles": 31,
            "effective_resistance_between_vertices": text(banana_r),
            "tau": text(banana_tau), "theta": text(banana_theta),
            "epsilon": text(banana_epsilon),
            "pushed_admissible_mass": {"vertex_atom": "98/129", "edge_density": "31/(129*ell)"},
            "measure_difference": {"vertex_atom": text(ns_rho_atom), "edge_density": text(ns_rho_density)},
            "base_energy": text(ns_energy), "cover_normalized_measure_energy": text(ns_energy / 64),
            "delta_defect_linear_coefficient": text(ns_defect),
            "delta_defect_log_L_coefficient": -6 * 31 + 64 * 6,
            "Quillen_defect_linear_coefficient": text(ns_defect / 12),
            "geometric_condition": "admissible mod-2 cover after t=u^2; slopes expressed relative to original t",
            "limitation": "No root-frame source asymptotic inferred here without the ramified boundary lattice comparison.",
        },
        "general_separating_energy_coefficient": text(general_energy_coefficient),
        "limitations": [
            "No integral cohomology lattice index inferred from the character matrix.",
            "No actual Quillen anomaly identified with this graph energy.",
            "No arithmetic BMY upper bound proved.",
        ],
    }
    output = Path(__file__).with_name("cover_graph_checks.json")
    output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
