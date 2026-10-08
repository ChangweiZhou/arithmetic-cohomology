"""Independent exact diagnostics, NOT a Lean classification or Green proof.

Recompute the claimed stable genus-three census and the seven loopless,
bridgeless core polynomials from labelled networks. No numerical sampling.
"""
import itertools as it
import json
from collections import Counter
from pathlib import Path
import sympy as sp


def connected(n, edges):
    seen = {0}
    while True:
        nxt = seen | {v for u, v in edges if u in seen} | {u for u, v in edges if v in seen}
        if nxt == seen:
            return len(seen) == n
        seen = nxt


def canonical(q, edges):
    return min((tuple(q[i] for i in p), tuple(sorted(tuple(sorted((p.index(u), p.index(v))))
        for u, v in edges))) for p in it.permutations(range(len(q))))


def census():
    types = set()
    for n in range(1, 5):
        pairs = list(it.combinations_with_replacement(range(n), 2))
        for e in range(max(1, n-1), 7):
            total_q = n+2-e
            if total_q < 0:
                continue
            qs = [q for q in it.product(range(total_q+1), repeat=n) if sum(q) == total_q]
            for edges in it.combinations_with_replacement(pairs, e):
                if not connected(n, edges):
                    continue
                val = [sum((u == v)+(w == v) for u, w in edges) for v in range(n)]
                for q in qs:
                    if all(2*q[v]-2+val[v] > 0 for v in range(n)):
                        types.add(canonical(q, edges))
    counts = Counter(len(edges) for _, edges in types)
    assert len(types) == 41 and dict(counts) == {1: 2, 2: 5, 3: 9, 4: 12, 5: 8, 6: 5}
    return types, counts


def contract(q, edges):
    q, edges = list(q), list(edges)
    while True:
        loop = next((i for i, (u, v) in enumerate(edges) if u == v), None)
        if loop is not None:
            u, _ = edges.pop(loop)
            q[u] += 1
            continue
        bridge = next((i for i in range(len(edges)) if not connected(len(q), edges[:i]+edges[i+1:])), None)
        if bridge is None:
            return canonical(q, edges)
        u, v = edges.pop(bridge)
        q[u] += q[v]
        q.pop(v)
        edges = [(u if a == v else a, u if b == v else b) for a, b in edges]
        edges = [tuple(sorted((a-(a > v), b-(b > v)))) for a, b in edges]


CORES = [
    ("two_parallel", (1, 1), [(0, 1)]*2),
    ("three_parallel", (0, 1), [(0, 1)]*3),
    ("four_parallel", (0, 0), [(0, 1)]*4),
    ("one_doubled_triangle", (0, 0, 1), [(0, 1), (0, 1), (0, 2), (1, 2)]),
    ("two_doubled_triangle", (0, 0, 0), [(0, 1), (0, 1), (0, 2), (0, 2), (1, 2)]),
    ("opposite_doubled_cycle", (0, 0, 0, 0), [(0, 1), (0, 1), (1, 2), (0, 3), (2, 3), (2, 3)]),
    ("K4", (0, 0, 0, 0), list(it.combinations(range(4), 2))),
]


def components(n, edges):
    groups = [{v} for v in range(n)]
    for u, v in edges:
        a = next(g for g in groups if u in g)
        b = next(g for g in groups if v in g)
        if a is not b:
            groups.remove(a)
            groups.remove(b)
            groups.append(a | b)
    return groups


def polynomial_record(p, lengths):
    poly = sp.Poly(sp.expand(p), *lengths)
    return [{"powers": list(m), "coefficient": str(c)} for m, c in poly.terms()]


def verify_core(name, q, edges):
    n, m = len(q), len(edges)
    lengths = sp.symbols(f"l0:{m}", positive=True)
    D = sum(sp.prod(lengths[j] for j in range(m) if j not in T)
            for T in it.combinations(range(m), n-1)
            if connected(n, [edges[i] for i in T]))
    forests = [(T, components(n, [edges[i] for i in T]))
               for T in it.combinations(range(m), n-2)]
    Fmatrix = [[sp.Integer(0) for _ in range(n)] for _ in range(n)]
    for u, v in it.combinations(range(n), 2):
        F = sum(sp.prod(lengths[j] for j in range(m) if j not in T)
                for T, groups in forests if len(groups) == 2
                and not any(u in g and v in g for g in groups))
        Fmatrix[u][v] = Fmatrix[v][u] = F
    # Independently prove the candidate Green matrix is the grounded inverse
    # by multiplication, clearing the positive common denominator P*D.
    L = sp.zeros(n)
    for (u, v), ell in zip(edges, lengths):
        L[u, u] += 1/ell
        L[v, v] += 1/ell
        L[u, v] -= 1/ell
        L[v, u] -= 1/ell
    P = sp.prod(lengths)
    Lscaled = L[1:, 1:].applyfunc(lambda entry: sp.expand(P*entry))
    Gnumerator = sp.Matrix(n-1, n-1, lambda u, v:
        (Fmatrix[0][u+1]+Fmatrix[0][v+1]-Fmatrix[u+1][v+1])/2)
    product = Lscaled*Gnumerator-P*D*sp.eye(n-1)
    assert all(sp.expand(entry) == 0 for entry in product)
    kappa = [2*q[v]-2+sum((a == v)+(b == v) for a, b in edges) for v in range(n)]
    assert sum(kappa) == 4 and min(kappa) > 0
    theta_numerator = sum(kappa[u]*kappa[v]*Fmatrix[u][v]
                          for u in range(n) for v in range(n))
    # Algebraically clear the edge-integral expression before expansion.
    # 18*D*I = 4*sum((3*(F_up-F_vp)^2+(ell*D-F_uv)^2)/ell)/D
    #           + 3*theta_numerator - 4*sum(ell)*D.
    edge_sum = sp.Integer(0)
    for (u, v), ell in zip(edges, lengths):
        numerator = sp.expand(3*(Fmatrix[u][0]-Fmatrix[v][0])**2+(ell*D-Fmatrix[u][v])**2)
        quotient, remainder = sp.div(numerator, ell, *lengths)
        assert remainder == 0
        edge_sum += quotient
    H, remainder = sp.div(sp.expand(4*edge_sum), D, *lengths)
    assert remainder == 0
    H = sp.expand(H+3*theta_numerator-4*sum(lengths)*D)
    U = sp.expand(6*sum(lengths)*D-H)
    print(name, "upper certificate", sp.factor(U), flush=True)
    assert sp.Poly(H, *lengths).total_degree() == sp.Poly(D, *lengths).total_degree()+1
    assert all(c > 0 for c in sp.Poly(H, *lengths).coeffs())
    if name == "two_parallel":
        certificate = 6*(lengths[0]-lengths[1])**2
    elif name == "one_doubled_triangle":
        certificate = 6*(lengths[0]+lengths[1])*(lengths[2]-lengths[3])**2
    elif name == "opposite_doubled_cycle":
        certificate = 6*(lengths[0]+lengths[1])*(lengths[4]+lengths[5])*(lengths[2]-lengths[3])**2
    else:
        certificate = sp.Integer(0)
    remainder = sp.expand(U-certificate)
    assert all(c >= 0 for c in sp.Poly(remainder, *lengths).coeffs())
    print(name, "PASS", "H terms", len(sp.Poly(H, *lengths).terms()), flush=True)
    return {"name": name, "genera": q, "edges": edges,
            "D": polynomial_record(D, lengths), "H": polynomial_record(H, lengths),
            "U": polynomial_record(U, lengths), "U_square_term": str(certificate),
            "U_nonnegative_remainder": polynomial_record(remainder, lengths)}


if __name__ == "__main__":
    types, counts = census()
    reduced = Counter(contract(q, edges) for q, edges in types)
    assert reduced.pop(((3,), ())) == 19
    assert set(reduced) == {canonical(q, edges) for _, q, edges in CORES}
    assert sum(reduced.values()) == 22
    print("41-type census and seven-core reduction PASS", dict(sorted(counts.items())), flush=True)
    certificates = [verify_core(*core) for core in CORES]
    Path(__file__).with_name("CORE_DIAGNOSTICS.json").write_text(json.dumps({
        "scope": "Exact Python/SymPy diagnostic; not a Lean universal theorem",
        "census": dict(sorted(counts.items())), "cores": certificates}, indent=2)+"\n")
