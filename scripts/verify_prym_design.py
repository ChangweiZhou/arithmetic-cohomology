#!/usr/bin/env python3
"""Exact supplementary checks; Lean receipts remain the formal proof gate."""
import itertools
import json
from collections import Counter
from fractions import Fraction

V = set(range(8))
pairs = []
for I in itertools.combinations(range(8), 2):
    for J in itertools.combinations(range(8), 4):
        if 0 not in J or len(set(I) & set(J)) != 1:
            continue
        a = next(iter(set(I) & set(J)))
        b = next(iter(set(I) - set(J)))
        leaves_a = sorted(set(J) - {a})
        leaves_b = sorted(V - set(J) - {b})
        oriented = [(b, a)] + [(b, c) for c in leaves_a] + [(a, c) for c in leaves_b]
        edges = {tuple(sorted(e)) for e in oriented}
        assert len(edges) == 7
        degrees = Counter(x for e in edges for x in e)
        assert sorted(degrees.values()) == [1] * 6 + [4, 4]
        visited = {a}
        while True:
            more = {x for e in edges if visited.intersection(e) for x in e}
            if more <= visited:
                break
            visited |= more
        assert visited == V
        pairs.append((oriented, edges))
assert len(pairs) == 560
incidence = Counter(e for _, E in pairs for e in E)
assert len(incidence) == 28 and set(incidence.values()) == {140}
coords = list(range(8))
product = 1
sign = 1
for oriented, _ in pairs:
    for i, j in oriented:
        product *= coords[i] - coords[j]
        sign *= 1 if i < j else -1
D = 1
for i, j in itertools.combinations(range(8), 2):
    D *= (coords[i] - coords[j]) ** 2
assert product == sign * D ** 70

def val7(n):
    assert n
    ans = 0
    while n % 7 == 0:
        n //= 7
        ans += 1
    return ans

coords = [0, 7, 14, 21, 28, 35, 42, 1]
w = {e: val7(coords[e[0]] - coords[e[1]]) for e in incidence}
costs = [sum(w[e] for e in E) for _, E in pairs]
assert min(costs) == 3
assert sum(costs) == 140 * sum(w.values())
A = [[0,7,0,0,0,0],[-1,-8,-7,0,0,0],[1,1,1,-1,0,0],
     [0,0,0,1,-1,0],[0,0,0,0,1,0],[0,0,0,0,0,1]]
B = [[Fraction(x) for x in row] for row in A]
det = Fraction(1)
for i in range(6):
    if not B[i][i]:
        j = next(j for j in range(i+1,6) if B[j][i])
        B[i],B[j] = B[j],B[i]
        det *= -1
    pivot = B[i][i]
    det *= pivot
    for j in range(i+1,6):
        factor = B[j][i]/pivot
        B[j] = [x-factor*y for x,y in zip(B[j],B[i])]
assert det == -42 and val7(int(det)) == 1
print(json.dumps({'passed':True,'pairs':560,'edges':28,'incidence':140,
    'norm_exponent':70,'seven_cluster_selected_minimum':min(costs),
    'mixed_minor_determinant':int(det),'mixed_minor_valuation':1,
    'branch_discriminant_valuation':2*sum(w.values())},indent=2))
