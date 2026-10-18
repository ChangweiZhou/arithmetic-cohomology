"""(a1) Hilbert function of A = R[X,Y,Z,U]/(XZ - Y^2 - aU, U^2 - f), deg X=Y=Z=1, deg U=2.
dim A_d = #monomials of degree d - rank(span{g1*m : deg m = d-2} + {g2*m : deg m = d-4}).
Computed over Q (exact Fractions) and over F_p (p = 5, 7, 11)."""
import random
from fractions import Fraction
from itertools import product

random.seed(20261010)

def monos(d):
    out = []
    for l in range(d // 2 + 1):
        r = d - 2 * l
        for i in range(r + 1):
            for j in range(r - i + 1):
                k = r - i - j
                out.append((i, j, k, l))
    return out

def mul(poly, mono):
    return {tuple(e + m for e, m in zip(k, mono)): c for k, c in poly.items()}

def rank(rows, ncols, p=None):
    M = [list(r) for r in rows]
    rk = 0
    col = 0
    nrows = len(M)
    for col in range(ncols):
        piv = None
        for i in range(rk, nrows):
            if (M[i][col] % p if p else M[i][col]) != 0:
                piv = i
                break
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        if p:
            inv = pow(M[rk][col] % p, p - 2, p)
            M[rk] = [(x * inv) % p for x in M[rk]]
        else:
            pv = M[rk][col]
            M[rk] = [Fraction(x) / pv for x in M[rk]]
        for i in range(nrows):
            if i != rk:
                c = M[i][col]
                if (c % p if p else c) != 0:
                    if p:
                        M[i] = [(x - c * y) % p for x, y in zip(M[i], M[rk])]
                    else:
                        M[i] = [x - c * y for x, y in zip(M[i], M[rk])]
        rk += 1
    return rk

def hilbert(fcoef, a, p=None, dmax=5):
    # g1 = XZ - Y^2 - aU ; g2 = U^2 - f
    g1 = {(1, 0, 1, 0): 1, (0, 2, 0, 0): -1, (0, 0, 0, 1): -a}
    g2 = {(0, 0, 0, 2): 1}
    for (i, j, k), c in fcoef.items():
        g2[(i, j, k, 0)] = g2.get((i, j, k, 0), 0) - c
    dims = []
    for d in range(dmax + 1):
        B = monos(d)
        idx = {m: n for n, m in enumerate(B)}
        rows = []
        for g, dg in ((g1, 2), (g2, 4)):
            if d - dg < 0:
                continue
            for m in monos(d - dg):
                pr = mul(g, m)
                row = [0] * len(B)
                for kk, c in pr.items():
                    row[idx[kk]] += c
                rows.append(row)
        rk = rank(rows, len(B), p) if rows else 0
        dims.append(len(B) - rk)
    return dims

quartic_monos = [(i, j, 4 - i - j) for i in range(5) for j in range(5 - i)]
assert len(quartic_monos) == 15
fs = []
for t in range(4):
    fs.append({m: random.randint(-9, 9) for m in quartic_monos})
expected = [1, 3, 6, 10, 14, 18]
allok = True
for n, f in enumerate(fs):
    for a in (0, 1, 3):
        for p in (None, 5, 7, 11):
            dims = hilbert(f, a, p)
            ok = dims == expected
            allok &= ok
            print(f"f#{n} a={a} field={'Q' if p is None else 'F_%d' % p}: dims A_0..A_5 = {dims} {'OK' if ok else 'MISMATCH'}")
print("f#0 coefficients:", fs[0])
print("ALL MATCH 1,3,6,10,14,18:", allok)
