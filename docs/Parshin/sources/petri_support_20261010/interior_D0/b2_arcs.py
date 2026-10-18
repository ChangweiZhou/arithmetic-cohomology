"""(b2) Arcs over k[[pi]] (k = Q): (a, eps) = (pi^N, pi), and general (u pi^N, v pi^M), (u pi^N, phi(u pi^N) + pi^T).
Local equation at the node (chart X=1, z eliminated): G(y,U) = U^2 - (y^2 + aU - eps)(1 + (y^2 + aU)^3).
Thickness = ord_pi of the critical value c = G(0, U_c), dG/dU(0, U_c) = 0 (y_c = 0 by y -> -y symmetry,
and Hessian diag(-2, 2) at pi = 0, so G = c + (unit quadratic form) by the Morse lemma over k[[pi]]).
Petri index = ord_pi(det nu) = ord_pi(a) by (a2).
Power series are truncated lists of Fractions (exact)."""
from fractions import Fraction as Fr

K = 40  # truncation: series mod pi^K

def add(f, g): return [x + y for x, y in zip(f, g)]
def sub(f, g): return [x - y for x, y in zip(f, g)]
def scal(c, f): return [c * x for x in f]
def mul(f, g):
    h = [Fr(0)] * K
    for i, x in enumerate(f):
        if x:
            for j in range(K - i):
                if g[j]:
                    h[i + j] += x * g[j]
    return h
def const(c): return [Fr(c)] + [Fr(0)] * (K - 1)
def mono(c, n): s = [Fr(0)] * K; s[n] = Fr(c); return s
def inv(f):
    assert f[0] != 0
    g = [Fr(0)] * K
    g[0] = 1 / f[0]
    for n in range(1, K):
        g[n] = -sum(f[k] * g[n - k] for k in range(1, n + 1)) / f[0]
    return g
def pw(f, n):
    r = const(1)
    for _ in range(n): r = mul(r, f)
    return r
def ordp(f):
    for i, x in enumerate(f):
        if x: return i
    return None

def G0(a, e, Uv):      # G(0,U)
    z = mul(a, Uv)
    return sub(mul(Uv, Uv), mul(sub(z, e), add(const(1), pw(z, 3))))
def GU(a, e, Uv):      # dG/dU at y=0: 2U - a(1+z^3) - (z-e)*3z^2*a, z = aU
    z = mul(a, Uv)
    return sub(sub(scal(2, Uv), mul(a, add(const(1), pw(z, 3)))), mul(mul(sub(z, e), scal(3, mul(z, z))), a))
def GUU(a, e, Uv):     # d^2G/dU^2 at y=0
    z = mul(a, Uv)
    # d/dU of GU: 2 - a*3z^2*a - [a*3z^2*a + (z-e)*6z*a*a]
    t1 = mul(mul(a, a), scal(3, mul(z, z)))
    t2 = mul(mul(sub(z, e), scal(6, z)), mul(a, a))
    return sub(sub(sub(const(2), t1), t1), t2)

def crit(a, e):
    Uv = [Fr(0)] * K
    for _ in range(8):
        Uv = sub(Uv, mul(GU(a, e, Uv), inv(GUU(a, e, Uv))))
    assert ordp(GU(a, e, Uv)) is None, "Newton did not converge to precision"
    return Uv, G0(a, e, Uv)

def show(f, n):
    terms = [f"{x}*pi^{i}" for i, x in enumerate(f[:n]) if x]
    return " + ".join(terms) + f" + O(pi^{n})"

print("Arcs (a, eps) = (pi^N, pi):")
for N in range(1, 8):
    a = mono(1, N); e = mono(1, 1)
    Uv, c = crit(a, e)
    print(f"  N={N}: U_c = {show(Uv, 2*N+2)}; c = {show(c, 2*N+3)}; thickness ord(c) = {ordp(c)}; Petri ord(det nu)=ord(a) = {N}")

phi = lambda aa: add(add(scal(Fr(1, 4), pw(aa, 2)), scal(Fr(1, 32), pw(aa, 8))), scal(Fr(21, 1024), pw(aa, 14)))
print("General arcs a = 3 pi^N, eps = 5 pi^M:")
for N in (1, 2, 3, 4):
    row = []
    for M in range(1, 10):
        _, c = crit(mono(3, N), mono(5, M))
        row.append((M, ordp(c), min(M, 2 * N)))
    print(f"  N={N}: (M, thickness, min(M,2N)) = {row}; Petri = {N}")
print("Cancelling arcs a = 3 pi^N, eps = phi(a) + pi^T with phi = a^2/4 + a^8/32 + 21a^14/1024:")
for N in (1, 2, 3):
    row = []
    for T in (1, 2, 3, 2*N, 2*N + 1, 2*N + 5, 19):
        _, c = crit(mono(3, N), add(phi(mono(3, N)), mono(1, T)))
        row.append((T, ordp(c)))
    print(f"  N={N}: (T, thickness) = {row}; Petri = {N}")
