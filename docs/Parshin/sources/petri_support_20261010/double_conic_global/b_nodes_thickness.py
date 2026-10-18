"""(b) For integer a and odd p | 4a^4 - 1:
  * singular points of the special fibre of the plane model mod p over F_p-bar
    (Groebner basis mod p in the charts X=1 and X=0), residue degrees;
  * Hessian nondegenerate (ordinary node), branches split or not over kappa(node);
  * thickness k at each node, computed WITHOUT the closed formula: Newton-lift
    the critical point of F(1,y,z) to W(kappa)/p^N, evaluate the critical value c,
    k = v_p(c) (Morse lemma, p odd, Hessian a unit);
  * compare with v_p(4a^4 - 1).
Also (c): odd p | a -> weighted model special fibre XZ=Y^2, U^2 = X^4+Z^4.
"""
from sympy import symbols, groebner, Poly, factorint, expand, diff, GF
from sympy.polys.galoistools import gf_factor_sqf
from sympy import factor_list

X, Y, Z, y, z = symbols('X Y Z y z')
N = 40  # p-adic precision


def plane(a):
    return (X*Z - Y**2)**2 - a**2*(X**4 + Z**4)


class Ext:
    """Z/p^N[t]/(m(t)), m monic of degree 1 or 2 (unramified)."""
    def __init__(self, p, m):  # m: list of int coeffs, monic, high->low
        self.p, self.mod, self.m = p, p**N, m
        self.f = len(m) - 1

    def norm(self, v):
        return [c % self.mod for c in v]

    def add(self, A, B): return self.norm([x + y for x, y in zip(A, B)])
    def sub(self, A, B): return self.norm([x - y for x, y in zip(A, B)])
    def const(self, c): return self.norm([c] + [0]*(self.f - 1))

    def mul(self, A, B):
        if self.f == 1:
            return self.norm([A[0]*B[0]])
        # basis (1, t), t^2 = -c1 t - c0
        _, c1, c0 = self.m
        x0, x1 = A; y0, y1 = B
        r0 = x0*y0; r1 = x0*y1 + x1*y0; r2 = x1*y1
        return self.norm([r0 - c0*r2, r1 - c1*r2])

    def inv(self, A):
        if self.f == 1:
            return [pow(A[0], -1, self.mod)]
        _, c1, c0 = self.m
        x, yv = A
        Nm = (x*x - c1*x*yv + c0*yv*yv) % self.mod
        ni = pow(Nm, -1, self.mod)
        return self.norm([(x - c1*yv)*ni, -yv*ni])

    def val(self, A):
        vs = []
        for c in A:
            c %= self.mod
            if c == 0:
                vs.append(N)
            else:
                v = 0
                while c % self.p == 0:
                    c //= self.p; v += 1
                vs.append(v)
        return min(vs)

    def pw(self, A, e):
        R = self.const(1); B = A
        while e:
            if e & 1: R = self.mul(R, B)
            B = self.mul(B, B); e >>= 1
        return R


def evalpoly(E, P, vals):
    """evaluate sympy Poly P in (y,z) at vals (Ext elements)."""
    res = E.const(0)
    for (i, j), c in P.terms():
        term = E.const(int(c))
        term = E.mul(term, E.pw(vals[0], i))
        term = E.mul(term, E.pw(vals[1], j))
        res = E.add(res, term)
    return res


def is_square_residue(E, A):
    """A in W(kappa) with v(A)=0: is its reduction a square in kappa = F_{p^f}?"""
    p, f = E.p, E.f
    q = p**f
    # work mod p only
    Ep = Ext(p, E.m); Ep.mod = p
    Ared = [c % p for c in A]
    r = Ep.pw(Ared, (q - 1)//2)
    return r == Ep.const(1)


def analyse(a, p):
    F = plane(a)
    f = expand(F.subs(X, 1))
    fy, fz = diff(f, y.subs(y, Y)) if False else diff(f, Y), diff(f, Z)
    # singular points, chart X=1, variables Y,Z
    G = groebner([f, fy, fz], Y, Z, order='lex', modulus=p)
    # points with X = 0
    out0 = []
    for sub in ({X: 0, Y: 1}, {X: 0, Z: 1}):
        vv = [v for v in (Y, Z) if v not in sub]
        eqs = [expand(e.subs(sub)) for e in (F, diff(F, X), diff(F, Y), diff(F, Z))]
        G0 = groebner(eqs, *vv, order='lex', modulus=p)
        out0.append(G0.exprs)
    assert all(g == [1] for g in out0), out0
    gb = G.exprs
    # expect [Y, g(Z)]
    assert gb[0] == Y, gb
    gz = Poly(gb[1], Z, modulus=p)
    # factor over F_p
    fl = gz.factor_list()[1]
    nodes = []
    fyP = Poly(expand(f), Y, Z)
    dY, dZ = Poly(fy, Y, Z), Poly(fz, Y, Z)
    hYY, hYZ, hZZ = Poly(diff(f, Y, Y), Y, Z), Poly(diff(f, Y, Z), Y, Z), Poly(diff(f, Z, Z), Y, Z)
    total_points = 0
    for fac, mult in fl:
        deg = fac.degree()
        assert mult == 1, "non-reduced singular scheme"
        coeffs = [int(c) % p for c in fac.all_coeffs()]
        lc = coeffs[0]; inv = pow(lc, -1, p)
        m = [1] + [c*inv % p for c in coeffs[1:]]
        E = Ext(p, m)
        # initial point: Y = 0, Z = t
        yv = E.const(0)
        zv = E.const(0) if deg == 1 else [0, 1]
        if deg == 1:
            zv = E.const((-m[1]) % p)
        # Newton on (fY, fZ) = 0
        for _ in range(60):
            g1 = evalpoly(E, dY, [yv, zv]); g2 = evalpoly(E, dZ, [yv, zv])
            a11 = evalpoly(E, hYY, [yv, zv]); a12 = evalpoly(E, hYZ, [yv, zv]); a22 = evalpoly(E, hZZ, [yv, zv])
            det = E.sub(E.mul(a11, a22), E.mul(a12, a12))
            di = E.inv(det)
            # inverse Hessian * g
            s1 = E.mul(di, E.sub(E.mul(a22, g1), E.mul(a12, g2)))
            s2 = E.mul(di, E.sub(E.mul(a11, g2), E.mul(a12, g1)))
            yv = E.sub(yv, s1); zv = E.sub(zv, s2)
        g1 = evalpoly(E, dY, [yv, zv]); g2 = evalpoly(E, dZ, [yv, zv])
        assert E.val(g1) >= N and E.val(g2) >= N
        a11 = evalpoly(E, hYY, [yv, zv]); a12 = evalpoly(E, hYZ, [yv, zv]); a22 = evalpoly(E, hZZ, [yv, zv])
        det = E.sub(E.mul(a11, a22), E.mul(a12, a12))
        c = evalpoly(E, fyP, [yv, zv])
        k = E.val(c)
        split = is_square_residue(E, E.sub(E.const(0), det))  # tangent cone splits iff -det is a square
        nodes.append(dict(resdeg=deg, k=k, hess_unit=(E.val(det) == 0), branches_split=split,
                          z_mod_p=fac.as_expr()))
        total_points += deg
    return nodes, total_points


if __name__ == '__main__':
    alist = [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 25, 27, 30, 41, 99]
    allok = True
    for a in alist:
        M = 4*a**4 - 1
        fac = factorint(M)
        line = []
        for p, e in sorted(fac.items()):
            assert p != 2
            nodes, npts = analyse(a, p)
            ks = [n['k'] for n in nodes]
            ok = (npts == 2 and all(n['hess_unit'] for n in nodes) and all(kk == e for kk in ks))
            allok &= ok
            eps = (2*a*a) % p
            eps = 1 if eps == 1 else -1
            desc = "; ".join(f"node(s) {n['z_mod_p']}: deg {n['resdeg']}, k={n['k']}, "
                             f"Hess unit={n['hess_unit']}, branches split over kappa={n['branches_split']}"
                             for n in nodes)
            line.append(f"   p={p} (p mod 8 = {p % 8}, 2a^2 = {eps:+d} mod p) v_p(M)={e}: #geom sing pts={npts}; {desc}; OK={ok}")
        print(f"a={a}: 4a^4-1 = {M} = {fac}")
        print("\n".join(line))
    print("\nALL (b) CHECKS PASS:", allok)

    # (c): odd p | a
    print("\n(c) odd p | a: plane model mod p and weighted model mod p")
    s, t = symbols('s t')
    from sympy import discriminant
    for a in [3, 5, 6, 7, 9, 10, 15, 21, 25, 35, 45, 3**5, 5**4]:
        for p in sorted(factorint(a)):
            if p == 2:
                continue
            Fp = Poly(plane(a), X, Y, Z, modulus=p)
            dc = Poly((X*Z - Y**2)**2, X, Y, Z, modulus=p)
            oct_ = Poly(s**8 + 1, s, modulus=p)
            g = oct_.gcd(oct_.diff(s))
            print(f"  a={a}, p={p}, v_p(a)={factorint(a)[p]}: plane model mod p == (XZ-Y^2)^2: {Fp == dc};"
                  f" gcd(s^8+1, 8s^7) mod p = {g.as_expr()} (squarefree octic => smooth hyperelliptic)")
    print("  disc(s^8+1) =", discriminant(s**8 + 1, s), "= 2^24")
