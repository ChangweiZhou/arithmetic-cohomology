"""(c2) Weighted model over Z_p:  XZ - Y^2 = p^N U,  U^2 = (Z - pX)(X^3 + Z^3)  in P(1,1,1,2)_{Z_p}.
1. Branch form on the conic X=s^2, Y=st, Z=t^2:  (t^2 - p s^2)(s^6 + t^6) == t^2 (s^6 + t^6) mod p;
   s^6 + t^6 squarefree mod p and coprime to t.
2. Singular locus of the special fibre (a = 0 mod p) via Groebner bases over F_p in the charts X=1, Z=1
   (these cover the special fibre: X = Z = 0 forces Y^2 = 0 then U^2 = 0).
3. Total space at the node, chart X=1 with z eliminated:  G = U^2 - (y^2 + p^N U - p)(1 + (y^2 + p^N U)^3).
   (i) linear part of G in m = (p, y, U); (ii) Hensel critical point U_c in Z_p and critical value c = G(0, U_c):
   v_p(c) = thickness; (iii) Hessian at the critical point is a unit."""
import sympy as sp
s, t, x, y, z, U = sp.symbols('s t x y z U')

for p in (5, 7, 11, 13):
    print(f"==== p = {p}")
    br = sp.Poly(sp.expand((t**2 - p*s**2) * (s**6 + t**6)), s, t)
    br_mod = sp.Poly(sp.expand((t**2 - p*s**2) * (s**6 + t**6)), s, t, modulus=p)
    print("  branch form mod p:", br_mod.as_expr(), "  factor of (s=1) branch poly mod p:", sp.factor_list(sp.expand((t**2 - p)*(1 + t**6)), t, modulus=p), "; degree in t of branch form = 8 (coefficient of t^8 is 1, so no branch point at s=0)")
    g = sp.Poly(t**6 + 1, t, modulus=p)
    print("  gcd(t^6+1, d/dt) mod p =", sp.gcd(g, g.diff(t)).as_expr(), "; (t^6+1)(0) =", g.eval(0), "; s^6+t^6 at s=0 is t^6 (degree 6 kept)")
    # 2. special fibre singular locus over F_p (Groebner of equations + 2x2 minors)
    for chart, vars_, eqs in (
        ("X=1", (y, z, U), [z - y**2, U**2 - z*(1 + z**3)]),
        ("Z=1", (x, y, U), [x - y**2, U**2 - (x**3 + 1)])):
        Jm = sp.Matrix([[sp.diff(e, v) for v in vars_] for e in eqs])
        minors = [Jm[:, [i, j]].det() for i in range(3) for j in range(i + 1, 3)]
        Gb = sp.groebner(eqs + minors, *vars_, order='lex', modulus=p)
        print(f"  special fibre singular locus, chart {chart}: Groebner basis = {Gb.exprs}")
    for N in (1, 2, 3):
        Gexpr = sp.expand(U**2 - (y**2 + p**N*U - p) * (1 + (y**2 + p**N*U)**3))
        # (i) linear part in (p, y, U): constant term of G as polynomial in y,U (a p-adic number) and linear coefficients
        PG = sp.Poly(Gexpr, y, U)
        const = PG.coeff_monomial(1)
        ly, lU = PG.coeff_monomial(y), PG.coeff_monomial(U)
        quad = {m: co for m, co in PG.terms() if sum(m) == 2}
        print(f"  N={N}: G(0,0) = {const} (v_p = {sp.multiplicity(p, const)}), coeff y = {ly}, coeff U = {lU} (v_p = {sp.multiplicity(p, lU) if lU else 'inf'}); "
              f"quadratic coeffs = {quad}")
        # (ii) Hensel critical point mod p^K
        K = 30
        mod = p**K
        G0 = sp.Poly(Gexpr.subs(y, 0), U)
        GU = G0.diff(U)
        GUU = GU.diff(U)
        Uc = 0
        for _ in range(12):
            num = int(GU.eval(Uc)) % mod
            den = int(GUU.eval(Uc)) % mod
            Uc = (Uc - num * pow(den, -1, mod)) % mod
        assert int(GU.eval(Uc)) % mod == 0
        cval = int(G0.eval(Uc)) % mod
        vc = sp.multiplicity(p, cval)
        Gyy = sp.diff(Gexpr, y, 2).subs({y: 0, U: Uc})
        GyU = sp.diff(Gexpr, y, U).subs({y: 0, U: Uc})
        GUUv = sp.diff(Gexpr, U, 2).subs({y: 0, U: Uc})
        hdet = int(Gyy * GUUv - GyU**2) % mod
        print(f"        critical point (y,U) = (0, {Uc % p**(N+2)} mod p^{N+2}), v_p(U_c) = {sp.multiplicity(p, Uc)}; "
              f"c = G(0,U_c): v_p(c) = {vc}, c/p mod p = {(cval // p) % p}; Hessian det mod p = {hdet % p} (unit: {hdet % p != 0})")
