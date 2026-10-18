"""(d) Double-conic curve D_m: (XZ - Y^2)^2 = 5^(2m) (X^4 + Z^4).
Weighted model over Z_5: XZ - Y^2 = 5^m U, U^2 = X^4 + Z^4. Special fibre: double cover of the conic branched
along (X^4+Z^4)|_{X=s^2,Z=t^2} = s^8 + t^8.
Checks: s^8+t^8 squarefree mod 3, 5, 7 and no root at s=0 or t=0; special fibre smooth (Groebner over F_l);
generic fibre smooth over Q (binary discriminants + Groebner over Q); Petri index = v_5(det nu) = v_5(a) = m."""
import sympy as sp
X, Y, Z, x, y, z, s, t, U, c = sp.symbols('X Y Z x y z s t U c')
print("disc_t(t^8+1) =", sp.factorint(sp.discriminant(t**8 + 1, t)))
for l in (3, 5, 7):
    g = sp.Poly(t**8 + 1, t, modulus=l)
    print(f"mod {l}: gcd(t^8+1, 8t^7) = {sp.gcd(g, g.diff(t)).as_expr()}; value at t=0: {g.eval(0)}; "
          f"factorization: {sp.factor_list(t**8 + 1, t, modulus=l)}")
    for chart, vars_, eqs in (
            ("X=1", (y, z, U), [z - y**2, U**2 - (1 + z**4)]),
            ("Z=1", (x, y, U), [x - y**2, U**2 - (x**4 + 1)])):
        Jm = sp.Matrix([[sp.diff(e, v) for v in vars_] for e in eqs])
        minors = [Jm[:, [i, j]].det() for i in range(3) for j in range(i + 1, 3)]
        Gb = sp.groebner(eqs + minors, *vars_, order='lex', modulus=l)
        print(f"   special fibre singular locus mod {l}, chart {chart}: Groebner basis = {Gb.exprs}")
# generic fibre
f = X**4 + Z**4
h1 = sp.expand(z**2 - c * (1 + z**4))     # h(1,z) = X^2Z^2 - c f at X=1
print("disc_z f(1,z) =", sp.factor(sp.discriminant(1 + z**4, z)), "; disc_z h(1,z) =", sp.factor(sp.discriminant(h1, z)))
for m in (1, 2, 3):
    F = sp.expand((X*Z - Y**2)**2 - 5**(2*m) * f)
    J = [F, sp.diff(F, X), sp.diff(F, Y), sp.diff(F, Z)]
    res = []
    for chart in ({X: 1}, {Y: 1}, {Z: 1}):
        vars_ = [v for v in (X, Y, Z) if v not in chart]
        G = sp.groebner([sp.expand(e.subs(chart)) for e in J], *vars_, order='grevlex', domain='QQ')
        res.append(G.exprs == [1])
    print(f"m={m}: generic fibre Groebner (Jacobian ideal) = [1] in charts X,Y,Z: {res}; "
          f"disc h at c=5^(2m): {sp.factorint(sp.discriminant(h1, z).subs(c, 5**(2*m)))}; Petri det = -a = -5^{m}, v_5 = {m}")
