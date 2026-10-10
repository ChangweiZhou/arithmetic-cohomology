"""(a2) Multiplication map Sym^2 A_1 -> A_2 for A = R[X,Y,Z,U]/(XZ - Y^2 - aU, U^2 - f),
R = Z[a, c_0..c_14] (generic f with 15 symbolic coefficients).
A_2 = R_2 / (R_2 ∩ ideal). The ideal's degree-2 part is R*g1 only (g2 has degree 4).
We compute the normal form of each product of two degree-1 monomials with respect to a
Groebner basis of the ideal (grevlex, weights) over Q(a, c) -- but to stay over R
we use the fact that g1 has leading monomial XZ with coefficient 1."""
import sympy as sp

X, Y, Z, U, a = sp.symbols('X Y Z U a')
cs = sp.symbols('c0:15')
qmon = [X**i * Y**j * Z**(4 - i - j) for i in range(5) for j in range(5 - i)]
f = sum(c * m for c, m in zip(cs, qmon))
g1 = X*Z - Y**2 - a*U
g2 = U**2 - f

# degree-2 piece of the ideal: span over R of g1 (deg m = 0); g2*m needs deg m = -2: none.
R2 = [X**2, X*Y, X*Z, Y**2, Y*Z, Z**2, U]          # monomial basis of degree-2 part of polynomial ring
# Basis of A_2 over R: all degree-2 monomials except XZ, since g1 = XZ - (Y^2 + aU) has unit coefficient on XZ.
B2 = [X**2, X*Y, Y**2, Y*Z, Z**2, U]
def nf2(expr):
    expr = sp.expand(expr)
    # replace XZ by Y^2 + aU (reduction by g1; the only degree-2 relation)
    q, r = sp.reduced(expr, [g1], X, Z, Y, U, order='lex')
    return sp.expand(r)
sym2 = [X**2, X*Y, X*Z, Y**2, Y*Z, Z**2]
M = sp.zeros(6, 6)
for j, m in enumerate(sym2):
    r = nf2(m)
    P = sp.Poly(r, X, Y, Z, U)
    for i, b in enumerate(B2):
        M[i, j] = P.coeff_monomial(b)
    # check that r lies in the span of B2
    assert sp.expand(r - sum(M[i, j] * B2[i] for i in range(6))) == 0
print("Sym^2 basis (columns):", sym2)
print("A_2 basis (rows):     ", B2)
sp.pprint(M)
d = sp.factor(M.det())
print("det =", d)
print("f enters matrix?", any(M[i, j].has(*cs) for i in range(6) for j in range(6)))
# Smith form over Z[a]: cokernel
from sympy.matrices.normalforms import smith_normal_form
print("Smith normal form over QQ[a]:", smith_normal_form(M, domain=sp.QQ[a]).diagonal())
# kernel at a = 0
M0 = M.subs(a, 0)
ker = M0.nullspace()
print("kernel at a=0 (coefficient vectors on Sym^2 basis):", [list(v) for v in ker])
print("kernel element:", sp.expand(sum(ker[0][j] * sym2[j] for j in range(6))))
# alternative basis of A_2 eliminating Y^2 = XZ - aU (also valid over R since coefficient of Y^2 in g1 is -1)
B2b = [X**2, X*Y, X*Z, Y*Z, Z**2, U]
Mb = sp.zeros(6, 6)
for j, m in enumerate(sym2):
    r = sp.expand(m.subs(Y**2, X*Z - a*U)) if m == Y**2 else m
    P = sp.Poly(r, X, Y, Z, U)
    for i, b in enumerate(B2b):
        Mb[i, j] = P.coeff_monomial(b)
print("alternative basis", B2b, "det =", sp.factor(Mb.det()))

# Cross-check with a full Groebner basis (generic f, symbolic a) using weighted degree via grevlex
# on the substitution U -> U (no weights needed for degree-2 normal form since g2 has U^2 leading).
G = sp.groebner([g1, g2], X, Z, Y, U, order='grevlex', domain=sp.QQ.frac_field(a, *cs))
print("Groebner basis leading monomials:", [sp.Poly(g, X, Z, Y, U).monoms(order='grevlex')[0] for g in G.exprs])
nfs = [G.reduce(m)[1] for m in sym2]
print("Groebner normal forms of Sym^2 monomials:", nfs)
