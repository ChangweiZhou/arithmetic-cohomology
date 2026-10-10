"""(d) Frames on the double-conic line and the behaviour at a = infinity.

Weighted CI model (chart X=1, coords y,z,u):
   g1 = z - y^2 - a u ,  g2 = u^2 - 1 - z^4
Residue forms for omega = O(1):  omega_G = G dz / det d(g1,g2)/d(y,u),  G in {1,y,z}.
Plane model F = (z-y^2)^2 - a^2(1+z^4): plane forms G dz / F_y.
Good model at a = infinity (mu = 1/a = nu^2, y = w/nu):
   F' = (w^2 - nu^2 z)^2 - 1 - z^4, forms G' dz / F'_w, G' in {1,w,z}.
Compute the ratio of the three frames and the Petri determinant in the CI frame.
"""
from sympy import symbols, diff, Matrix, simplify, factor, expand, Poly, together

a, y, z, u, w, nu = symbols('a y z u w nu')
g1 = z - y**2 - a*u
g2 = u**2 - 1 - z**4
J_ci = Matrix([[diff(g1, y), diff(g1, u)], [diff(g2, y), diff(g2, u)]]).det()
print("J_CI = det d(g1,g2)/d(y,u) =", factor(J_ci))

F = (z - y**2)**2 - a**2*(1 + z**4)
Fy = diff(F, y)
# on the curve: z - y^2 = a u
Fy_on = expand(Fy.subs(z, y**2 + a*u))
print("F_y on curve (z - y^2 = a u):", factor(Fy_on), "  ratio F_y / J_CI =",
      factor(simplify(Fy_on / J_ci)))
print("=> plane form G dz/F_y = (1/a) * CI form G dz/J_CI; plane frame X^Y^Z = a^-3 * CI frame")

# infinity
Fp = (w**2 - nu**2*z)**2 - 1 - z**4
Fpw = diff(Fp, w)
# substitution y = w/nu, a = nu^-2, u = (z - y^2)/a
u_sub = expand(((z - y**2)/a).subs({y: w/nu, a: nu**-2}))
print("\nu in terms of (w,z,nu):", u_sub, " ;  -(w^2 - nu^2 z) =", expand(-(w**2 - nu**2*z)))
Jci_sub = simplify(J_ci.subs({y: w/nu, a: nu**-2, u: u_sub}))
ratios = {}
for G, Gp in [(1, 1), (y, w), (z, z)]:
    ci_form = (G / J_ci).subs({y: w/nu, a: nu**-2, u: u_sub})
    fer_form = Gp / Fpw
    r = simplify(ci_form / fer_form)
    ratios[str(G)] = r
    print(f"  CI form {G} dz/J_CI  =  ({factor(r)}) * Fermat-model form {Gp} dz/F'_w")
tot = simplify(ratios['1']*ratios['y']*ratios['z'])
print("  => CI frame X^Y^Z = (", factor(tot), ") * (Fermat-model frame X^W^Z)")
print("  ord_nu = 2, i.e. ord_mu = 1 on the orbifold chart (mu = nu^2): a ZERO of order 1 at a=infinity")

# twist check: Galois nu -> -nu sends identification (x,w,z) -> (x,w/nu,z) to (x,-w/nu,z)
print("\nTwist: phi(x:w:z) = (x : w/nu : z); sigma(phi) = (x : -w/nu : z);")
print("  phi^-1 o sigma(phi) = (x:w:z) -> (x:-w:z) = iota, which preserves F':",
      expand(Fp.subs(w, -w) - Fp) == 0)
print("  iota on H^0(omega) of the Fermat fibre (forms dz/F'_w, w dz/F'_w, z dz/F'_w):",
      [simplify((G / Fpw).subs(w, -w) / (G / Fpw)) for G in (1, w, z)], "(nontrivial)")

# Petri determinant in CI frame: Sym^2 <X,Y,Z> -> A_2 = <X^2,XY,XZ,YZ,Z^2,U>, Y^2 = XZ - aU
X, Y, Z, U = symbols('X Y Z U')
basis2 = [X**2, X*Y, X*Z, Y*Z, Z**2, U]
sym2 = [X**2, X*Y, X*Z, Y**2, Y*Z, Z**2]
def coords(e):
    e = expand(e.subs(Y**2, X*Z - a*U))
    P = Poly(e, X, Y, Z, U)
    return [P.coeff_monomial(m) for m in basis2]
M = Matrix([coords(e) for e in sym2]).T
print("\nPetri matrix det in CI frames:", factor(M.det()))

# Homogeneous form over the weighted line P(1,2)_[sigma:alpha], a = alpha/sigma^2,
# Yhat = sigma*Y:   sigma^2 XZ - Yhat^2 = alpha U,  U^2 = X^4 + Z^4
sg, al, Yh = symbols('sigma alpha Yhat')
E1 = sg**2*X*Z - Yh**2 - al*U
chk1 = simplify((E1.subs({Yh: sg*Y, al: a*sg**2}) / sg**2) - (X*Z - Y**2 - a*U))
print("\nweighted-line form, chart sigma=1 recovers XZ - Y^2 - aU:", chk1 == 0)
print("chart alpha=1, sigma=0: -Yhat^2 = U, U^2 = X^4+Z^4  ->  Yhat^4 = X^4 + Z^4 (Fermat)")
print("eliminated: (sigma^2 XZ - Yhat^2)^2 = alpha^2 (X^4+Z^4); with c = sigma^2, Yhat^2 = c Y^2")

# Xi homogenisation: a(4a^4-1)^2 (X^Y^Z)^9 with a = u/v and e := X^Y^Z / v
uu, vv = symbols('u v')
expr = (uu/vv)*(4*(uu/vv)**4 - 1)**2 * vv**9
print("a(4a^4-1)^2 * v^9 with a=u/v :", factor(expand(expr)), " (degree-9 form)")
