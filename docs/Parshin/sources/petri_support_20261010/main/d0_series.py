# Singular locus of z - y^2 = a U, U^2 = (z - eps)(1 + z^3) near (y,z,U)=(0,0,0), (a,eps)=(0,0).
import sympy as sp
y,U,a,e = sp.symbols('y U a e')
z = y**2 + a*U
F = sp.expand(U**2 - (z - e)*(1 + z**3))
# singular point: F = F_y = F_U = 0. F_y = 0 forces y=0 near origin (F_y = -2y*(unit)).
Fy = sp.diff(F, y)
print("F_y at y=0:", sp.simplify(Fy.subs(y,0)))
G = F.subs(y,0)
GU = sp.diff(G, U)
# solve G_U = 0 for U as series in a,e; then G = 0 for e as series in a
N=8
Us = sp.Symbol('Us')
# iterate: U = U(a,e) from G_U=0
Usol = a/2
for _ in range(N):
    Usol = sp.series(sp.expand(Usol - GU.subs(U,Usol)/sp.diff(GU,U).subs(U,0).subs({a:0,e:0})), a, 0, N).removeO()
    Usol = sp.expand(Usol)
Gs = sp.expand(G.subs(U, Usol))
# solve Gs = 0 for e = phi(a) by iteration
phi = a**2/4
for _ in range(N):
    val = sp.expand(Gs.subs(e, phi))
    val = sp.series(val, a, 0, N).removeO()
    dG = sp.diff(Gs, e).subs({e:0,a:0})
    phi = sp.expand(phi - val/dG)
    phi = sp.series(phi, a, 0, N).removeO()
print("phi(a) =", sp.expand(phi))
print("check G(phi) to order a^%d:"%N, sp.series(sp.expand(Gs.subs(e,phi)), a, 0, N))
