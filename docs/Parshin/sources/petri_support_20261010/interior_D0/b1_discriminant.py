"""(b1) Family C_{a,eps}: chart X=1: z - y^2 = aU, U^2 = (z - eps)(1 + z^3).
Eliminate z = y^2 + aU:  G(y,U) = U^2 - (y^2 + aU - eps)(1 + (y^2 + aU)^3).
Singular points near (y,U)=(0,0): G = G_y = G_U = 0.
G_y = -2y * [ (1+z^3) + 3 z^2 (z - eps) ], bracket = 1 + O(m) is a unit, so y = 0.
Then eps = aU - U^2/(1 + a^3 U^3) on G=0, and singular <=> d eps/dU = 0.
We solve for U = U(a) by power series and get eps = phi(a)."""
import sympy as sp
a, eps, U, y, z = sp.symbols('a eps U y z')
w = 1 + (y**2 + a*U)**3
G = sp.expand(U**2 - (y**2 + a*U - eps) * w)
Gy = sp.factor(sp.diff(G, y))
print("G_y =", Gy)
# bracket check
br = sp.simplify(sp.diff(G, y) / (-2*y))
print("G_y/(-2y) =", sp.expand(br), "; value at origin:", br.subs({y: 0, U: 0, a: 0, eps: 0}))

ORDER = 16
G0 = G.subs(y, 0)
GU0 = sp.diff(G0, U)
# Solve G = 0 for eps exactly: eps = aU - U^2/(1+a^3U^3)
eps_of_U = sp.solve(G0, eps)[0]
print("eps(U) on {y=0, G=0}:", sp.simplify(eps_of_U))
crit = sp.together(sp.diff(eps_of_U, U))
num = sp.numer(crit)
print("critical-point numerator:", sp.expand(num))
# power series U(a) = a/2 + ... solving num = 0
Us = a/2
for it in range(8):
    # Newton step in power series ring
    F = sp.series(num.subs(U, Us), a, 0, ORDER + 2).removeO()
    dF = sp.series(sp.diff(num, U).subs(U, Us), a, 0, ORDER + 2).removeO()
    Us = sp.expand(sp.series(Us - F/dF, a, 0, ORDER + 1).removeO())
print("U_crit(a) =", Us)
phi = sp.expand(sp.series(eps_of_U.subs(U, Us), a, 0, ORDER + 1).removeO())
print("phi(a) = eps on discriminant =", phi)
# verify: G and G_U vanish at (0, U_crit) with eps = phi to order
chk1 = sp.series(G0.subs({U: Us, eps: phi}), a, 0, ORDER + 1).removeO()
chk2 = sp.series(GU0.subs({U: Us, eps: phi}), a, 0, ORDER + 1).removeO()
print("residuals G, G_U up to a^%d:" % ORDER, sp.simplify(chk1), sp.simplify(chk2))

# Resultant check: Res_U(G0, G0_U) as polynomial in (a,eps); near origin its zero set is eps = phi(a)
Res = sp.factor(sp.resultant(G0, GU0, U))
print("Res_U(G|_{y=0}, dG/dU|_{y=0}) =", Res)
R0 = sp.Poly(Res, eps, a)
print("Res(a=0, eps) =", sp.factor(Res.subs(a, 0)))
lin = sp.diff(Res, eps).subs({a: 0, eps: 0})
print("dRes/deps at origin =", lin, " (nonzero => simple zero, Weierstrass: Res = unit*(eps - phi(a)))")
print("Res(a, phi(a)) series:", sp.series(Res.subs(eps, phi), a, 0, ORDER + 1))

# critical value function c(a,eps) = G(0, U_c(a,eps)) as power series in (a, eps): smoothing parameter
# U_c solves G_U(0,U)=0 ; compute in two variables by Newton iteration with truncation in total degree
t = sp.symbols('t')
def trunc(expr, n):
    e = sp.expand(expr.subs({a: t*a, eps: t*eps}))
    return sp.expand(sp.series(e, t, 0, n + 1).removeO().subs(t, 1))
D = 12
Uc = a/2
for it in range(6):
    F = trunc(GU0.subs(U, Uc), D + 1)
    dF = trunc(sp.diff(GU0, U).subs(U, Uc), D + 1)
    Uc = trunc(Uc - F * trunc(sp.series(1/dF.subs({a: t*a, eps: t*eps}), t, 0, D + 2).removeO().subs(t, 1), D + 1), D + 1)
cval = trunc(G0.subs(U, Uc), D)
print("critical value c(a,eps) up to total degree %d:" % D, cval)
print("c(a,eps) - (eps - phi(a))*(1 + higher) check: c at eps=phi(a):",
      sp.series(cval.subs(eps, phi), a, 0, D + 1))
print("dc/deps at 0:", sp.diff(cval, eps).subs({a: 0, eps: 0}), "; dc/da at 0:", sp.diff(cval, a).subs({a: 0, eps: 0}))
# Hessian of G at the singular point (a,eps)=(0,0)
H = sp.hessian(G.subs({a: 0, eps: 0}), (y, U)).subs({y: 0, U: 0})
print("Hessian of G in (y,U) at a=eps=0, origin:", H.tolist(), "det =", H.det())

# ---- addendum: strip the a^8 factor of the resultant (leading-coefficient drop at a=0) ----
R1 = sp.cancel(Res / a**8)
print("Res/a^8 =", sp.expand(R1))
print("Res/a^8 at a=0:", sp.expand(R1.subs(a, 0)), "; d/deps at origin:", sp.diff(R1, eps).subs({a: 0, eps: 0}))
print("(Res/a^8)(a, phi(a)) =", sp.series(R1.subs(eps, phi), a, 0, ORDER + 1))
# phi(a) = a^2 * psi(a^6): substitute U = a V in the critical numerator
V, b = sp.symbols('V b')
numV = sp.expand(num.subs(U, a*V) / a)
print("critical numerator / a with U = aV:", numV, " -> depends on a only through a^6:",
      sp.expand(numV.subs(a**6, b)).has(a) is False or sp.expand(numV).as_poly(a).degree())
# unit factor: c = (eps - phi) * e(a,eps)
e = sp.series(sp.cancel((cval) / (eps - phi)).subs(eps, eps), a, 0, 9)
print("c/(eps - phi) to low order:", e)
