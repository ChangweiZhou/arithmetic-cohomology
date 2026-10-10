"""(c3) Petri index and Delta_0 at p for C_{N,p}, and consistency checks.
1. A_d for f = (Z - pX)(X^3 + Z^3): dims over Q with a = p^N and over F_p with a = 0 agree for d <= 5
   => A_1, A_2 free over Z_p of ranks 3, 6 (= f_*omega, f_*omega^2), and det(Sym^2 A_1 -> A_2) = -a = -p^N.
2. disc_z h(1,z) of the plane-quartic family equals -c^2 * R1(a, eps) with c = a^2, where R1 = Res_U/a^8 from (b1):
   the Y = 0 singular points of the plane quartic are exactly the (b1) critical points.
3. v_p(R1(a = p^N, eps = p)) = 1 (independent check of thickness 1)."""
import importlib.util, sys, os
import sympy as sp
here = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(here, 'a1_hilbert.py')).read().split("quartic_monos = ")[0]
ns = {}
exec(src, ns)
hilbert = ns['hilbert']
X, Y, Z = sp.symbols('X Y Z')
for p in (5, 7, 11, 13):
    fpoly = sp.Poly(sp.expand((Z - p*X) * (X**3 + Z**3)), X, Y, Z)
    fco = {m: int(cf) for m, cf in fpoly.terms()}
    for N in (1, 2, 3):
        dQ = hilbert(fco, p**N, None)
        dFp = hilbert(fco, 0, p)
        print(f"p={p} N={N}: dims over Q (a=p^N): {dQ}; over F_p (a=0): {dFp}; equal: {dQ == dFp}")
a, eps, c, P = sp.symbols('a eps c P')
R1 = (27*a**8*eps**6 + 54*a**8*eps**3 + 27*a**8 + 162*a**6*eps**4 - 162*a**6*eps + 207*a**4*eps**2
      + 4*a**2*eps**3 - 4*a**2 + 16*eps)
z = sp.symbols('z')
dh = sp.discriminant(z**2 - c*(z - P)*(1 + z**3), z)
print("disc_z h(1,z) + c^2 * R1(a^2 = c, eps = P) =", sp.expand(dh + c**2 * R1.subs({a**8: c**4, a**6: c**3, a**4: c**2, a**2: c}).subs(eps, P)))
for p in (5, 7, 11, 13):
    print(f"p={p}:", [(N, sp.multiplicity(p, R1.subs({a: p**N, eps: p}))) for N in (1, 2, 3, 4, 5)], "  (N, v_p(R1(p^N, p)))")
