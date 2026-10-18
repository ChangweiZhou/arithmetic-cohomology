"""(c1) C_{N,p}: F = (XZ - Y^2)^2 - p^(2N) (Z - pX)(X^3 + Z^3) = 0 is a smooth plane quartic over Q.
Method 1 (char 0 reduction to binary forms, see claim text): with q = XZ - Y^2, c = p^(2N), f = (Z-pX)(X^3+Z^3):
  F_Y = -4Yq, so a singular point has q = 0 (then f has a multiple root) or Y = 0 (then h = X^2Z^2 - c f has a multiple root).
  So C smooth <=> disc(f) != 0 and disc(h) != 0.
Method 2: Groebner basis of (F, F_X, F_Y, F_Z) in the three affine charts over Q, must be [1].
Method 3: same over F_l for two primes l (smooth mod l implies smooth over Q)."""
import sympy as sp
X, Y, Z, z, P, c = sp.symbols('X Y Z z P c')
fbin = (z - P) * (1 + z**3)                  # f(1, z)
hbin = z**2 - c * fbin                       # h(1, z) = X^2 Z^2 - c f at X = 1
df = sp.factor(sp.discriminant(fbin, z))
dh = sp.factor(sp.discriminant(hbin, z))
print("disc_z f(1,z) =", df)
print("disc_z h(1,z) =", dh)
print("leading coeff of h(1,z) in z:", sp.Poly(hbin, z).LC(), " (nonzero => no root at X=0)")

def F_of(p, N):
    return sp.expand((X*Z - Y**2)**2 - p**(2*N) * (Z - p*X) * (X**3 + Z**3))

results = []
for p in (5, 7, 11, 13):
    for N in (1, 2, 3):
        cval = p**(2*N)
        v_df = df.subs(P, p)
        v_dh = dh.subs({P: p, c: cval})
        F = F_of(p, N)
        J = [F, sp.diff(F, X), sp.diff(F, Y), sp.diff(F, Z)]
        gb_Q = []
        for chart in ({X: 1}, {Y: 1}, {Z: 1}):
            vars_ = [v for v in (X, Y, Z) if v not in chart]
            G = sp.groebner([sp.expand(e.subs(chart)) for e in J], *vars_, order='grevlex', domain='QQ')
            gb_Q.append(G.exprs == [1])
        gb_l = []
        for l in (10007, 1000003):
            ok = True
            for chart in ({X: 1}, {Y: 1}, {Z: 1}):
                vars_ = [v for v in (X, Y, Z) if v not in chart]
                G = sp.groebner([sp.expand(e.subs(chart)) for e in J], *vars_, order='grevlex', modulus=l)
                ok &= (G.exprs == [1])
            gb_l.append(ok)
        print(f"p={p} N={N}: disc f = {v_df} (!=0: {v_df != 0}); disc h = {sp.factorint(v_dh) if v_dh != 0 else 0} ; "
              f"Groebner over Q in charts X,Y,Z = [1]: {gb_Q}; smooth mod 10007, 1000003: {gb_l}")
        results.append(v_df != 0 and v_dh != 0 and all(gb_Q) and all(gb_l))
print("ALL C_{N,p} smooth over Q:", all(results))
