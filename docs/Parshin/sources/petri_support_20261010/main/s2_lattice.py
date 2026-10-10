# Stable-model lattices for C: XZ - Y^2 = aU, U^2 = f, f = (YZ - lam X^2)(X^2+Z^2), a = p^N, lam = p^(6j).
# Chart X=1: y = t, z = t^2 + aU. Tail coordinates t = p^(2j) t1, U = p^(3j) U1.
# For each weighted basis element (degree 1: 1,t,z ; degree 2: 1,t,t^2,t z,z^2,U) times eta^k,
# eta = dt/(2U - a f_z - ...) ~ p^(2j-3j) dt1/(2U1 + ...), compute the E-valuation = min p-adic order of the
# coefficients of the leading form in (t1,U1) (Gauss valuation), using p as a symbol with N, j numeric.
import sympy as sp
p,t1,U1 = sp.symbols('p t1 U1', positive=True)
def run(N,j):
    a = p**N
    t = p**(2*j)*t1
    U = p**(3*j)*U1
    z = t**2 + a*U
    # eta valuation: dt / (dG/dU) with G = U^2 - f(1,t,z(t,U)); dG/dU = 2U - a f_z(...) ; leading p-order:
    fz = sp.diff(( sp.Symbol('Y')*sp.Symbol('Z') - p**(6*j))*(1+sp.Symbol('Z')**2), sp.Symbol('Z'))
    fz = fz.subs({sp.Symbol('Y'):t, sp.Symbol('Z'):z})
    dGdU = sp.expand(2*U - a*fz)
    def pord(expr):
        expr = sp.expand(expr)
        terms = sp.Poly(expr, t1, U1).terms()
        return min(sp.Poly(c, p).monoms()[-1][0] if c!=0 else 10**9 for _,c in terms)
    v_eta = 2*j - pord(dGdU)
    deg1 = {'X':1, 'Y':t, 'Z':z}
    deg2 = {'X^2':1, 'XY':t, 'Y^2':t**2, 'YZ':t*z, 'Z^2':z**2, 'U':U}
    v1 = {k: pord(v)+v_eta for k,v in deg1.items()}
    v2 = {k: pord(v)+2*v_eta for k,v in deg2.items()}
    return v_eta, v1, v2
for (N,j) in [(4,1),(5,1),(7,2),(10,3)]:
    v_eta, v1, v2 = run(N,j)
    idx1 = sum(max(0,-v) for v in v1.values()); idx2 = sum(max(0,-v) for v in v2.values())
    print(f"N={N} j={j}: v_E(eta)={v_eta}; deg1 {v1}; deg2 {v2}; index1={idx1} index2={idx2}; Ind_stable = N + 4*idx1 - idx2 = {N+4*idx1-idx2}; 2n+m with n=j -> m = {N+4*idx1-idx2-2*j}")
