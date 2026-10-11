#!/usr/bin/env python3
"""
D1 witness: explicit genus-3 plane quartics over Q whose stable reduction at an
odd prime p lies on H-bar ∩ Delta_1 (genus-2 M attached at a Weierstrass point
to an elliptic tail E), with exact computation of
  (1) the node thickness n,
  (2) the stable Hodge lattices H^0(omega), H^0(omega^2),
  (3) the Petri determinant valuation (= cokernel length) on the stable model.

Curve: weighted model in P(1,1,1,2)
    q(X,Y,Z) = a U,   U^2 = f(X,Y,Z),   q = XZ - Y^2,   a = p^N,
equivalently the plane quartic (XZ-Y^2)^2 = p^(2N) f(X,Y,Z).
f restricted to the conic (X,Y,Z)=(s^2,st,t^2) is
    F8(s,t) = (t^3 - c^3 s^3) G(s,t),  c = p^(2j),  G a binary quintic,
    G mod p squarefree, G(1,0) a p-unit.
f = f0 + q*Qlift where f0 is the canonical monomial lift of F8.

Chart X=1:  t = Y/X, z = Z/X = t^2 + aU.
    Psi(t,U) = U^2 - f(1, t, t^2 + aU)        (the affine curve)
    eta = dt / dPsi/dU                        (generator of omega = O(1); X <-> eta)
Valuations used:
    v_M : Gauss valuation in t, U integral  (generic point of the weighted special fibre)
    v_E : t = p^delta tp, U = p^mu Up, tp Gauss, Up integral   (tail)
All statements printed are checked exactly (sympy, integer arithmetic).
"""
import sys, itertools, json
import sympy as sp
from sympy import symbols, Poly, expand, Rational, Matrix

X, Y, Z, s, t, U, tp, Up = symbols('X Y Z s t U tp Up')


def vp(x, p):
    x = sp.Rational(x)
    if x == 0:
        return None
    n, d = x.p, x.q
    v = 0
    while n % p == 0:
        n //= p; v += 1
    while d % p == 0:
        d //= p; v -= 1
    return v


def minval(expr, gens, p):
    P = Poly(expand(expr), *gens)
    vals = [vp(c, p) for c in P.coeffs() if c != 0]
    return min(vals) if vals else None


def modp(c, p):
    c = sp.Rational(c)
    assert vp(c, p) is None or vp(c, p) >= 0, "non-integral coefficient"
    return (c.p * pow(c.q, -1, p)) % p


def red_dict(expr, gens, p):
    """reduce a p-integral polynomial mod p; return dict monom->int"""
    P = Poly(expand(expr), *gens)
    out = {}
    for mon, c in P.terms():
        r = modp(c, p)
        if r:
            out[mon] = r
    return out


def upoly_from(d, var_index, other_index, p):
    """dict over (x,u) monomials -> {k: Poly in x over GF(p)} grouped by power of u"""
    res = {}
    return res


def split_by_U(expr, x, u, p):
    """expr p-integral poly in x,u -> {k: Poly(x) mod p} coefficient of u^k"""
    d = red_dict(expr, (x, u), p)
    out = {}
    for (ex, eu), c in d.items():
        out.setdefault(eu, {})
        out[eu][ex] = (out[eu].get(ex, 0) + c) % p
    res = {}
    for k, dd in out.items():
        P = Poly(sum(cc * x**e for e, cc in dd.items()), x, modulus=p)
        if not P.is_zero:
            res[k] = P
    return res


def normal_form(coeffs, alpha, beta, x, p):
    """reduce sum_k coeffs[k] u^k modulo u^2 = alpha u + beta (in GF(p)[x]); return (A,B) with A + B u"""
    c = {k: v for k, v in coeffs.items()}
    zero = Poly(0, x, modulus=p)
    while c and max(c) >= 2:
        k = max(c)
        ck = c.pop(k)
        c[k - 1] = c.get(k - 1, zero) + ck * alpha
        c[k - 2] = c.get(k - 2, zero) + ck * beta
        c = {kk: vv for kk, vv in c.items() if not vv.is_zero}
    return c.get(0, zero), c.get(1, zero)


def squarefree_deg(P, p):
    """P Poly over GF(p); return (is_squarefree, degree)"""
    if P.degree() <= 0:
        return (True, P.degree())
    g = sp.gcd(P, P.diff())
    return (g.degree() == 0, P.degree())


def canonical_lift(F8):
    mon = {(8, 0): X**4, (7, 1): X**3 * Y, (6, 2): X**3 * Z, (5, 3): X**2 * Y * Z,
           (4, 4): X**2 * Z**2, (3, 5): X * Y * Z**2, (2, 6): X * Z**3, (1, 7): Y * Z**3, (0, 8): Z**4}
    P8 = Poly(F8, s, t)
    return expand(sum(P8.coeff_monomial(s**i * t**k) * m for (i, k), m in mon.items()))


def setup(p, j, N, G, Qlift):
    c = p**(2 * j)
    a = p**N
    F8 = expand((t**3 - c**3 * s**3) * G)
    q = X * Z - Y**2
    f = expand(canonical_lift(F8) + q * Qlift)
    assert expand(f.subs({X: s**2, Y: s * t, Z: t**2}, simultaneous=True) - F8) == 0
    Psi = expand(U**2 - f.subs({X: 1, Y: t, Z: t**2 + a * U}, simultaneous=True))
    return dict(p=p, j=j, N=N, c=c, a=a, F8=F8, f=f, Psi=Psi, G=G, Qlift=Qlift)


def check_M(D):
    """Newton polygon / reduction of Psi for the Gauss valuation (t generic, U integral)."""
    p, Psi = D['p'], D['Psi']
    PU = Poly(Psi, U)
    deg = PU.degree()
    coeffs = {k: PU.coeff_monomial(U**k) for k in range(deg + 1)}
    v = {k: minval(coeffs[k], (t,), p) for k in coeffs if coeffs[k] != 0}
    ok = True
    # U^2 coefficient is 1 + p*(...), U^1, U^3, U^4 coefficients divisible by p, U^0 valuation 0
    ok &= (v[2] == 0) and all(v[k] >= 1 for k in v if k not in (0, 2)) and v[0] == 0
    red = split_by_U(Psi, t, U, p)
    ok &= set(red.keys()) <= {0, 2} and red[2] == Poly(1, t, modulus=p)
    Fbar = -red[0]                      # U^2 = Fbar on M
    Gbar = Poly(expand(D['G'].subs(s, 1)), t, modulus=p)
    ok &= (Fbar == Poly(t**3, t, modulus=p) * Gbar)
    # normalisation of the cusp: w = U/t, w^2 = t*G(1,t)
    sf, dg = squarefree_deg(Poly(t, t, modulus=p) * Gbar, p)
    genusM = (dg - 1) // 2 if sf else None
    return dict(ok=bool(ok), vals=v, Fbar=Fbar, genusM=genusM, Gbar0=Gbar.eval(0))


def check_E(D, delta, mu):
    p, Psi = D['p'], D['Psi']
    PsiE = expand(Psi.subs({t: p**delta * tp, U: p**mu * Up}, simultaneous=True) / sp.Integer(p)**(2 * mu))
    mv = minval(PsiE, (tp, Up), p)
    if mv is None or mv < 0:
        return dict(ok=False, reason='non-integral tail equation, minval=%s' % mv)
    red = split_by_U(PsiE, tp, Up, p)
    if not (set(red.keys()) <= {0, 1, 2}) or red.get(2) != Poly(1, tp, modulus=p):
        return dict(ok=False, reason='reduction not monic quadratic in Up: keys %s' % sorted(red.keys()))
    zero = Poly(0, tp, modulus=p)
    alpha = -red.get(1, zero)
    beta = -red.get(0, zero)
    disc = alpha**2 + 4 * beta
    sf, dg = squarefree_deg(disc, p)
    genus = (dg - 1) // 2 if sf else None
    # check identity dPsi/dU (scaled) = p^mu * dPsiE/dUp
    lhs = expand(sp.diff(Psi, U).subs({t: p**delta * tp, U: p**mu * Up}, simultaneous=True))
    rhs = expand(p**mu * sp.diff(PsiE, Up))
    ident = (expand(lhs - rhs) == 0)
    return dict(ok=bool(genus == 1 and ident), PsiE=PsiE, alpha=alpha, beta=beta, disc=disc,
                genusE=genus, eta_shift=delta - mu, ident=ident, reason='')


def check_annulus(D, delta):
    """On 0 < v(t) < delta with v(U) = 3 v(t)/2, the only dominant monomials of Psi are U^2 and t^3."""
    p, Psi = D['p'], D['Psi']
    P = Poly(Psi, t, U)
    dom = []
    bad = []
    for (k, i), cf in P.terms():
        v0 = vp(cf, p)
        # L(r) = v0 + k r + 1.5 i r ; compare with 3r on (0,delta)
        L0 = sp.Rational(v0)
        Ld = sp.Rational(v0) + k * delta + sp.Rational(3, 2) * i * delta
        diff0 = L0 - 0
        diffd = Ld - 3 * delta
        if (k, i) in ((0, 2), (3, 0)):
            dom.append(((k, i), v0))
            continue
        if not (diff0 >= 0 and diffd >= 0 and (diff0 > 0 or diffd > 0)):
            bad.append(((k, i), v0, diff0, diffd))
    ok = (len(bad) == 0) and all(v0 == 0 for _, v0 in dom) and len(dom) == 2
    return dict(ok=ok, dominant=dom, bad=bad)


def red_on_M(h, D, Mdat):
    """v_M(h) and reduction (A,B) with h == A + B U in k(M) (after dividing by p^v)."""
    p = D['p']
    v0 = minval(h, (t, U), p)
    if v0 is None:
        return None, None
    hh = expand(h / sp.Integer(p)**v0)
    cf = split_by_U(hh, t, U, p)
    A, B = normal_form(cf, Poly(0, t, modulus=p), Mdat['Fbar'], t, p)
    if A.is_zero and B.is_zero:
        return ('>', v0), None
    return v0, (A, B)


def red_on_E(h, D, Edat, delta, mu):
    p = D['p']
    hE = expand(h.subs({t: p**delta * tp, U: p**mu * Up}, simultaneous=True))
    v0 = minval(hE, (tp, Up), p)
    if v0 is None:
        return None, None
    hh = expand(hE / sp.Integer(p)**v0)
    cf = split_by_U(hh, tp, Up, p)
    A, B = normal_form(cf, Edat['alpha'], Edat['beta'], tp, p)
    if A.is_zero and B.is_zero:
        return ('>', v0), None
    return v0, (A, B)


def vec(AB, x, p, maxdeg=12):
    A, B = AB
    out = []
    for P in (A, B):
        cs = [0] * (maxdeg + 1)
        for (e,), cc in P.terms():
            cs[e] = int(cc) % p
        out += cs
    return out


def rank_mod_p(rows, p):
    M = Matrix(rows)
    # rank over GF(p) via sympy
    from sympy.polys.matrices import DomainMatrix
    from sympy import GF
    dm = DomainMatrix.from_Matrix(M).convert_to(GF(p))
    return dm.rank()


def stable_lattice(D, Mdat, Edat, delta, mu, funcs, k):
    """funcs: weighted basis functions h_i (sections h_i * eta^k). Return exponents e_i with
    stable basis p^{e_i} h_i eta^k, plus verification of membership and saturation."""
    p = D['p']
    sh = k * (delta - mu)          # v_E(eta^k)
    info = []
    for h in funcs:
        vM, rM = red_on_M(h, D, Mdat)
        vE, rE = red_on_E(h, D, Edat, delta, mu)
        info.append((h, vM, rM, vE, rE))
    exps = []
    for (h, vM, rM, vE, rE) in info:
        vMn = vM if not isinstance(vM, tuple) else vM[1] + 1
        vEn = (vE if not isinstance(vE, tuple) else vE[1] + 1) + sh
        exps.append(max(0, -vMn, -vEn))
    # membership + reductions of scaled elements
    rowsM, rowsE, details = [], [], []
    for (h, vM, rM, vE, rE), e in zip(info, exps):
        vMs = (vM if not isinstance(vM, tuple) else None)
        vEs = (vE if not isinstance(vE, tuple) else None)
        # exact valuations of scaled section
        totM = None if vMs is None else vMs + e
        totE = None if vEs is None else vEs + e + sh
        lowM = (vM[1] + 1 + e) if isinstance(vM, tuple) else totM
        lowE = (vE[1] + 1 + e + sh) if isinstance(vE, tuple) else totE
        member = (lowM >= 0) and (lowE >= 0)
        rowsM.append(vec(rM, t, p) if (totM == 0) else [0] * 26)
        rowsE.append(vec(rE, tp, p) if (totE == 0) else [0] * 26)
        details.append(dict(h=str(h), e=e, vM=str(vM), vE_func=str(vE), vE_section=str(totE if totE is not None else ('>=', lowE)), member=member))
    rows = [rm + re for rm, re in zip(rowsM, rowsE)]
    rk = rank_mod_p(rows, p)
    return dict(exps=exps, details=details, saturated=(rk == len(funcs)), rank=rk,
                all_members=all(d['member'] for d in details))


def petri(D, e1, e2):
    """Petri matrix Sym^2 Lambda1 -> Lambda2 in the stable bases.
    Lambda1 basis: p^{e1[i]} * (X, Y, Z)[i] * eta;  Lambda2 basis: p^{e2[i]} * (X^2,XY,Y^2,YZ,Z^2,U)[i] * eta^2.
    Relation in A_2: XZ = Y^2 + a U."""
    p, a = D['p'], D['a']
    lin = [X, Y, Z]
    W2 = [X**2, X * Y, Y**2, Y * Z, Z**2]
    cols = []
    pairs = [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)]
    for (i, k) in pairs:
        prod = expand(lin[i] * lin[k])
        coef = sp.Integer(p)**(e1[i] + e1[k])
        vecw = [0] * 6
        Pm = Poly(prod, X, Y, Z)
        for mon, cc in Pm.terms():
            m = X**mon[0] * Y**mon[1] * Z**mon[2]
            if m == X * Z:
                vecw[2] += cc; vecw[5] += cc * a
            else:
                vecw[W2.index(m)] += cc
        cols.append([coef * vecw[r] / sp.Integer(p)**e2[r] for r in range(6)])
    Mx = Matrix(6, 6, lambda r, cidx: cols[cidx][r])
    det = Mx.det()
    # determinantal divisors -> elementary divisor valuations
    dvals = []
    for kk in range(1, 7):
        best = None
        for R in itertools.combinations(range(6), kk):
            for C in itertools.combinations(range(6), kk):
                mdet = Mx.extract(list(R), list(C)).det()
                if mdet != 0:
                    vv = vp(mdet, p)
                    best = vv if best is None else min(best, vv)
        dvals.append(best)
    elem = [dvals[0]] + [dvals[i] - dvals[i - 1] for i in range(1, 6)]
    return Mx, det, vp(det, p), elem


def run_case(p, j, N, G, Qlift, regimes, verbose=False):
    D = setup(p, j, N, G, Qlift)
    Mdat = check_M(D)
    res = dict(p=p, j=j, N=N, Qlift=str(Qlift), M_ok=Mdat['ok'], genusM=Mdat['genusM'])
    chosen = None
    tried = []
    for (delta, mu) in regimes:
        if delta <= 0 or mu <= 0 or 2 * mu != 3 * delta:
            continue
        Edat = check_E(D, delta, mu)
        tried.append(((delta, mu), Edat['ok'], Edat.get('reason', '')))
        if Edat['ok']:
            chosen = (delta, mu, Edat)
            break
    res['tried'] = tried
    if chosen is None:
        res['status'] = 'no elliptic tail found at tried scalings'
        return res
    delta, mu, Edat = chosen
    ann = check_annulus(D, delta)
    n = sp.Rational(delta, 2)
    a = D['a']
    z = t**2 + a * U
    L1 = stable_lattice(D, Mdat, Edat, delta, mu, [sp.Integer(1), t, z], 1)
    L2 = stable_lattice(D, Mdat, Edat, delta, mu, [sp.Integer(1), t, t**2, t * z, z**2, U], 2)
    Mx, det, vdet, elem = petri(D, L1['exps'], L2['exps'])
    res.update(dict(status='ok', delta=delta, mu=mu, tail_alpha=str(Edat['alpha'].as_expr()),
                    tail_beta=str(Edat['beta'].as_expr()), genusE=Edat['genusE'],
                    eta_vE=Edat['eta_shift'], annulus_ok=ann['ok'], annulus_bad=ann['bad'],
                    thickness_n=str(n), L1_exps=L1['exps'], L1_saturated=L1['saturated'], L1_members=L1['all_members'],
                    L2_exps=L2['exps'], L2_saturated=L2['saturated'], L2_members=L2['all_members'],
                    det=str(sp.factorint(abs(det))) + (' (neg)' if det < 0 else ''), v_det=vdet,
                    elementary_divisor_vals=elem, m=str(vdet - 2 * n)))
    if verbose:
        res['L1_details'] = L1['details']
        res['L2_details'] = L2['details']
    return res


if __name__ == '__main__':
    G = s * (t**4 - s**4)
    # lifts f = f0 + q*Q ; g1(t) := d f/dZ (1,t,t^2) is printed for each
    lifts = {
        'canon(f0)': sp.Integer(0),
        'B(f0+XY*q)': X * Y,
        'A(f0+2X^2*q)': 2 * X**2,
    }
    out = []
    for p in (5, 7):
        for j in (1, 2, 3):
            for N in range(1, 11):
                for name, Q in lifts.items():
                    regs = [(2 * j, 3 * j)]
                    if N % 3 == 0:
                        regs.append((2 * N // 3, N))
                    regs.append((2 * N, 3 * N))
                    r = run_case(p, j, N, G, Q, regs, verbose=False)
                    D = setup(p, j, N, G, Q)
                    g1 = sp.expand(sp.diff(D['f'], Z).subs({X: 1, Y: t, Z: t**2}, simultaneous=True))
                    r['g1'] = str(g1)
                    r['lift'] = name
                    out.append(r)
                    if r['status'] == 'ok':
                        print(f"p={p} j={j} N={N:2d} lift={name:13s} g1={str(g1):28s} (delta,mu)=({r['delta']},{r['mu']}) "
                              f"gM={r['genusM']} gE={r['genusE']} ann={r['annulus_ok']} n={r['thickness_n']} "
                              f"L1exp={r['L1_exps']} sat1={r['L1_saturated']} L2exp={r['L2_exps']} sat2={r['L2_saturated']} "
                              f"v(det)={r['v_det']} elem={r['elementary_divisor_vals']} m={r['m']}")
                    else:
                        print(f"p={p} j={j} N={N:2d} lift={name:13s} g1={str(g1):28s} STATUS: {r['status']} tried={r['tried']}")
    with open(__file__.replace('.py', '_results.json'), 'w') as fh:
        json.dump(out, fh, indent=1, default=str)
