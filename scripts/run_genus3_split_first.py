#!/usr/bin/env python3
"""Construct an arithmetic polarization-switch candidate, with exact controls.

Requires SymPy. The geometric Prym/gluing theorems are cited external inputs;
this program checks equations, branch labels, smoothness and local expansions.
It does not assign uncomputed Arakelov quantities a value.
"""
import argparse
import hashlib
import itertools
import json
import math
from pathlib import Path

import sympy as s

from genus3_gluing_formula import gluing_coefficients, quartic, reconstruction_scalar

ROOT = Path(__file__).resolve().parents[1]
U, V = 451080529, 9184114578
CUSP_PRIMES = (229, 1091, 11471254229291)


def branch_quartic(x, z):
    return (z+16)*x**4+8*(z-4)*x**3-48*x*x+16*(z+4)*x-4*z+64


def opposite_root(q, z):
    a, b, c = 8*(z-4)/(z+16), -48/(z+16), 16*(z+4)/(z+16)
    resolvent = 80/(z+16)
    pair_sum = -(c+2*q*(b-resolvent)+a*q*q)/(a*q+2*q*q+resolvent)
    return pair_sum-q


def modulus_value(expr, p):
    num, den = s.fraction(s.cancel(expr))
    return int(num)*pow(int(den), -1, p) % p


def curve_over_split_residue(z, q, i, p):
    """Same global root labels, specialized at a completely split prime."""
    z, q, i = map(s.Integer, (z, q, i))
    reduce = lambda e: s.Integer(modulus_value(e, p))
    a = reduce(8*(z-4)/(z+16))
    d = reduce((64-4*z)/(z+16))
    opp = reduce(opposite_root(q, z))
    S = lambda x: x*x+(a+q+opp)*x+d/(q*opp)
    delta = reduce(i*3456*z*(z*z+144)/((z+16)**3*(q-opp)*S(q)*S(opp)))
    qp = reduce((-a-q-opp+delta)/2)
    qm = reduce((-a-q-opp-delta)/2)
    r1, r2 = reduce(-8/(z-4)), reduce(-(z+4)/4)
    D = reduce((qp-r2)/(qp-opp))
    mobius = lambda x: reduce(D*(x-opp)/(x-r2))
    beta, h1, h2 = mobius(qm), mobius(r1), mobius(q)
    aa, bb = reduce(-h1-h2), reduce(h1*h2)
    lam_b = reduce(V*(z-4)*(r2-r1)*branch_quartic(r2, z)*D*(r2-opp))
    lam_e = reduce(-27*i)
    chi = reduce(lam_e/lam_b)
    sigma = reduce(-lam_e*reconstruction_scalar(-1, beta, aa, bb))
    coeff = {m: reduce(c*chi**(m[0]//2))
             for m, c in gluing_coefficients(-1, beta, aa, bb).items()}
    return {'z': int(z), 'q': int(q), 'i': int(i), 'opposite': int(opp),
            'qplus': int(qp), 'qminus': int(qm), 'beta': int(beta),
            'a': int(aa), 'b': int(bb), 'chi': int(chi), 'sigma': int(sigma),
            'coefficients': {','.join(map(str, m)): int(c) for m, c in coeff.items()}}, coeff


def run(output):
    checks = []

    def check(label, condition):
        if not condition:
            raise AssertionError(label)
        checks.append(label)

    x, y, z, k, t, h, g, A, eta = s.symbols('x y z k t h g A eta')
    P = z**3+k*k*z*z+144*z+16*k*k
    K = -z*(z*z+144)/(z*z+16)
    L = s.factor(K+z+16)
    J = z-4
    r1, r2 = -8/J, -(z+4)/4
    R = branch_quartic(x, z)
    B = L*(2*x*x-z)+8*J*(x+2)
    Q = (4*L*(z+16)*x**4+32*L*J*x**3
         +(-4*L*z*(z+16)+64*L*J+64*J*J)*x*x
         +(-16*L*z*J+256*J*J)*x
         +L*z*z*(z+16)-32*L*z*J+256*J*J+16*K*J*J)
    zero = lambda e: s.cancel(e) == 0
    check('cubic resolvent parameterization', zero(P.subs(k*k, K)))
    check('quadratic discriminant parameter', zero(L-16*J*J/(z*z+16)))
    check('two rational genus-two branch points', zero(B-2*L*(x-r1)*(x-r2)))
    check('short quartic factor', zero(Q-64*J*J*R/(z*z+16)))
    check('short genus-two twist', zero(2*U*k*J*B*Q
          -(64*J*J/(z*z+16))**2*U*k*J*(x-r1)*(x-r2)*R))

    # Verify the actual inverse-matrix formula, not only its invariants.
    F = x*x-(4+t)*x+z/2-2*(4-z)/t
    G = x*x-(4-t)*x+z/2+2*(4-z)/t
    branch = x**4-8*x**3-k*k*x*x-16*x-4
    product_error = s.factor((F*G-branch).subs(k*k, t*t-z-16))
    check('source quadratic partition error exactly resolvent',
          zero(product_error-P.subs(k*k, t*t-z-16)/(4*t*t)))
    M = s.Matrix([[1, -4-t, z/2-2*(4-z)/t], [0, 2*k, 0],
                  [-1, 4-t, -z/2-2*(4-z)/t]])
    check('Prym coefficient matrix determinant', zero(M.det()-8*k*J/t))
    N = M.inv()
    aa, bb, cc = [sum(N[i, j]*[1, 2*x, x*x][i] for i in range(3))
                  for j in range(3)]
    error = s.together(bb*(bb*bb-aa*cc)-B*Q/(512*k**3*J**3))
    num = s.fraction(error)[0]
    rem = s.rem(s.Poly(num, t), s.Poly(t*t-L, t)).as_expr()
    check('Prym sextic is the actual inverse-matrix sextic',
          zero(rem.subs(k*k, K)))
    check('actual canonical genus-two curve has no extra normalization twist',
          zero((U*U*k*k*(z*z+16))**2*B*Q/(512*k**3*J**3*U**3)
               -U*k*(J*x+8)*(4*x+z+4)*R))
    check('resolvent discriminant', zero(s.discriminant(P, z)+64*(k**4-432)**2))
    check('quartic discriminant square class minus one',
          s.factor(s.discriminant(R, x)) == -3456**2*z*z*(z*z+144)**2)

    # The D4 resolvent gives all four roots over K(q,i), without a full S4 field.
    pR = s.Poly(R/(z+16), x)
    ar, br, cr, dr = [pR.nth(j) for j in (3, 2, 1, 0)]
    resR = x**3-br*x*x+(ar*cr-4*dr)*x+4*dr*br-cr*cr-dr*ar*ar
    check('D4 resolvent rational and conjugate roots', zero(resR
          -(x-80/(z+16))*((x+64/(z+16))**2+(12*z/(z+16))**2)))
    numeric_P = s.Poly(P.subs({k: s.Rational(V, U)}), z)
    integral_P = z**3+V*V*z*z+144*U**4*z+16*U**4*V*V
    check('integer cubic defining polynomial', zero(
          U**6*numeric_P.as_expr().subs(z, z/U**2)-integral_P))
    check('cubic irreducible certificate modulo5', s.Poly(integral_P, z, modulus=5).is_irreducible)
    for prime, residue in ((19, 15), (7, 2)):
        check(f'quartic Galois certificate uses an actual etale cubic prime at{prime}',
              modulus_value(numeric_P.as_expr().subs(z, residue), prime) == 0 and
              modulus_value(numeric_P.diff().as_expr().subs(z, residue), prime) != 0)
    check('quartic irreducible certificate at19 z15',
          s.Poly(R.subs(z, 15), x, modulus=19).is_irreducible)
    # A transposition excludes C4 and V4; the rational resolvent excludes S4/A4.
    f7 = s.Poly(R.subs(z, 2), x, modulus=7)
    check('D4 transposition certificate at7 z2',
          sorted((f.degree(), n) for f, n in s.factor_list(f7)[1]) == [(1, 1), (1, 1), (2, 1)])

    # Curve kernel: H=[r1]-[q], plus two matched root-pair divisors.
    # Genus-two 2-torsion = even subsets of six roots modulo complement.
    Hmask, v1mask, v2mask = (1 << 0) | (1 << 2), (1 << 1) | (1 << 3), (1 << 1) | (1 << 4)
    gens = [(0, Hmask), (1, v1mask), (2, v2mask)]
    e_pair = lambda a, b: ((a & 1)*((b >> 1) & 1)+((a >> 1) & 1)*(b & 1)) % 2
    pairing = lambda a, b: (e_pair(a[0], b[0])+(a[1] & b[1]).bit_count()) % 2
    check('actual divisor kernel generators are isotropic', all(pairing(a, b) == 0 for a in gens for b in gens))
    kernel = set()
    for bits in itertools.product((0, 1), repeat=3):
        ee, ss = 0, 0
        for include, (ev, sv) in zip(bits, gens):
            if include:
                ee, ss = ee ^ ev, ss ^ sv
        kernel.add((ee, min(ss, ss ^ 63)))
    check('actual divisor kernel has order8', len(kernel) == 8)

    # The actual D4 action fixes r1,r2 and permutes the four R roots.
    # Every second kernel disjoint from E[2] has G intersection B[2]=H,
    # where H is one of the fifteen nonzero root-pair classes.
    cyclic = (2, 4, 3, 5)  # q, qplus, q_opposite, qminus
    def action(n, sign):
        permutation = list(range(6))
        for j, label in enumerate(cyclic):
            permutation[label] = cyclic[(n+sign*j) % 4]
        return tuple(permutation)
    rotations = [action(n, 1) for n in range(4)]
    reflections = [action(n, -1) for n in range(4)]
    actions = rotations+reflections
    pairs = set(itertools.combinations(range(6), 2))
    tail = {0, 1, 2}
    kernel_orbits = []
    while pairs:
        seed = min(pairs)
        orbit = {tuple(sorted((perm[seed[0]], perm[seed[1]]))) for perm in actions}
        pairs.difference_update(orbit)
        mixed = sum(len(set(pair).intersection(tail)) == 1 for pair in orbit)
        check(f'D4 kernel orbit{seed} has at most3/4 mixed weight', 4*mixed <= 3*len(orbit))
        kernel_orbits.append({'representative': seed, 'orbit': sorted(orbit),
                             'mixed': mixed, 'size': len(orbit),
                             'mixed_fraction': str(s.Rational(mixed, len(orbit)))})
    check('D4 orbits cover all15 actual genus-two kernel lines', sum(o['size'] for o in kernel_orbits) == 15)
    check('two rational-plus-quartic orbits reach3/4', sum(o['mixed_fraction'] == '3/4' for o in kernel_orbits) == 2)

    # An attempted rational-root improvement has a visible arithmetic/archimedean
    # obstruction. Save the exact factors, rather than treating it as a new
    # successful stress row.
    qparam = s.symbols('q')
    f0q = (qparam*qparam+2)*(qparam*qparam+8*qparam-2)
    d1q = qparam**4-4*qparam**3+8*qparam*qparam+8*qparam+4
    d2q = 17*qparam**4+20*qparam**3-24*qparam*qparam-40*qparam+68
    zq = -16*(qparam-2)**2*(qparam+1)**2/f0q
    Nq = 4*(qparam-2)*(qparam+1)*(qparam*qparam+2*qparam+10)*(5*qparam*qparam-2*qparam+2)
    Dq = f0q*d1q*d2q
    cluster = qparam*qparam+2*qparam-2
    outside = (qparam*qparam-10*qparam-2)*(13*qparam**4-8*qparam**3+24*qparam*qparam+16*qparam+52)
    check('rational-root specialization is actual quartic root', zero(branch_quartic(qparam, zq)))
    check('rational-root source parameter and quadratic field cost', zero(K.subs(z, zq)-Nq*Nq/Dq))
    check('rational-root cusp factorization', zero((K*K-432).subs(z, zq)-16*cluster**3*outside**3/Dq**2))
    check('rational-root cluster factor is the simultaneous collision condition',
          zero((qparam+(zq+4)/4)-
               (qparam+1)*cluster*(qparam*qparam+2*qparam+10)/f0q))

    # A characteristic-zero smoothness witness valid for every q/i label.
    # z=65 is one prime of K; all four quartic roots split at this prime.
    p, zz = 89, 65
    check('split prime is on actual source resolvent', modulus_value(numeric_P.as_expr().subs(z, zz), p) == 0)
    qrts = (82, 33, 18, 17)
    irts = tuple(n for n in range(p) if n*n % p == p-1)
    check('all quartic labels at the split prime', all(int(R.subs({z: zz, x: q})) % p == 0 for q in qrts))
    witnesses, residue_degenerations = [], []
    char = lambda n: 0 if not int(n) % p else (1 if pow(int(n) % p, (p-1)//2, p) == 1 else -1)
    r1p, r2p = modulus_value(r1.subs(z, zz), p), modulus_value(r2.subs(z, zz), p)
    genus_two_points = p+sum(char(V*(zz-4)*(a-r1p)*(a-r2p)*branch_quartic(a, zz)) for a in range(p))+1+char(V*(zz-4)*(zz+16))
    elliptic_points = p+1+sum(char(a**3+9*a) for a in range(p))
    expected_trace = 2*(p+1)-genus_two_points-elliptic_points
    for qr, ir in itertools.product(qrts, irts):
        row, coeff = curve_over_split_residue(zz, qr, ir, p)
        a4 = coeff[(4, 0, 0)]
        quadratic = coeff[(2, 2, 0)]*y*y+coeff[(2, 1, 1)]*y+coeff[(2, 0, 2)]
        binary4 = sum(coeff[(0, j, 4-j)]*y**j for j in range(5))
        cover_disc = s.expand(quadratic**2-4*a4*binary4)
        bd = s.Poly(binary4, y, modulus=p)
        cd = s.Poly(cover_disc, y, modulus=p)
        d1 = int(s.discriminant(bd.as_expr(), y)) % p
        d2 = int(s.discriminant(cd.as_expr(), y)) % p
        # A cubic affine polynomial has one simple root at projective infinity.
        smooth = a4 != 0 and bd.degree() in (3, 4) and cd.degree() in (3, 4) and d1 != 0 and d2 != 0
        row.update({'p': p, 'quartic_discriminants': [d1, d2]})
        if smooth:
            check(f'global replacement smooth witness q{qr} i{ir}', row['sigma'] != 0)
            affine = sum(sum(c*pow(a, m[0], p)*pow(b, m[1], p) for m, c in coeff.items()) % p == 0
                         for a in range(p) for b in range(p))
            infinity = sum(sum(c*pow(a, m[0], p)*pow(b, m[1], p)*(0**m[2]) for m, c in coeff.items()) % p == 0
                           for a, b in [(a, 1) for a in range(p)]+[(1, 0)])
            trace = p+1-affine-infinity
            check(f'actual gluing central twist trace check q{qr} i{ir}', char(row['sigma'])*trace == expected_trace)
            row.update({'curve_points': affine+infinity, 'curve_trace': trace,
                        'twisted_curve_trace': char(row['sigma'])*trace,
                        'input_product_trace': expected_trace})
            witnesses.append(row)
        else:
            residue_degenerations.append(row)
    check('all eight generator specializations covered', len(witnesses)+len(residue_degenerations) == 8)
    check('generic global curve smooth in characteristic zero', len(witnesses) > 0)
    check('new reconstruction divisor at89 q18 both i labels',
          {(r['q'], r['i'], r['sigma']) for r in residue_degenerations} == {(18, 34, 0), (18, 55, 0)})

    # Hensel lifts turn this extra divisor into an exact ramification witness.
    modulus = p*p
    kk = V*pow(U, -1, modulus) % modulus
    pfun = lambda a: (a**3+kk*kk*a*a+144*a+16*kk*kk) % modulus
    pder = lambda a: (3*a*a+2*kk*kk*a+144) % modulus
    zlift = (zz-pfun(zz)*pow(pder(zz), -1, modulus)) % modulus
    qfun = lambda a: int(branch_quartic(a, zlift)) % modulus
    qder = lambda a: (4*(zlift+16)*a**3+24*(zlift-4)*a*a-96*a+16*(zlift+4)) % modulus
    qlift = (18-qfun(18)*pow(qder(18), -1, modulus)) % modulus
    ramification_witnesses = []
    for ir in irts:
        ilift = (ir-(ir*ir+1)*pow(2*ir, -1, modulus)) % modulus
        row, _ = curve_over_split_residue(zlift, qlift, ilift, modulus)
        check(f'new odd obstruction valuation at89 i{ir}', row['sigma'] % p == 0 and row['sigma'] != 0)
        row.update({'modulus': modulus, 'sigma_valuation': 1,
                    'base_prime': f'(89,z-65,q-18,i-{ir})',
                    'quadratic_reconstruction_ramifies': True})
        ramification_witnesses.append(row)
    check('source cusp polynomial is a unit at new obstruction prime89',
          (432*U**4-V**4) % p != 0 and U % p != 0 and V % p != 0)

    # Derive the stable limiting quartic from the gluing formula itself.
    # beta=1+eta², h2=1+g eta², h1=h; x=eta X, y=eta Y+Z.
    F_limit_series = s.Poly(s.expand(quartic(A, 1+eta*eta, -h-1-g*eta*eta,
                         h*(1+g*eta*eta), eta*x, eta*y+z, z)), eta)
    check('stable gluing expansion has no terms below eta6', all(F_limit_series.nth(j) == 0 for j in range(6)))
    limit_F = F_limit_series.nth(6)
    mu_series = s.Poly(s.expand(reconstruction_scalar(A, 1+eta*eta,
                                               -h-1-g*eta*eta, h*(1+g*eta*eta))), eta)
    check('reconstruction scalar vanishes to at least eta6', all(mu_series.nth(j) == 0 for j in range(6)))
    mu_unit = mu_series.nth(6)
    Hrel, Grel = h*h-h+s.Rational(1, 16), g*g-g+1

    def reduce_cyclotomic(expr):
        r = s.rem(s.Poly(s.expand(expr), g), s.Poly(Grel, g)).as_expr()
        return s.rem(s.Poly(r, h), s.Poly(Hrel, h)).as_expr()

    def norm_cyclotomic(expr):
        return s.factor(s.resultant(s.resultant(expr, Grel, g), Hrel, h))

    limits, exceptional = [], {2, 3}
    for alpha in (-1, 2, s.Rational(1, 2)):
        poly = s.Poly(limit_F.subs(A, alpha), x, y, z)
        matrix = s.zeros(3)
        variables = (x, y, z)
        for j in range(3):
            matrix[j, j] = reduce_cyclotomic(poly.coeff_monomial(variables[j]**4))
        for j, jj in itertools.combinations(range(3), 2):
            matrix[j, jj] = matrix[jj, j] = reduce_cyclotomic(
                poly.coeff_monomial(variables[j]**2*variables[jj]**2))/2
        check(f'limit alpha{alpha} is Ciani squared-coordinate matrix',
              reduce_cyclotomic(poly.as_expr()-(s.Matrix([x*x, y*y, z*z]).T*matrix*s.Matrix([x*x, y*y, z*z]))[0]) == 0)
        minors = []
        for size in range(1, 4):
            for support in itertools.combinations(range(3), size):
                det = reduce_cyclotomic(matrix.extract(support, support).det())
                norm = norm_cyclotomic(det)
                check(f'limit alpha{alpha} minor{support} has nonzero norm', norm != 0)
                bad = set(map(int, s.factorint(abs(s.numer(norm))))) | set(map(int, s.factorint(s.denom(norm))))
                exceptional.update(bad)
                check(f'limit alpha{alpha} minor{support} nonzero at every moving cusp', not bad.intersection(CUSP_PRIMES))
                minors.append({'support': support, 'determinant': str(det), 'norm': str(norm)})
        unit = reduce_cyclotomic(mu_unit.subs(A, alpha))
        unit_norm = norm_cyclotomic(unit)
        unit_bad = set(map(int, s.factorint(abs(s.numer(unit_norm))))) | set(map(int, s.factorint(s.denom(unit_norm))))
        check(f'limit alpha{alpha} obstruction leading unit at all three cusps', unit_norm != 0 and not unit_bad.intersection(CUSP_PRIMES))
        limits.append({'alpha': str(alpha), 'equation': str(poly.as_expr()),
                       'matrix': [[str(e) for e in row] for row in matrix.tolist()],
                       'principal_minors': minors, 'reconstruction_leading_unit_norm': str(unit_norm)})

    # Exact collision parameter and its stable elliptic tail.
    eps, w = s.symbols('eps w')
    sqrt3 = s.sqrt(3)
    zc = 4*sqrt3
    rp = -sqrt3-1
    tail_B = (32-16*sqrt3)*w*w+(4-4*sqrt3)*w-1
    tail_Q = (-18432+6144*sqrt3)*w-768*sqrt3
    for expr, order, expected in ((B, 2, tail_B), (Q, 1, tail_Q)):
        value = s.cancel(expr.subs({z: zc+eps, x: rp+eps*w}))
        num, den = s.fraction(value)
        np = s.Poly(num, eps)
        check(f'actual tail expansion order{order}', all(s.simplify(np.nth(j)) == 0 for j in range(order)) and
              s.simplify(np.nth(order)/den.subs(eps, 0)-expected) == 0)
    tail_roots = (-s.Rational(1, 4), (2+sqrt3)/4)
    tail_q = -(1+sqrt3)/16
    check('two exact rational tail slopes', all(s.simplify(tail_B.subs(w, r)) == 0 for r in tail_roots))
    check('quartic-cluster tail slope', s.simplify(tail_Q.subs(w, tail_q)) == 0)
    for ri, rj in (tail_roots, tuple(reversed(tail_roots))):
        hval = s.simplify((ri-tail_q)/(ri-rj))
        check(f'tail Legendre parameter {hval}', s.simplify(Hrel.subs(h, hval)) == 0)
    K_series = s.cancel(K.subs(z, zc+eps)+3*zc)
    knum, kden = s.fraction(K_series)
    check('base smoothing is exactly cubic in collision parameter', all(s.simplify(s.Poly(knum, eps).nth(j)) == 0 for j in range(3)) and
          s.simplify(s.Poly(knum, eps).nth(3)/kden.subs(eps, 0)) != 0)

    amplitude = math.prod(CUSP_PRIMES)
    check('signed arithmetic row identity', 432*U**4-V**4 == -864*amplitude*amplitude)
    prime_rows = []
    for p in CUSP_PRIMES:
        check(f'cusp prime {p} is prime', s.isprime(p))
        kval = V*pow(U, -1, p) % p
        zval = -kval*kval*pow(3, -1, p) % p
        root = (-2*(zval-4)*pow((kval*kval+zval+16) % p, -1, p)) % p
        Rmod = s.Poly(R.subs(z, zval), x, modulus=p)
        check(f'both rational branch points collide at{p}', modulus_value(r1.subs(z, zval), p) == root == modulus_value(r2.subs(z, zval), p))
        check(f'quartic root in cluster is simple at{p}', int(Rmod.eval(root)) % p == 0 and int(Rmod.diff().eval(root)) % p != 0)
        cofactor = s.exquo(Rmod, s.Poly(x-root, x, modulus=p))
        check(f'three outside roots distinct at{p}', int(s.discriminant(cofactor.as_expr(), x)) % p != 0)
        ii = 12*Rmod.nth(4)*Rmod.nth(0)-3*Rmod.nth(3)*Rmod.nth(1)+Rmod.nth(2)**2
        check(f'genus-two normalization j0 at{p}', int(ii) % p == 0)
        score = math.log(p)/3
        prime_rows.append({'p': p, 'z_residue': zval, 'collision_root': root,
            'outside_root_factor_degrees': sorted(f.degree() for f, n in s.factor_list(cofactor)[1]),
            'source_separating_contribution': score,
            'share': math.log(p)/math.log(amplitude),
            'normalized_place_weight_with_mixed_H': '3/4',
            'normalized_place_weight_with_unmixed_H': '1/4',
            'mixed_H_stable_limit': 'smooth Ciani quartic; all three possible alpha values checked',
            'central_obstruction_valuation_in_locally_normalized_collision_chart': 6,
            'actual_global_squareclass_parity_at_mixed_places': 'even; raw valuation may change by an even integer under coordinate normalization',
            'additional_quadratic_ramification_at_mixed_places': False,
            'unmixed_H_new_boundary_thickness': None})

    model = {
        'u': str(U), 'v': str(V), 'cubic_generator': 'z is the unique real root of z^3+(v/u)^2*z^2+144*z+16*(v/u)^2',
        'integral_cubic': str(integral_P),
        'genus_two_curve': 'w^2=v*(z-4)*(x+8/(z-4))*(x+(z+4)/4)*R_z(x)',
        'cleared_genus_two_curve': 'W^2=v*((z-4)*x+8)*(4*x+z+4)*R_z(x), W=2*w',
        'actual_Prym_coordinate_identification': 'W=v^2*(z^2+16)*y_Prym, with f=F, g=-u^2*G, h=2*v*x in the RR inverse-matrix formula; no extra square-root twist',
        'R_z': str(R), 'q': 'the smaller real root of R_z; approximately -8.616540538013957',
        'i': 'positive imaginary root of i^2+1',
        'L': 'Q(z,q,i), degree24 (D4 splitting field over the cubic field)',
        't': 'choose either root of t^2=16*(z-4)^2/(z^2+16); retained to define the ordered Prym construction',
        'L_with_ordered_prym': 'L(t), degree at most48; no claim that this quadratic is necessary',
        'r1': '-8/(z-4)', 'r2': '-(z+4)/4',
        'q_opposite': '-(c+2*q*(b-w0)+a*q^2)/(a*q+2*q^2+w0)-q, where (a,b,c)=(8*(z-4),-48,16*(z+4))/(z+16), w0=80/(z+16)',
        'remaining_quadratic': 'S(X)=X^2+(a+q+q_opposite)*X+d/(q*q_opposite), d=(64-4*z)/(z+16)',
        'delta': 'i*3456*z*(z^2+144)/((z+16)^3*(q-q_opposite)*S(q)*S(q_opposite))',
        'qplus_qminus': '(-a-q-q_opposite +/- delta)/2',
        'mobius': 'm(X)=D*(X-q_opposite)/(X-r2), D=(qplus-r2)/(qplus-q_opposite)',
        'normalized_parameters': 'alpha=-1, beta=m(qminus), a=-m(r1)-m(q), b=m(r1)*m(q)',
        'lambda_E': '-27*i; E is y^2=X^3+9X under X=3*i*x',
        'lambda_B': 'v*(z-4)*(r2-r1)*R_z(r2)*D*(r2-q_opposite)',
        'quartic_equation': 'F_chi=chi^2*C400*x^4+chi*(C220*y^2+C211*y*z+C202*z^2)*x^2+C040*y^4+C031*y^3*z+C022*y^2*z^2+C013*y*z^3+C004*z^4=0',
        'coefficients': 'scripts/genus3_gluing_formula.py, HSS equation (2.28)',
        'chi': 'lambda_E/lambda_B (curve involution twist)',
        'central_obstruction': 'sigma=-lambda_E*mu_paper=27*i*mu_paper; authors canonical formula differs from (2.56) by a minus sign',
        'whole_reconstruction_field': 'Kprime=L(t,sqrt(sigma)), degree at most96; specified tower, not a minimized field or a computed discriminant',
        'actual_second_kernel': 'generated by (0,[r1]-[q]), ([infinity]-[0],[r2]-[q_opposite]), ([infinity]-[1],[r2]-[qplus])',
        'polarization_geometry': 'HSS gluing theorem: order8 isotropic divisor kernel, quotient pullback polarization2; RR admissible-Prym identification is an external geometric input, not a Lean theorem',
    }
    result = {'status': 'explicit global candidate constructed; mixed-place smooth limits checked; full BMY score not evaluated',
        'checks_passed': len(checks), 'checks': checks, 'model': model,
        'generic_smoothness_witnesses': witnesses,
        'actual_D4_kernel_orbits': kernel_orbits,
        'split_first_two_step_mixed_weight_cap': '3/4 for every nonsplit second-kernel orbit; kernels meeting E[2] split E and cannot give good smooth limits',
        'full_cusp_erasure_design_rejected': True,
        'erasure_rejection_scope': 'the three split-first choices followed by one degree8 second quotient; unmixed H lies in an elliptic factor, whose quotient polarization becomes principal and forces a product',
        'rational_root_refinement_investigated': {
            'z(q)': str(zq), 'k_squared': 'N(q)^2/D(q)', 'N(q)': str(Nq), 'D(q)': str(Dq),
            'cluster_cusp_factor': str(cluster), 'outside_cusp_factors': str(outside),
            'cusp_parameter': 'k^4-432=16*cluster(q)^3*outside(q)^3/D(q)^2',
            'q_infinity_source_moduli_limit': 'k^2 -> 400/17, a smooth source limit',
            'Pell_refinement_rejected': 'making the cluster factor a small numerator by (n+d)^2-3*d^2=+/-1 forces q=n/d -> -1+sqrt(3), z^2 ->48 and k^4 ->432; archimedean degeneration returns',
            'stress_candidate_admitted': False},
        'new_residue_degenerations_at89': residue_degenerations,
        'new_reconstruction_ramification_at89': ramification_witnesses,
        'reconstruction_normalized_discriminant_increment_lower_bound': 'log(89)/24; two norm89 primes of the degree24 field; the ordered-Prym quadratic is unramified there',
        'score_penalty_from_this_new_ramification_lower_bound': 'log(89)/8',
        'stable_limits': limits,
        'stable_limit_exceptional_primes_union': sorted(exceptional),
        'moving_cusp_results': prime_rows,
        'maximum_mixed_place_weighted_source_boundary_removed': 0.75*math.log(amplitude)/3,
        'actual_global_boundary_saving': None,
        'full_metric_difference': None, 'full_field_discriminant': None,
        'global_BMY_scores_admitted': 0,
        'scope': 'An equation over a specified algebraic tower is now constructed. The 3/4 local weight is an orbit deduction using the irreducible quartic, not a claim that independently chosen local kernels define one curve. Remaining-place thickness and the complete finite and archimedean ledger are uncomputed.',
        'external_geometric_inputs': [
            'https://arxiv.org/html/1612.07033', 'https://arxiv.org/pdf/2005.03587'],
        'sha256': {f.name: hashlib.sha256(f.read_bytes()).hexdigest() for f in (Path(__file__), Path(__file__).with_name('genus3_gluing_formula.py'))}}
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({k: result[k] for k in ('status', 'checks_passed', 'stable_limit_exceptional_primes_union', 'global_BMY_scores_admitted')}, indent=2))


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', type=Path, default=ROOT/'docs/Parshin/sources/split_first_20261012/results.json')
    run(parser.parse_args().output)
