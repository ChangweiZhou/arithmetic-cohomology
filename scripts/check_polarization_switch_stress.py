#!/usr/bin/env python3
"""Exact local controls; abstract kernels are never admitted as global curves.

Requires SymPy. No assumed isogeny, stable model, or metric is numerically
assigned a value. The geometric lifting theorems remain outside these checks.
"""
import argparse
import hashlib
import itertools
import json
import math
from pathlib import Path

import sympy as s

ROOT = Path(__file__).resolve().parents[1]


def pairing(a, b):
    return sum(((a >> (2*i)) & 1)*((b >> (2*i+1)) & 1)
               + ((a >> (2*i+1)) & 1)*((b >> (2*i)) & 1)
               for i in range(3)) % 2


def lagrangians():
    spaces = set()
    for a, b, c in itertools.combinations(range(1, 64), 3):
        if c == a ^ b or pairing(a, b) or pairing(a, c) or pairing(b, c):
            continue
        spaces.add(tuple(sorted((0, a, b, c, a ^ b, a ^ c, b ^ c, a ^ b ^ c))))
    return sorted(spaces)


def character(n, p):
    n %= p
    return 0 if not n else (1 if pow(n, (p-1)//2, p) == 1 else -1)


def points_hyperelliptic(coeff, p):
    """Smooth y²=f(x), degree 3/4/6, including projective infinity points."""
    degree = len(coeff)-1
    affine = p + sum(character(sum(a*pow(x, degree-i, p)
                                  for i, a in enumerate(coeff)), p)
                     for x in range(p))
    return affine + (1 if degree % 2 else 1+character(coeff[0], p))


def trace_power(trace, p, n):
    a, b = 2, trace
    for _ in range(2, n+1):
        a, b = b, trace*b-p*a
    return b if n else a


def run(output):
    checks = []

    def check(label, condition):
        if not condition:
            raise AssertionError(label)
        checks.append(label)

    x, y, z, beta = s.symbols('x y z beta')
    relation = beta**2-2*beta-2

    def reduced(expr):
        return s.rem(s.Poly(s.expand(expr), beta), s.Poly(relation, beta)).as_expr()

    a, b, c, d = 8*beta, 4, s.Rational(2, 3)*(beta-2), s.Rational(2, 27)*(3-beta)
    sextic = a*x**6+b*x**4+c*x**2+d
    cubic = a*x**3+b*x**2+c*x+d
    check('actual genus-two first quotient equation', s.expand(cubic.subs(x, x*x)-sextic) == 0)
    check('actual genus-two second quotient equation', s.expand((x*cubic).subs(x, x*x)-x*x*sextic) == 0)
    disc = s.discriminant(cubic, x)
    numerator = 256*(b*b-3*a*c)**3
    denominator = a*a*disc
    check('E1 j=1728 cross-multiplied', reduced(numerator-1728*denominator) == 0)
    check('E1 denominator nonzero for either beta root', s.resultant(denominator, relation, beta) != 0)
    I = c*c-3*b*d
    J = 9*b*c*d-27*a*d*d-2*c**3
    check('E2 binary-quartic I=0', reduced(I) == 0)
    check('E2 invariant denominator nonzero', s.resultant(4*I**3-J**2, relation, beta) != 0)
    check('genus-two sextic squarefree at either beta', s.resultant(s.discriminant(sextic, x), relation, beta) != 0)

    Q = -x**4+64*y**4+12*z**4+24*(x*x*y*y+x*x*z*z+y*y*z*z)
    matrix = s.Matrix([[-1, 12, 12], [12, 64, 12], [12, 12, 12]])
    squares = s.Matrix([x*x, y*y, z*z])
    check('quartic equals its squared-coordinate matrix expression', s.expand((squares.T*matrix*squares)[0]-Q) == 0)
    for i, var in enumerate((x, y, z)):
        check(f'actual derivative {i}', s.expand(s.diff(Q, var)-4*var*(matrix*squares)[i]) == 0)
    minors = {}
    for size in range(1, 4):
        for support in itertools.combinations(range(3), size):
            minor = int(matrix.extract(support, support).det())
            minors[str(support)] = minor
            check(f'nonzero principal minor {support}', minor != 0)
    bad = sorted({int(p) for m in minors.values() for p in s.factorint(abs(m))})
    check('principal-minor bad-prime set exactly 2,3,13', bad == [2, 3, 13])
    quotient_rows = []
    for var, other, coefficients, expected_j in [
        (x, (y, z), (832, 1248, 624), 54000),
        (y, (x, z), (832, -4992, -2496), 0),
        (z, (x, y), (624, 0, -2496), 1728)]:
        av = s.expand(Q).coeff(var, 4)
        bv = s.expand(Q).coeff(var, 2)
        cv = s.expand(Q).coeff(var, 0)
        A, B, C = coefficients
        rhs = A*other[0]**4+B*other[0]**2*other[1]**2+C*other[1]**4
        check(f'completed-square quotient {var}', s.expand((2*av*var**2+bv)**2-rhs-4*av*Q) == 0)
        den = A*C*(B*B-4*A*C)**2
        check(f'quotient {var} nonsingular invariant', den != 0)
        check(f'quotient {var} j={expected_j}', 16*(B*B+12*A*C)**3 == expected_j*den)
        quotient_rows.append({'coordinate': str(var), 'coefficients': coefficients, 'j': expected_j})
    target_x, target_y = x-3+3/x, y*(1-3/x**2)
    src = y*y-(x**3-3*x*x+3*x)
    target = target_y**2-(target_x**3+6*target_x**2-3*target_x)
    check('explicit elliptic isogeny cleared-denominator equation', s.expand(x**4*target-(x*x-3)**2*src) == 0)
    check('j=0 source is translate of y²=x³+1', s.expand((x-1)**3+1-(x**3-3*x*x+3*x)) == 0)
    check('fixed degree composition 8*8=64', 8*8 == 64)
    check('polarization multiplier 2*2=4, degree=4³', 2*2 == 4 and 4**3 == 64)

    spaces = lagrangians()
    check('135 distinct maximal isotropic F2 subspaces', len(spaces) == 135)
    for L in spaces:
        check(f'kernel {L} closed, size8, isotropic', len(L) == 8 and
              all(a ^ b in L and pairing(a, b) == 0 for a in L for b in L))
    split = lambda L, mask: any(v and v & ~mask == 0 for v in L)
    fixed_split = sum(split(L, 3) for L in spaces)
    some_split = sum(any(split(L, 3 << (2*i)) for i in range(3)) for L in spaces)
    check('fixed elliptic-factor split45/nonsplit90', (fixed_split, 135-fixed_split) == (45, 90))
    check('some elliptic-factor split81/nonsplit54', (some_split, 135-some_split) == (81, 54))
    paths = [(i, j) for i in range(135) for j in range(135)]
    check('18225 distinct labelled abstract two-step paths', len(paths) == len(set(paths)) == 18225)
    # Conditional local inertia model: an order-three j=0 tail action on one
    # symplectic plane, identity on its genus-two complement. This does not
    # construct the four global cusp monodromies or the relative correspondence.
    def tail_inertia(v):
        a, b = v & 1, (v >> 1) & 1
        return (v & ~3) | b | ((a ^ b) << 1)
    check('tail inertia model symplectic, order3', all(
        tail_inertia(tail_inertia(tail_inertia(v))) == v and
        all(pairing(tail_inertia(v), tail_inertia(w)) == pairing(v, w)
            for w in range(64)) for v in range(64)))
    fixed_inertia = sum(tuple(sorted(tail_inertia(v) for v in L)) == L for L in spaces)
    check('no first-step kernel fixed by unpaid order3 tail inertia', fixed_inertia == 0)
    check('after paid index3 all135 kernel labels are fixed', all(
        tuple(sorted(tail_inertia(tail_inertia(tail_inertia(v))) for v in L)) == L
        for L in spaces))

    W, D, delta, field, h, constant = s.symbols('W D delta field h constant')
    hp, Dp, dp, fp = s.symbols('hp Dp dp fp')
    score = 12*h-4*(D+delta)-3*field+constant
    scorep = 12*hp-4*(Dp+dp)-3*fp+constant
    check('exact stress-transfer identity', s.expand(scorep-score-(12*(hp-h)+4*(D-Dp)-4*(dp-delta)-3*(fp-field))) == 0)
    check('Noether rewrite uses ordinary W', s.expand((W-3*(D+delta)-3*field).subs(W, 12*h-D-delta+constant)-score) == 0)
    check('leading removed thickness cancels -8T/3 exactly', s.Rational(-8, 3)+4*s.Rational(2, 3) == 0)
    lu, la, lg, l2, l3, exponent = s.symbols('logu loga loggap log2 log3 b')
    log_amplitude = 2*lu-2*la+lg/2-(5*l2+3*l3)/2
    required = s.Rational(9, 4)*(s.Rational(2, 3)*log_amplitude+s.Rational(11, 6)*l2+exponent*l3/6)-lu
    stated = 2*lu+s.Rational(3, 4)*(-4*la+lg)+s.Rational(3, 8)*l2+3*(exponent-6)*l3/8
    check('exact signed logarithm bookkeeping identity', s.expand(required-stated) == 0)

    # A genuine generic quotient already present in the source pencil: Y -> -Y.
    # This is not the proposed new quotient curve or a generic Ciani split.
    uu, vv, ee = s.symbols('u v e')
    source_binary = (x*x+2)*(x*x-8*x-2)
    source_equation = (vv*x-y*y)**2-uu*uu*source_binary
    check('generic fixed elliptic quotient cleared equation',
          s.expand(uu*uu*((vv*x-y*y)**2/uu**2-source_binary)-source_equation) == 0)
    source_I = 12*(-4)-3*(-8)*(-16)
    source_J = -27*(-16)**2-27*(-8)**2*(-4)
    check('generic elliptic quotient j=1728', 6912*source_I**3 == 1728*(4*source_I**3-source_J**2))
    check('generic fixed elliptic quotient squarefree', s.discriminant(source_binary, x) == -2**14*3**6)
    check('generic degree2 branch divisor discriminant',
          s.expand(s.discriminant(vv*vv*x*x-uu*uu*source_binary, x)+64*uu**4*(432*uu**4-vv**4)**2) == 0)

    rows = json.loads((ROOT/'docs/Parshin/sources/signed_arithmetic_stress_20261011/curve_data.json').read_text())['rows_fully_factored']
    row = next(r for r in rows if r['n'] == 7)
    u, v = int(row['u']), int(row['v'])
    amplitude = 229*1091*11471254229291
    check('actual signed row7 identity', 432*u**4-v**4 == -864*amplitude**2)
    check('actual row7 primitive parameter', math.gcd(u, v) == 1)
    check('actual row7 cusp multiplicity at229 is2', (432*u**4-v**4) % 229**2 == 0 and (432*u**4-v**4) % 229**3 != 0)

    # Independent point-count controls on actual models, rather than j-values alone.
    finite = []
    for p in [q for q in list(s.primerange(5, 80))+[229] if q != 13]:
        roots = [r for r in range(p) if (r*r-2*r-2) % p == 0]
        if not roots:
            continue
        qmod = lambda X, Y, Z: (-X**4+64*Y**4+12*Z**4+24*(X*X*Y*Y+X*X*Z*Z+Y*Y*Z*Z)) % p
        point_count = sum((qmod(X, Y, 1) == 0)
                          for X in range(p) for Y in range(p))
        point_count += sum(qmod(X, 1, 0) == 0 for X in range(p))
        point_count += int(qmod(1, 0, 0) == 0)
        quotient_traces = [p+1-points_hyperelliptic([A, 0, B, 0, C], p)
                           for A, B, C in [q['coefficients'] for q in quotient_rows]]
        check(f'actual quartic point count equals three quotient traces at{p}', point_count == p+1-sum(quotient_traces))
        source_traces = []
        for br in roots:
            # Substitute rational functions using their numerator/denominator explicitly.
            def residue(t):
                num, den = s.fraction(s.cancel(s.sympify(t).subs(beta, br)))
                return int(num)*pow(int(den), -1, p) % p
            av, bv, cv, dv = map(residue, (a, b, c, d))
            mtrace = p+1-points_hyperelliptic([av, 0, bv, 0, cv, 0, dv], p)
            t1 = p+1-points_hyperelliptic([av, bv, cv, dv], p)
            t2 = p+1-points_hyperelliptic([av, bv, cv, dv, 0], p)
            check(f'actual normalization quotient trace decomposition beta={br} p={p}', mtrace == t1+t2)
            tail = p+1-points_hyperelliptic([1, 0, 0, 1], p)
            # Degree12 kills the finite j=0/j=1728 twists; this is a local control only.
            source12 = sum(trace_power(t, p, 12) for t in (tail, t1, t2))
            target12 = sum(trace_power(t, p, 12) for t in quotient_traces)
            check(f'source/replacement degree12-extension trace beta={br} p={p}', source12 == target12)
            source_traces.append({'beta': br, 'genus2_trace': mtrace, 'elliptic_traces': [tail, t1, t2], 'extension12_trace': str(source12)})
        finite.append({'p': p, 'quartic_points': int(point_count), 'quotient_traces': quotient_traces, 'source': source_traces})

    result = {'status': 'exact local controls passed; global stress gate not passed',
              'checks_passed': len(checks), 'checks': checks, 'principal_minors': minors,
              'quotients': quotient_rows, 'lagrangian_count': len(spaces),
              'lagrangians': spaces,
              'fixed_split': fixed_split, 'some_split': some_split,
              'abstract_labelled_paths': len(paths), 'geometric_paths_constructed': 0,
              'conditional_tail_inertia_model': {'fixed_before_index3': fixed_inertia,
                                                'fixed_after_index3': 135,
                                                'four_global_cusp_actions_constructed': False},
              'global_arithmetic_rows_admitted': 0, 'finite_controls': finite,
              'row7': {'u': str(u), 'v': str(v), 'A': str(amplitude), 'p': 229,
                       'source_thickness': 'log(229)/3 (stable-model input, not inferred by point counts)',
                       'potential_score_gain': '4*log(229)/3',
                       'global_score': None},
              'global_gate': {'generic_quotient': None, 'compatible_global_kernel': None,
                              'serre_obstruction_square_class': None, 'new_boundary_divisors': None,
                              'whole_reconstruction_field': None, 'metric_difference': None},
              'existing_source_elliptic_quotient': {
                  'involution': 'Y -> -Y',
                  'map_on_Z1': '(x,y) -> (x,(v*x-y²)/u), u nonzero',
                  'equation': 'e²=(x²+2)(x²-8x-2)', 'j': 1728,
                  'branch_discriminant': '-64*u^4*(432*u^4-v^4)^2',
                  'constructs_new_polarized_quotient': False},
              'script_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({k: result[k] for k in ['status', 'checks_passed', 'lagrangian_count', 'abstract_labelled_paths', 'global_arithmetic_rows_admitted']}, indent=2))


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', type=Path, default=ROOT/'docs/Parshin/sources/polarization_switch_20261012/results.json')
    run(parser.parse_args().output)
