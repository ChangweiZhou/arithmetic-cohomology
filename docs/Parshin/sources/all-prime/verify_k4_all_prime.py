#!/usr/bin/env python3
"""Exact regressions for the all-prime K4 pencil iteration.

Run: python verify_k4_all_prime.py --output k4_all_prime_verification.txt
Requires Python >= 3.10 and SymPy. No input data files or network are used.

These checks verify polynomial identities, homogenization, finite-field
regressions and inequality algebra. They DO NOT verify properness of a moduli
stack, the existence of the integral comparison model, vertical Cartier
comparison, stable reduction, Hodge metrics, or analytic convergence.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import platform
from pathlib import Path

import sympy as s

D_COEFFICIENTS = [
    -461689330549653504, 0, 0, -81757485618167808, 8816983743135744,
    0, -3343941277581312, 436257008123904, 221194305404928,
    -38681280774144, 3393309376512, 6722974384128, 314914111488,
    -341090500608, -60618571776, 388104192, 1144192256, 141769728,
    8045632, 228984, 3058, 15,
]
Q_COEFFICIENTS = [
    -162, -648, -648, -324, 1431, 2889, 1836, -216, -3564, -3780,
    -1404, 1404, 2904, 2040, 96, -816, -968, -392, 64, 128, 104, 24,
]


def poly_value(coefficients: list[int], value: int) -> int:
    result = 0
    for coefficient in reversed(coefficients):
        result = result * value + coefficient
    return result


def valuation(value: int, prime: int) -> int:
    if value == 0:
        raise ValueError('The valuation of zero is not a finite integer.')
    value = abs(value)
    exponent = 0
    while value % prime == 0:
        value //= prime
        exponent += 1
    return exponent


def run_checks() -> tuple[list[str], list[tuple[int, int, int, int]]]:
    results: list[str] = []

    def check(name: str, condition: object) -> None:
        if not bool(condition):
            raise AssertionError(name)
        results.append(f'PASS {len(results) + 1:02d}: {name}')

    n, y, x, z, U, V, k = s.symbols('n y x z U V k')
    D = sum(s.Integer(c) * n**i for i, c in enumerate(D_COEFFICIENTS))
    q = sum(s.Integer(c) * y**i for i, c in enumerate(Q_COEFFICIENTS))
    PD, PQ = s.Poly(D, n), s.Poly(q, y)
    a = 2*y**4 - 3
    b = 2*y**5 + 4*y**4 - 6*y - 3
    denominator = y*b*(y-1)
    X, N = -b/a, 4*a*a/denominator
    H = x**4 + 2*y**4 + 3*z**4
    F0 = x*y*z*(x+y+z)
    F = H+n*F0

    check('D has degree 21, leading coefficient 15 and content 1',
          PD.degree() == 21 and PD.LC() == 15 and PD.content() == 1)
    check('q has degree 21 and leading coefficient 24',
          PQ.degree() == 21 and PQ.LC() == 24)
    check('D(0) = -2^46 3^8', D_COEFFICIENTS[0] == -2**46*3**8)
    check('q is squarefree over Q', s.degree(s.gcd(q, s.diff(q, y)), y) == 0)
    check('D is squarefree over Q', s.degree(s.gcd(D, s.diff(D, n)), n) == 0)
    check('critical coordinate denominators are coprime to q',
          s.degree(s.gcd(q, a*b*y*(y-1)), y) == 0)
    check('parameter norm resultant is exactly 2^20 3^24 D',
          s.expand(s.resultant(q, n*denominator-4*a*a, y)-2**20*3**24*D) == 0)

    def zero_mod_q(expression: s.Expr) -> bool:
        numerator, den = s.cancel(expression).as_numer_denom()
        return s.rem(numerator, q, y) == 0 and s.degree(s.gcd(den, q), y) == 0

    check('four homogeneous singularity equations vanish at critical roots',
          all(zero_mod_q(expr.subs({x: X, z: 1, n: N}))
              for expr in [F, s.diff(F, x), s.diff(F, y), s.diff(F, z)]))
    hessian = s.det(s.hessian(F.subs(z, 1), (x, y)))
    hnum, hden = s.cancel(hessian.subs({x: X, n: N})).as_numer_denom()
    check('Hessian numerator and denominator do not vanish at critical roots',
          s.degree(s.gcd(q, hnum*hden), y) == 0)
    dnum, dden = s.cancel(F0.subs({x: X, z: 1})).as_numer_denom()
    check('parameter derivative is nonzero at critical roots',
          s.degree(s.gcd(q, dnum*dden), y) == 0)

    nodes = [(0,0,1), (0,1,0), (0,1,-1), (1,0,0), (1,0,-1), (1,-1,0)]
    coordinates = (x, y, z)
    check('the six listed central points satisfy the singularity equations',
          all(F0.subs(dict(zip(coordinates, pt))) == 0 and
              all(s.diff(F0, c).subs(dict(zip(coordinates, pt))) == 0
                  for c in coordinates) for pt in nodes))
    check('the perturbation is nonzero at each central node',
          [int(H.subs(dict(zip(coordinates, pt)))) for pt in nodes] == [3,2,5,1,4,3])
    hessian_values = []
    for pt in nodes:
        j = next(i for i, val in enumerate(pt) if val != 0)
        affine = F0.subs(coordinates[j], 1)
        remaining = tuple(c for i, c in enumerate(coordinates) if i != j)
        point = {coordinates[i]: s.Rational(pt[i], pt[j]) for i in range(3) if i != j}
        hessian_values.append(s.det(s.hessian(affine, remaining)).subs(point))
    check('all six central affine Hessians are nonzero', all(h != 0 for h in hessian_values))

    Dh = sum(s.Integer(c)*U**i*V**(21-i) for i, c in enumerate(D_COEFFICIENTS))
    boundary = V**6*Dh
    check('D_h has homogeneous degree 21',
          {sum(m) for m, _ in s.Poly(Dh, U, V).terms()} == {21})
    check('V^6 D_h has homogeneous degree 27',
          {sum(m) for m, _ in s.Poly(boundary, U, V).terms()} == {27})
    check('dehomogenization at V=1 recovers D', s.expand(Dh.subs({U:n, V:1})-D) == 0)
    check('homogenization is V^21 D(U/V)', s.cancel(Dh-V**21*D.subs(n,U/V)) == 0)
    check('the infinity multiplicity is exactly 6 with leading term 15 V^6',
          s.Poly(boundary.subs(U,1),V).terms()[-1] == ((6,),s.Integer(15)))
    check('the boundary section is primitive over Z', s.Poly(boundary,U,V).content() == 1)
    check('simultaneous coordinate scaling changes the boundary value by k^27',
          s.expand(boundary.subs({U:k*U,V:k*V}, simultaneous=True)-k**27*boundary) == 0)
    check('primitive equation coefficients have content gcd(U,V) in every specialization',
          s.Poly(V*H+U*F0, x,y,z).terms() == [((4,0,0),V), ((2,1,1),U), ((1,2,1),U), ((1,1,2),U), ((0,4,0),2*V), ((0,0,4),3*V)])
    check('reciprocal equation scales by numerator U',
          s.expand(V*H+U*F0-U*(F0+(V/U)*H)) == 0)
    check('bounded-chart equation scales by denominator V',
          s.expand(V*H+U*F0-V*(H+(U/V)*F0)) == 0)
    check('each determinant frame therefore scales with exponent 3',
          (U*s.eye(3)).det() == U**3 and (V*s.eye(3)).det() == V**3)
    check('same-frame Gram determinant transition has exponent 6',
          ((U/V)*s.eye(3)).det()**2 == (U/V)**6)

    check('all 21 polynomial growth coefficient inequalities hold',
          all(abs(D_COEFFICIENTS[i]) <= 15*256**(21-i) for i in range(21)))
    check('geometric-series lower coefficient is 10 at t>=1024',
          15*(1-s.Rational(1,4)/(1-s.Rational(1,4))) == 10)
    dstar = abs(D_COEFFICIENTS[0])-sum(abs(c) for c in D_COEFFICIENTS[1:])
    check('nonconstant coefficient sum is 94625377822476217',
          sum(abs(c) for c in D_COEFFICIENTS[1:]) == 94625377822476217)
    check('the compact-chart coefficient margin is positive and exact',
          dstar == 367063952727177287 and dstar > 0)

    p = 5
    derivative_coeffs = [i*D_COEFFICIENTS[i] for i in range(1,len(D_COEFFICIENTS))]
    check('5 divides the previously excluded integer B',
          (30*359*727*43*53*14593*2450779*185142479719*8594249235424298607373) % 5 == 0)
    check('D(4)=0 and Dprime(4)=2 modulo 5',
          poly_value(D_COEFFICIENTS,4) % p == 0 and poly_value(derivative_coeffs,4) % p == 2)
    root, modulus = 4, 5
    table: list[tuple[int,int,int,int]] = []
    for exponent in range(1,9):
        candidates = [root+j*modulus for j in range(p)
                      if poly_value(D_COEFFICIENTS,root+j*modulus) % (modulus*p) == 0]
        check(f'Hensel step {exponent}: exactly one lift modulo 5^{exponent+1}', len(candidates) == 1)
        root = candidates[0]
        trial = root+modulus
        val = valuation(poly_value(D_COEFFICIENTS,trial),p)
        check(f'Hensel regression {exponent}: valuation of D({trial}) is exactly {exponent}',val == exponent)
        table.append((exponent,root,trial,val))
        modulus *= p

    Lu,Lv,LL,LP,LC,LD,LM,J,Delta,delta,theta = s.symbols(
        'Lu Lv LL LP LC LD LM J Delta delta theta',real=True)
    # LC=C_partial, LD=log(10) or log(dstar), LM=log(mstar), LP=log(2pi).
    height = 3*Lu-s.Rational(3,2)*LL-s.Rational(3,2)*LP-J
    finite_lower = 21*Lu+6*Lv+LD-LC
    old_e_upper = 12*height-Delta-delta+12*LP
    new_e_upper = (s.Rational(5,7)*Delta-delta-s.Rational(72,7)*Lv-18*LL-12*J
                   +s.Rational(12,7)*(LC-LD)-6*LP)
    check('rational-tail closing has exactly the nonnegative boundary slack',
          s.expand(new_e_upper-old_e_upper-s.Rational(12,7)*(Delta-finite_lower)) == 0)
    check('the v=1 conclusion is the progression-free old slope 5/7',
          s.Rational(36,21)-1 == s.Rational(5,7))
    check('six nodes at denominator primes give coefficient -72/7',
          -s.Rational(36,21)*6 == -s.Rational(72,7))
    compact_height = 3*Lv-s.Rational(1,2)*LM-J
    compact_lower = 27*Lv+LD-LC
    compact_old = 12*compact_height-Delta-delta+12*LP
    compact_new = s.Rational(1,3)*Delta-delta-12*J+s.Rational(4,3)*(LC-LD)-6*LM+12*LP
    check('compact-chart closing has exactly the nonnegative boundary slack',
          s.expand(compact_new-compact_old-s.Rational(4,3)*(Delta-compact_lower)) == 0)
    slope = 36/(21+6*theta)-1
    check('rational-tail interpolating slope formula', s.cancel(slope-(15-6*theta)/(21+6*theta)) == 0)
    check('interpolating endpoint slopes are 5/7 and 1/3',
          slope.subs(theta,0) == s.Rational(5,7) and slope.subs(theta,1) == s.Rational(1,3))
    check('interpolating slope is strictly decreasing for theta>=0',
          s.cancel(s.diff(slope,theta)+216/(21+6*theta)**2) == 0)
    check('same-frame height expression is invariant under t=U/V transition',
          s.expand(3*Lu-s.Rational(1,2)*(6*(Lu-Lv)+LM)-(3*Lv-s.Rational(1,2)*LM)) == 0)
    check('arithmetic boundary total degree is 21+6=27',21+6 == 27)
    check('Hodge determinant degree gives compact slope 12*3/27-1=1/3',
          s.Rational(12*3,27)-1 == s.Rational(1,3))
    # Finite arithmetic identity used in normalized descent; not a geometric proof.
    e1,e2,f1,f2,d,c = s.symbols('e1 e2 f1 f2 d c')
    check('normalized ramification sum cancels extension degree',
          s.cancel(c*(e1*f1+e2*f2)/(e1*f1+e2*f2)-c) == 0)
    return results,table


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,default=Path('k4_all_prime_verification.txt'))
    args = parser.parse_args()
    args.output.parent.mkdir(parents=True, exist_ok=True)
    try:
        checks, table = run_checks()
    except Exception as exc:
        args.output.write_text(f'FAILED: {type(exc).__name__}: {exc}\n',encoding='utf-8')
        raise
    payload = json.dumps({'q':Q_COEFFICIENTS,'D':D_COEFFICIENTS},separators=(',',':')).encode()
    lines = [
        'K4 ALL-PRIME / RATIONAL-PARAMETER ITERATION: EXACT VERIFICATION',
        f'Python {platform.python_version()}; SymPy {s.__version__}',
        f'Coefficient-data SHA256: {hashlib.sha256(payload).hexdigest()}',
        '', *checks, '', f'ALL {len(checks)} EXACT CHECKS PASSED.', '',
        'Hensel regression (k, root modulo 5^(k+1), tested integer, v5(D)):',
        *[f'{k:2d}  {root:12d}  {n:12d}  {val:2d}' for k,root,n,val in table], '',
        'Scope: the script checks algebra and exact finite arithmetic only.',
        'Not checked by this script: existence of the proper comparison model,',
        'vertical Cartier domination, stable boundary realization, proper duality,',
        'Hodge integrals, period convergence, C_partial, m_star, or the analytic threshold.',
        'This report is not a Lean/kernel certificate and is not a peer review.',
    ]
    args.output.parent.mkdir(parents=True,exist_ok=True)
    args.output.write_text('\n'.join(lines)+'\n',encoding='utf-8')
    print(f'ALL {len(checks)} EXACT CHECKS PASSED. Report: {args.output}')


if __name__ == '__main__':
    main()
