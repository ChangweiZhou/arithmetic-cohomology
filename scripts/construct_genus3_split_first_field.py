#!/usr/bin/env python3
"""Expand the actual replacement coefficients in Q(z,q,i), degree24.

The output is an exact power-basis description, not decimal interpolation.
It also computes the rational norm of the actual reconstruction obstruction.
Run run_genus3_split_first.py for independent residue and local controls.
"""
import argparse
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path

from exact_tower_field import Tower
from genus3_gluing_formula import gluing_coefficients, reconstruction_scalar
from run_genus3_split_first import ROOT, U, V, branch_quartic, opposite_root


def run(output):
    k = Fraction(V, U)
    K = Tower('z', [16*k*k, 144, k*k, 1])
    z = K.generator
    F = Tower('q', [(64-4*z)/(z+16), 16*(z+4)/(z+16), -48/(z+16),
                     8*(z-4)/(z+16), 1], K)
    L = Tower('i', [1, 0, 1], F)
    z, q, i = L(z), L(F.generator), L.generator
    check = lambda condition: None if condition else (_ for _ in ()).throw(AssertionError())
    check(z**3+k*k*z*z+144*z+16*k*k == 0)
    check(branch_quartic(q, z) == 0)
    check(i*i == -1)
    print('Exact degree24 field initialized', flush=True)
    opp = opposite_root(q, z)
    a, d = 8*(z-4)/(z+16), (64-4*z)/(z+16)
    S = lambda x: x*x+(a+q+opp)*x+d/(q*opp)
    delta = i*3456*z*(z*z+144)/((z+16)**3*(q-opp)*S(q)*S(opp))
    qp, qm = (-a-q-opp+delta)/2, (-a-q-opp-delta)/2
    check(all(branch_quartic(root, z) == 0 for root in (q, opp, qp, qm)))
    check(q+opp+qp+qm == -a)
    print('All four globally labelled roots verified exactly', flush=True)
    r1, r2 = -8/(z-4), -(z+4)/4
    D = (qp-r2)/(qp-opp)
    mobius = lambda x: D*(x-opp)/(x-r2)
    beta, h1, h2 = mobius(qm), mobius(r1), mobius(q)
    aa, bb = -h1-h2, h1*h2
    lam_b = V*(z-4)*(r2-r1)*branch_quartic(r2, z)*D*(r2-opp)
    lam_e = -27*i
    chi = lam_e/lam_b
    mu = reconstruction_scalar(-1, beta, aa, bb)
    sigma = -lam_e*mu
    check(bool(sigma))
    print('Actual scalar and curve involution twist computed', flush=True)
    coefficients = {','.join(map(str, monomial)): (c*chi**(monomial[0]//2)).serialize()
                    for monomial, c in gluing_coefficients(-1, beta, aa, bb).items()}
    norm = sigma.rational_norm()
    check(norm != 0)
    print('Rational obstruction norm computed', flush=True)
    # The norm alone cannot identify which valuations are odd. In particular
    # its 89-adic valuation is even although two individual valuations are odd.
    def valuation(n, p):
        exponent = 0
        while n % p == 0:
            n //= p
            exponent += 1
        return exponent

    result = {
        'field': 'L=Q(z,q,i), basis i^a q^b z^c, 0<=a<2, 0<=b<4, 0<=c<3',
        'coefficient_array_order': '[i exponent][q exponent][z exponent]',
        'source_u': str(U), 'source_v': str(V),
        'defining_polynomials': {
            'z': [str(c) for c in K.polynomial],
            'q': [c.serialize() for c in F.polynomial],
            'i': ['1', '0', '1']},
        'selected_embedding': {'z': 'unique real root', 'q': 'smaller real root', 'i': '+sqrt(-1)'},
        'quartic_coefficients': coefficients,
        'sigma_coefficients': sigma.serialize(),
        'sigma_rational_norm': str(norm),
        'sigma_norm_numerator_digits': len(str(abs(norm.numerator))),
        'sigma_norm_denominator_digits': len(str(norm.denominator)),
        'sigma_norm_is_square': math.isqrt(norm.numerator)**2 == norm.numerator and math.isqrt(norm.denominator)**2 == norm.denominator,
        'sigma_norm_89_valuation': valuation(abs(norm.numerator), 89)-valuation(norm.denominator, 89),
        'sigma_norm_fully_factored': False,
        'cubic_power_basis_discriminant': str(-64*(k**4-432)**2),
        'quartic_relative_discriminant_rational_norm': str((-3456**2*z*z*(z*z+144)**2/(z+16)**6).rational_norm()),
        'full_field_discriminant': None,
        'whole_curve_reconstruction_field': 'L(t,sqrt(sigma)), t^2=16*(z-4)^2/(z^2+16)',
        'checks': ['three actual field relations', 'all four quartic roots',
                   'sum of roots', 'sigma nonzero', 'exact rational norm nonzero'],
        'sha256': {f.name: hashlib.sha256(f.read_bytes()).hexdigest() for f in
                    (Path(__file__), Path(__file__).with_name('exact_tower_field.py'))}}
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({k: result[k] for k in ('sigma_norm_numerator_digits',
                     'sigma_norm_denominator_digits', 'sigma_norm_89_valuation')}, indent=2))


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', type=Path, default=ROOT/'docs/Parshin/sources/split_first_20261012/global_field.json')
    run(parser.parse_args().output)
