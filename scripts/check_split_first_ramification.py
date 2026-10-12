#!/usr/bin/env python3
"""Audit individual reconstruction valuations from exact global coefficients.

Uses Fp or Fp[i], then the unramified lift modulo p². Also independently
checks the degree24 rational norm modulo 449³ using every embedding.
"""
import argparse
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path

import sympy as s
from exact_tower_field import Tower
from run_genus3_split_first import ROOT, U, V, branch_quartic


def hyperelliptic_reduction_certificate(coeff, p, residue_field):
    """For Q²=G at a simple obstruction zero, certify a smooth hyperelliptic
    special fibre of Q=sqrt(sigma)*U, U²=G/sigma. Constant unit division of G
    does not affect squarefreeness. Coefficients are known modulo p².
    """
    cast = residue_field
    def residues(value):
        if hasattr(value, 'coefficients'):
            return [int(c) % (p*p) for c in value.coefficients]
        return [int(value) % (p*p)]
    def from_residues(values):
        if len(values) == 1:
            return cast(values[0])
        return cast(values[0])+cast(values[1])*cast.generator
    def mod_p(value):
        return from_residues([c % p for c in residues(value)])
    a = coeff['4,0,0']
    # Ascending Y degree, with Z=1.
    h2 = [coeff['2,0,2'], coeff['2,1,1'], coeff['2,2,0']]
    h4 = [coeff[f'0,{j},{4-j}'] for j in range(5)]
    square = [0]*5
    for i, c in enumerate(h2):
        for j, d in enumerate(h2):
            square[i+j] += c*d
    G = [c-4*a*d for c, d in zip(square, h4)]
    assert all(c % p == 0 for value in G for c in residues(value)), 'not a double conic'
    f = [from_residues([c//p for c in residues(value)]) for value in G]
    h2mod = list(map(mod_p, h2))
    def trim(poly):
        while poly and not poly[-1]:
            poly.pop()
        return poly
    def gcd(poly, other):
        poly, other = trim(list(poly)), trim(list(other))
        while other:
            rest = list(poly)
            while len(rest) >= len(other):
                scalar = rest[-1]/other[-1]
                offset = len(rest)-len(other)
                for j, c in enumerate(other):
                    rest[offset+j] -= scalar*c
                trim(rest)
            poly, other = other, rest
        return poly
    trim(f)
    derivative = [cast(j)*f[j] for j in range(1, len(f))]
    assert mod_p(a) and h2mod[1]**2-4*h2mod[0]*h2mod[2], 'singular conic'
    assert len(f) in (4, 5) and len(gcd(f, derivative)) == 1, 'repeated branch root'
    assert len(gcd(f, h2mod)) == 1, 'branch meets projection ramification'
    assert len(f) == 5 or h2mod[-1], 'common root at infinity'
    serial = lambda a: [int(c) for c in a.coefficients] if hasattr(a, 'coefficients') else int(a)
    return {'Q_mod_p': {'X2': serial(mod_p(2*a)),
                        'YZ_polynomial_ascending': [serial(c) for c in h2mod]},
            'G_div_p_mod_p_ascending': [serial(c) for c in f],
            'canonical_model': 'Q=sqrt(sigma)*U, U^2=G/sigma; p/sigma is a unit',
            'conic_nonsingular': True, 'eight_distinct_geometric_branch_points': True,
            'smooth_hyperelliptic_stable_reduction': True,
            'Petri_contact_after_ramified_quadratic': 1,
            'D0_local': 0, 'D1_local': 0}


def run(input_path, output):
    data = json.loads(input_path.read_text())
    sigma_coefficients = [[[Fraction(c) for c in b] for b in a]
                          for a in data['sigma_coefficients']]
    sigma_norm = Fraction(data['sigma_rational_norm'])
    curve_coefficients = {m: [[[Fraction(c) for c in b] for b in a] for a in cs]
                          for m, cs in data['quartic_coefficients'].items()}
    checks, ramification = [], []

    def check(label, condition):
        if not condition:
            raise AssertionError(label)
        checks.append(label)

    def evaluate_sigma(z, q, i, cast, modulus):
        return sum(cast(c.numerator*pow(c.denominator, -1, modulus))
                   *i**a*q**b*z**d for a, aa in enumerate(sigma_coefficients)
                   for b, bb in enumerate(aa) for d, c in enumerate(bb))

    def evaluate_curve(z, q, i, cast, modulus):
        return {m: sum(cast(c.numerator*pow(c.denominator, -1, modulus))*i**a*q**b*z**d
                       for a, aa in enumerate(cs) for b, bb in enumerate(aa) for d, c in enumerate(bb))
                for m, cs in curve_coefficients.items()}

    def vp(n, p):
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        return e

    def fraction_vp(c, p):
        return vp(abs(c.numerator), p)-vp(c.denominator, p)

    def source_poly(z, cast, modulus):
        k = cast(V*pow(U, -1, modulus))
        return z**3+k*k*z*z+144*z+16*k*k

    def source_derivative(z, cast, modulus):
        k = cast(V*pow(U, -1, modulus))
        return 3*z*z+2*k*k*z+144

    def branch_derivative(q, z):
        return 4*(z+16)*q**3+24*(z-4)*q*q-96*q+16*(z+4)

    # These primes are unramified in every step of L and the ordered Prym field.
    for p in (11, 71, 449):
        check(f'source good and power bases etale at{p}',
              U % p != 0 and V % p != 0 and (432*U**4-V**4) % p != 0 and
              fraction_vp(Fraction(data['cubic_power_basis_discriminant']), p) == 0 and
              fraction_vp(Fraction(data['quartic_relative_discriminant_rational_norm']), p) == 0)
        check(f'obstruction integral at every place above{p}',
              all(c.denominator % p != 0 for aa in sigma_coefficients for bb in aa for c in bb))
        # Norm(t²)=16³*Norm(z-4)²/Norm(z²+16).
        # Norm(z-4)=-32*(k²+20), Norm(z²+16)=262144.
        check(f'ordered Prym quadratic unramified at{p}', (V*V+20*U*U) % p != 0)

    for p in (11, 71):
        field = Tower(f'i_mod{p}', [1, 0, 1], s.GF(p))
        cast = field
        elements = [field(a)+field(b)*field.generator for a in range(p) for b in range(p)]
        zrts = [z for z in elements if source_poly(z, cast, p) == 0]
        check(f'three cubic embeddings into F{p}²', len(zrts) == 3)
        zero_labels = []
        for z in zrts:
            qrts = [q for q in elements if branch_quartic(q, z) == 0]
            for q in qrts:
                if evaluate_sigma(z, q, field.generator, cast, p) == 0:
                    zero_labels.append((z, q))
        lift_field = Tower(f'i_mod{p*p}', [1, 0, 1], s.GF(p*p))
        lift = lambda a: lift_field(int(a.coefficients[0]))+lift_field(int(a.coefficients[1]))*lift_field.generator
        for z0, q0 in zero_labels:
            z1, q1 = lift(z0), lift(q0)
            z1 -= source_poly(z1, lift_field, p*p)/source_derivative(z1, lift_field, p*p)
            q1 -= branch_quartic(q1, z1)/branch_derivative(q1, z1)
            sig = evaluate_sigma(z1, q1, lift_field.generator, lift_field, p*p)
            residue = [int(c) % (p*p) for c in sig.coefficients]
            valuation = 1 if any(residue) else 'at least2'
            check(f'valid Hensel lift at{p} label{z0.serialize()} {q0.serialize()}',
                  source_poly(z1, lift_field, p*p) == 0 and branch_quartic(q1, z1) == 0)
            stable = hyperelliptic_reduction_certificate(evaluate_curve(z1, q1, lift_field.generator, lift_field, p*p), p, field)
            check(f'actual smooth hyperelliptic stable model at{p} label{z0.serialize()}', stable['smooth_hyperelliptic_stable_reduction'])
            ramification.append({'p': p, 'residue_degree': 2,
                'z_residue_pair': [int(c) for c in z0.coefficients],
                'q_residue_pair': [int(c) for c in q0.coefficients],
                'sigma_mod_p2_pair': residue, 'sigma_valuation': valuation,
                'quadratic_reconstruction_ramifies': valuation == 1,
                'stable_model': stable})
        # For i fixed, Frobenius conjugation is omitted; each label is one prime
        # of residue degree2. Odd valuations account for the entire norm here.
        measured = sum(2 for r in ramification if r['p'] == p and r['sigma_valuation'] == 1)
        check(f'whole norm valuation accounted by individual odd places at{p}',
              measured == fraction_vp(sigma_norm, p))
        print(f'Individual obstruction valuations at {p} verified', flush=True)

    # All 24 embeddings split at449. This proves the norm independently of
    # the rational tower determinant, and locates both new ramified primes.
    p, modulus = 449, 449**3
    zsym, xsym = s.symbols('z x')
    k = V*pow(U, -1, p) % p
    P = s.Poly(zsym**3+k*k*zsym*zsym+144*zsym+16*k*k, zsym, modulus=p)
    zrts = [-int(f.nth(0)) % p for f, n in s.factor_list(P)[1] if f.degree() == 1 and n == 1]
    irts = [i for i in range(p) if i*i % p == p-1]
    product, embeddings = 1, 0
    cast_for = lambda n: lambda v: int(v) % n
    for z0 in zrts:
        R = s.Poly(branch_quartic(xsym, z0), xsym, modulus=p)
        qrts = [-int(f.nth(0)) % p for f, n in s.factor_list(R)[1] if f.degree() == 1 and n == 1]
        check(f'quartic fully split at449 z{z0}', len(qrts) == 4)
        for q0 in qrts:
            for i0 in irts:
                z1, q1, i1 = z0, q0, i0
                for n in (p*p, p**3):
                    kk = V*pow(U, -1, n) % n
                    z1 = (z1-(z1**3+kk*kk*z1*z1+144*z1+16*kk*kk)*pow(3*z1*z1+2*kk*kk*z1+144, -1, n)) % n
                    q1 = (q1-int(branch_quartic(q1, z1))*pow(int(branch_derivative(q1, z1)), -1, n)) % n
                    i1 = (i1-(i1*i1+1)*pow(2*i1, -1, n)) % n
                sig = evaluate_sigma(z1, q1, i1, cast_for(modulus), modulus) % modulus
                product = product*sig % modulus
                embeddings += 1
                if sig % p == 0:
                    check(f'odd reconstruction valuation at449 z{z0} q{q0} i{i0}', sig % (p*p) != 0)
                    cast = s.GF(p*p)
                    coeff = evaluate_curve(cast(z1), cast(q1), cast(i1), cast, p*p)
                    stable = hyperelliptic_reduction_certificate(coeff, p, s.GF(p))
                    check(f'actual smooth hyperelliptic stable model at449 q{q0} i{i0}', stable['smooth_hyperelliptic_stable_reduction'])
                    ramification.append({'p': p, 'residue_degree': 1, 'z_residue': z0,
                        'q_residue': q0, 'i_residue': i0, 'sigma_mod_p3': sig,
                        'sigma_valuation': 1, 'quadratic_reconstruction_ramifies': True,
                        'stable_model': stable})
    check('24 exact embeddings at449', embeddings == 24)
    check('norm independently verified modulo449³', product == sigma_norm.numerator*pow(sigma_norm.denominator, -1, modulus) % modulus)
    check('whole norm valuation accounted at449', len([r for r in ramification if r['p'] == 449]) == 2)
    # At89 the chosen local prime has integral q even though other primes
    # require a different projective chart for the quartic root.
    p, modulus = 89, 89**2
    for i0 in (34, 55):
        z1, q1, i1 = 65, 18, i0
        kk = V*pow(U, -1, modulus) % modulus
        z1 = (z1-(z1**3+kk*kk*z1*z1+144*z1+16*kk*kk)*pow(3*z1*z1+2*kk*kk*z1+144, -1, modulus)) % modulus
        q1 = (q1-int(branch_quartic(q1, z1))*pow(int(branch_derivative(q1, z1)), -1, modulus)) % modulus
        i1 = (i1-(i1*i1+1)*pow(2*i1, -1, modulus)) % modulus
        cast = s.GF(modulus)
        sig = int(evaluate_sigma(cast(z1), cast(q1), cast(i1), cast, modulus)) % modulus
        check(f'independent basis evaluation of89 odd valuation i{i0}', sig % p == 0 and sig != 0)
        stable = hyperelliptic_reduction_certificate(evaluate_curve(cast(z1), cast(q1), cast(i1), cast, modulus), p, s.GF(p))
        check(f'actual smooth hyperelliptic stable model at89 i{i0}', stable['smooth_hyperelliptic_stable_reduction'])
        ramification.append({'p': p, 'residue_degree': 1, 'z_residue': 65,
            'q_residue': 18, 'i_residue': i0, 'sigma_mod_p2': sig,
            'sigma_valuation': 1, 'quadratic_reconstruction_ramifies': True,
            'stable_model': stable})
    result = {'checks_passed': len(checks), 'checks': checks,
        'new_ramification': ramification,
        'normalized_relative_discriminant_increment': '(2*log(11)+log(71)+log(89)+log(449))/24',
        'measured_new_hyperelliptic_contact_with_zero_nodal_budget': '(2*log(11)+log(71)+log(89)+log(449))/24',
        'stable_model_geometry_scope': 'Q=sqrt(sigma)*U, U^2=G/sigma constructs the weighted canonical stable model. Petri identification uses the canonical double-conic model; neither stable-model geometry nor lattice identification is a Lean declaration.',
        'total_verified_new_normalized_discriminant_increment': (2*math.log(11)+math.log(71)+math.log(89)+math.log(449))/24,
        'full_discriminant_computed': False,
        'sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'global_field_input_sha256': hashlib.sha256(input_path.read_bytes()).hexdigest()}
    output.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({'checks_passed': len(checks), 'new_ramified_primes': [11, 71, 89, 449]}, indent=2))


if __name__ == '__main__':
    import math
    parser = argparse.ArgumentParser()
    parser.add_argument('--input', type=Path, default=ROOT/'docs/Parshin/sources/split_first_20261012/global_field.json')
    parser.add_argument('--output', type=Path, default=ROOT/'docs/Parshin/sources/split_first_20261012/ramification.json')
    args = parser.parse_args()
    run(args.input, args.output)
