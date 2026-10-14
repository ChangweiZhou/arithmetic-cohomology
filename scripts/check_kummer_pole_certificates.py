#!/usr/bin/env python3
"""Recompute the four integer Bezout polynomials checked by Lean."""
from pathlib import Path
import sympy as s

ROOT = Path(__file__).resolve().parents[1]
source = (ROOT/'RequestProject/Parshin/KummerStrictLoss/PoleCertificates.lean').read_text()
x = s.symbols('x')
num = -3*(x*x-16*x-48)**2*(x*x+16*x-48)**2
den = 64*x*(x*x-48)*(x*x+16)*(x*x+144)
pole = den/64

def expression(poly):
    terms = []
    for (degree,), coefficient in s.Poly(s.expand(poly), x).terms():
        term = f'({int(coefficient)})'
        term += f'*x^{degree}' if degree>1 else '*x' if degree else ''
        terms.append(term)
    return '+'.join(terms) if terms else '0'

for name, f, g, powers in [('numden',num,den,(48,6)),
                            ('simple',pole,s.diff(pole,x),(34,5))]:
    a,b,h = s.gcdex(f,g,x)
    assert h == 1
    scale = s.ilcm(*[v.q for v in s.Poly(a,x).all_coeffs()+s.Poly(b,x).all_coeffs()])
    assert scale == 2**powers[0]*3**powers[1]
    assert s.expand((scale*a)*f+(scale*b)*g-scale) == 0
    for suffix, polynomial in [('A',scale*a),('B',scale*b)]:
        assert f'def {name}{suffix} (x : R) := {expression(polynomial)}\n' in source
    print(f'{name}: exact Bezout identity, scalar 2^{powers[0]}*3^{powers[1]}')
