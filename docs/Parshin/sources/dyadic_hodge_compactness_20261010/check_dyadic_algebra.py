#!/usr/bin/env python3
"""Exact symbolic/valuation regression tests for DYADIC_HODGE_COMPACTNESS.

This script checks *only* polynomial identities, normalized 2-adic arithmetic,
and the sign/scalar of the Hodge frame change. It does NOT compute stable models,
their Hodge lattices, a uniform M, or any analytic delta invariant.
"""
import json
from fractions import Fraction
from math import gcd
from pathlib import Path
import sympy as sp

z,y,w,a,nu=sp.symbols('z y w a nu', nonzero=True)
F=(z-y*y)**2-a*a*(1+z**4)
G=(nu*nu*z-w*w)**2-(1+z**4)
sub={a:nu**-2,y:w/nu}
assert sp.simplify(F.subs(sub)*nu**4-G)==0
assert sp.simplify(sp.diff(F,z).subs(sub)*nu**4-sp.diff(G,z))==0
assert sp.simplify(a.subs({a:nu**-2})*nu**3-nu)==0
# At a nonzero singularity, y=0 and z^2 = 1/(2 a^2).
t=sp.symbols('t')
F_y0=sp.expand(F.subs(y,0))
assert sp.simplify(F_y0.subs(z**4,t**2).subs(z**2,t).subs(t,1/(2*a*a))-(1-4*a**4)/(4*a*a))==0
assert sp.simplify((nu**8-4).subs(nu,sp.sqrt(2)*t) - 4*(4*t**8-1))==0
# Arithmetic table for all small coprime primitive rationals, not a proof.
def v2(n):
    assert n
    n=abs(n); k=0
    while n%2==0:
        n//=2; k+=1
    return k

num=0
cases={'integral':0,'denominator':0}
max_v2_Q=0
for v in range(1,151):
    for u in range(-150,151):
        if u==0 or gcd(u,v)!=1:
            continue
        num+=1
        # Original discriminant criticality never hits a 2-adic parameter.
        assert 4*u**4 != v**4
        Q=4*u**4-v**4
        # v odd --> Q odd; v even --> Q has 2-adic order exactly 2.
        assert v2(Q)==(0 if v%2 else 2)
        max_v2_Q=max(max_v2_Q,v2(Q))
        if v2(u)>=v2(v):
            cases['integral']+=1
            # v2(4a^4) = 2+4v2(a) >=2 cannot equal v2(1)=0.
            assert 2+4*(v2(u)-v2(v))>=2
            assert v2(v)==0
        else:
            cases['denominator']+=1
            assert v2(u)==0
            m=v2(v)
            # nu^2=1/a has valuation m, nu=sqrt(2)*t means v2(t)=(m-1)/2>=0
            assert m>=1
            assert Fraction(m-1,2)>=0
            # Critical at nu^8=4, but v2(nu^8)=4m >=4 versus v2(4)=2.
            assert 4*m>=4
        # With nu^2=1/a, its valuation cancels exactly v2(v) in infinity chart.
        if v2(u)<v2(v):
            assert v2(v)-v2(u)==v2(v)

summary={'status':'PASS','tests':'symbolic chart polynomial, derivative, residue scalar, 2-adic valuation arithmetic',
         'primitive_pairs':num,'cases':cases,'max_v2_Q':max_v2_Q,
         'excluded':'No stable lattice/model metric construction, no K_2 or M, no Wilms proof, no Lean build'}
Path(__file__).with_name('audit_results.json').write_text(json.dumps(summary,indent=2)+'\n')
print(json.dumps(summary,indent=2))
