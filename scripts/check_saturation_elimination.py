#!/usr/bin/env python3
"""Exact saturated coefficient ideal for the proposed unrotated cubic slice."""
import json
from pathlib import Path
import sympy as S
ROOT=Path(__file__).resolve().parents[1]
a,b,e,rho,l3,l4,D,v=S.symbols('a b e rho l3 l4 D v')
f3=2*a*b
f1=8*rho*l3*l4*D-2*b*e
gate=v*a*rho*l3*l4*D-1
assert S.expand(v*(a*f1+e*f3)-8*gate)==8
basis=list(S.groebner([f3,f1,gate],v,D,a,b,e,rho,l3,l4,domain=S.QQ))
assert basis==[1]
receipt=dict(exact=True,groebner_basis=[str(p) for p in basis],generators=[str(f3),str(f1),str(gate)],certificate='v*(a*f1+e*f3)-8*gate=8',scope='Unrotated cubic slice, nonzero leading square coefficient and rho*l3*l4*D; no rotated-family classification follows from this ideal alone',stress_admitted=False)
print(json.dumps(receipt,indent=2))
