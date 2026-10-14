#!/usr/bin/env python3
"""Exact checks of quotient charts and their overlap, independent of Lean.

Run with SymPy 1.14.0. These checks do not identify a Ceresa extraction.
"""
from pathlib import Path
import json
import sympy as sp

ROOT = Path(__file__).resolve().parents[1]
checks = []

def check(label, condition):
    if not condition:
        raise AssertionError(label)
    checks.append(label)

x, e, z, a = sp.symbols('x e z a')
aa = e+x*x-4*x
bb = (aa-8)*(2-x)+20
relation = e*e-(x**4-8*x**3-16*x-4)
check('affine universal cleared elliptic identity',
      sp.expand(2*bb*bb-aa**3-36*aa-(-e-x*x+4*x+8)*relation) == 0)
d = 2-8*z-a
nx = 2*(z+2)**2
ny = 2*(z+2)*((2*z-5)*d-4*z*(z+2)**2)
r = a*d-4*z*z*(z+2)**2
check('infinity universal cleared elliptic identity',
      sp.rem(sp.expand(ny**2-nx**3*d-9*nx*d**3), r, a) == 0)
check('overlap x identity', sp.expand(nx*2*z*z-a*d+r) == 0)
check('overlap y identity', sp.rem(sp.expand(ny*2*z**3-
      ((a-8*z*z)*(2*z-1)+20*z**3)*d*d), r, a) == 0)

p = 43
inv = lambda n: pow(n % p, -1, p)
affine = [(x,y,1) for x in range(p) for y in range(p)
          if ((21*x-y*y)**2-(x**4-8*x**3-16*x-4)) % p == 0]
infinity = [(1,y,0) for y in range(p) if (y**4-1) % p == 0]
original = json.loads((ROOT/'docs/Parshin/sources/source_channel_seventeen_20261013/attachment/front_results.json').read_text())
check('complete projective point list agrees with captured source',
      affine+infinity == [tuple(row) for row in original['point43']['direct_source_points']])
check('source has 44 rational points', len(affine+infinity) == 44)
overlap = 0
for x,y,_ in affine:
    aa = (21*x-y*y+x*x-4*x) % p
    qx = aa*inv(2) % p
    qy = ((aa-8)*(1-x*inv(2))+10) % p
    check(f'affine image lies on E at ({x},{y})', (qy*qy-qx**3-9*qx) % p == 0)
    if x == 0:
        continue
    zz, yy = inv(x), y*inv(x) % p
    ae = (21*zz-yy*yy+1-4*zz) % p
    den = (2-8*zz-ae) % p
    if den == 0:
        continue
    nxv = 2*(zz+2)**2 % p
    nyv = 2*(zz+2)*((2*zz-5)*den-4*zz*(zz+2)**2) % p
    check(f'actual chart overlap at ({x},{y})',
          (nxv*inv(den) % p, nyv*inv(den)**2 % p) == (qx,qy))
    overlap += 1
for _,y,_ in infinity:
    zz, ae, den = 0, (1-y*y) % p, (1+y*y) % p
    nxv = 2*(zz+2)**2 % p
    nyv = 2*(zz+2)*((2*zz-5)*den-4*zz*(zz+2)**2) % p
    check(f'regular infinity image at y={y}',
          (nxv*inv(den) % p, nyv*inv(den)**2 % p) == (4,33))
    check(f'infinity localization factor is a unit at y={y}', den != 0)
print(json.dumps({'checks': len(checks), 'source_points': 44,
                  'overlap_points': overlap, 'labels': checks}, indent=2))
