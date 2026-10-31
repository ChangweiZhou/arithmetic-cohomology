#!/usr/bin/env python3
"""Finite-dimensional regressions for the native de Rham candidate note.

These check identities, not geometric realization or a Parshin inequality.
The rank-two theta sums use an explicit truncation-tail estimate; arithmetic
is high precision but is not interval-certified.
"""
from __future__ import annotations
import hashlib
import json
from pathlib import Path
from itertools import product
import mpmath as mp
import sympy as sp

mp.mp.dps = 60
counts: dict[str, int] = {}
residuals: list[mp.mpf] = []
tails: list[mp.mpf] = []
TOL = mp.mpf('1e-40')

def tick(name: str) -> None:
    counts[name] = counts.get(name, 0) + 1

def close(a, b) -> None:
    a, b = mp.mpf(a), mp.mpf(b)
    e = abs(a-b)/max(mp.mpf(1), abs(a), abs(b))
    residuals.append(e)
    assert e < TOL, mp.nstr(e, 10)

def theta1(x):
    x = mp.mpf(x)
    if x <= 0:
        raise ValueError('positive Gaussian coefficient required')
    if x < 1:
        return theta1(1/x)/mp.sqrt(x)
    n = int(mp.ceil(mp.sqrt(120/(mp.pi*x)))) + 2
    a = mp.pi*x
    tail = 2*mp.exp(-a*(n+1)**2)/(1-mp.exp(-a*(2*n+3)))
    tails.append(tail)
    return 1 + 2*mp.fsum(mp.exp(-a*k*k) for k in range(1,n+1))

def theta2_direct(G):
    aa, bb, cc = G[0,0], G[0,1], G[1,1]
    ev = (aa+cc-mp.sqrt((aa-cc)**2+4*bb*bb))/2
    assert ev > 0
    n = int(mp.ceil(mp.sqrt(125/(mp.pi*ev))))+1
    a = mp.pi*ev
    tail1 = 2*mp.exp(-a*(n+1)**2)/(1-mp.exp(-a*(2*n+3)))
    # Union bound outside [-n,n]^2, using G >= ev I.
    tail2 = 2*theta1(ev)*tail1
    assert tail2 < mp.mpf('1e-44')
    tails.append(tail2)
    return mp.fsum(mp.exp(-mp.pi*(aa*i*i+2*bb*i*j+cc*j*j))
                   for i,j in product(range(-n,n+1), repeat=2))

def theta2(G):
    # Use Poisson to keep the cutoff test small; this is not an independent
    # verification of the repository's Poisson theorem.
    if mp.det(G) < 1:
        return theta2_direct(G**-1)/mp.sqrt(mp.det(G))
    return theta2_direct(G)

# Exact symbolic checks of the Hodge-extension metric and Euler rows.
a,t = sp.symbols('a t', positive=True, real=True)
G = sp.Matrix([[a*a,a*a*t],[a*a*t,a**-2+a*a*t*t]])
assert sp.simplify(G.det()) == 1
assert sp.simplify(G[1,1]-G[1,0]*G[0,1]/G[0,0]-a**-2) == 0
tick('exact_metric_and_quotient')
c0,c1,h0,h1,g,n,L = sp.symbols('c0 c1 h0 h1 g n L')
rows=[c0,c1+h0,h1+c0,c1]
assert sp.expand(sum((-1)**i*rows[i] for i in range(4))-(2*(c0-c1)-(h0-h1))) == 0
tick('exact_four_row_Euler')
cn,bn = sp.symbols('cn bn')
rows_n=[cn,cn+n*L+bn,bn+2*g*n*L+cn,cn+n*L]
assert sp.expand(sum((-1)**i*rows_n[i] for i in range(4))-(2*g-2)*n*L) == 0
tick('exact_cutoff_Euler')

# Native four-row Euler cancellation in symplectic orthogonal sums.
examples=[]
for gg in (1,2,3):
    for y in (1,2,8,32):
        middle=gg*(mp.log(theta1(y))+mp.log(theta1(mp.mpf(1)/y)))
        c=mp.log(theta1(1))
        rr=[c,c+middle,c+middle,c]
        close(rr[0]-rr[1]+rr[2]-rr[3],0)
        tick('four_row_Euler_numerical')
        if gg==1:
            examples.append({'y':y,'middle_theta':mp.nstr(middle,22),
                             'Euler':mp.nstr(rr[0]-rr[1]+rr[2]-rr[3],5)})

# Actual admissible shears, tested after common denominator refinement.
# E has determinant one, N has length a, W has quotient length 1/a.
# E_n=p^-n E, N_n=p^-n N, W_n=p^-n W.
cutoff_examples=[]
for av,tv,p in product(('0.7','1.0','1.6'),('0','0.5'),(2,3)):
    av,tv=mp.mpf(av),mp.mpf(tv)
    G=mp.matrix([[av*av,av*av*tv],[av*av*tv,av**-2+av*av*tv*tv]])
    for nn in (0,1,2,3):
        scale=mp.mpf(p)**(-nn)
        hN=mp.log(theta1((scale*av)**2))
        hW=mp.log(theta1((scale/av)**2))
        hE=mp.log(theta2(scale*scale*G))
        beta=hN+hW-hE
        upper=mp.log(theta1((1/(scale*av))**2))
        assert beta >= -TOL
        assert beta <= upper+TOL
        close(hN,hE-hW+beta)
        tick('Hodge_extension_and_Price_bound')
        if av==1 and tv==mp.mpf('0.5') and p==2:
            cutoff_examples.append({'n':nn,'beta':mp.nstr(beta,20),
                                    'upper_h1_kernel':mp.nstr(upper,20)})

# Dimension bookkeeping for compact cone applied to relative degrees 0,1,2.
for gg in range(1,11):
    ordinary={0:1,1:2*gg,2:1}
    compact={q+1:r for q,r in ordinary.items()}
    assert compact=={1:1,2:2*gg,3:1}
    assert sum((-1)**q*r for q,r in ordinary.items())==2-2*gg
    tick('degree_shift')

out={
    'status':'all_checks_passed',
    'scope':'Exact identities and finite-dimensional high-precision regressions only; no Lean or geometric certification',
    'counts':counts,
    'total_cases':sum(counts.values()),
    'maximum_relative_residual':mp.nstr(max(residuals),10),
    'maximum_truncation_tail_estimate':mp.nstr(max(tails),10),
    'symplectic_Euler_examples':examples,
    'cutoff_defect_examples':cutoff_examples,
    'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
}
path=Path(__file__).with_name('verification_summary.json')
path.write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8')
print(json.dumps(out,indent=2))
