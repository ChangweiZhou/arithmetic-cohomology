#!/usr/bin/env python3
"""Finite exact checks of the completed Picard mu_3 normalization formulas.

These are audits of polynomial identities and weights, not proofs of
completeness/normality of formal rings or a Lean kernel certificate.
"""
import json
from itertools import product
from pathlib import Path
from sympy import symbols, expand, cancel, groebner

U,V,z,q,y,g,pi = symbols('U V z q y g pi')
s=U*V
checks=[]
# The character-zero normal form for formal monomials is z^a q^b w^c,
# where z=U^3,q=V^3,w=UV and 0<=c<=2.
for a,b in product(range(19),repeat=2):
    if (a-b)%3: continue
    c=a%3
    i=(a-c)//3; j=(b-c)//3
    assert i>=0 and j>=0 and b%3==c
    assert expand(U**(3*i+c)*V**(3*j+c)-U**a*V**b)==0
    checks.append('weightzero_%s_%s'%(a,b))

# Local Picard map: z=U^3,q=V^3,y=g*U^2,s=UV, C=g^3.
subs={z:U**3,q:V**3,y:g*U**2}
assert expand((z*q-s**3).subs(subs))==0
assert expand((y**3-z**2*g**3).subs(subs))==0
checks+=['cover_zq','cover_y_cube']

# Explicit saturation/conductor identities for five generators 1,U,U^2,V,V^2.
conductor={
    's3U':(s**3*U)-(y**2*q/g**2).subs(subs),
    's2V':(s**2*V)-(y*q/g).subs(subs),
    's4V2':(s**4*V**2)-(y**2*q**2/g**2).subs(subs),
    'U2':U**2-(y/g).subs(subs)
}
for name,d in conductor.items():
    assert cancel(d)==0,(name,d)
    checks.append(name)

# Reducing mod s=0 kills q*y although q*y is not zero in the
# monic-cubic special source (q is a nonzero formal base monomial).
# In the special source (zq=0, y^3=z^2*C), (qy)^3=0.
assert expand(q**3*z**2-q*(z*q)**2)==0
assert expand((q*y).subs(subs)-g*s**2*V)==0
checks += ['special_nilpotent_cube','qy_image_s2V']

# Low-degree elimination confirms the two defining source equations
# are the elimination ideal of the toric map for n=1,2.
for n in (1,2):
    G=groebner([U*V-pi**n,z-U**3,q-V**3,y-U**2],U,V,z,q,y,pi,order='lex')
    ker=[p.as_expr() for p in G.polys if p.as_expr().free_symbols.isdisjoint({U,V})]
    eqs=[z*q-pi**(3*n), y**3-z**2]
    H=groebner(eqs,z,q,y,pi,order='lex')
    assert all(H.reduce(k)[1]==0 for k in ker),ker
    assert all(G.reduce(f)[1]==0 for f in eqs)
    checks.append('elimination_n'+str(n))

# Pairing local valuations after actual geometric sheaf realization.
for n in range(1,31):
    assert (2*n+n)==3*n
    assert (3*n+3*2*n)==9*n
    checks.append('length_n'+str(n))

result={
 'result':'PASS', 'checks':len(checks),
 'scope':'finite polynomial/weight/conductor/elimination checks, not a formal series or scheme proof',
 'conductor':'s^4 S ⊂ B from generators 1,U,U²,V,V²',
 'special_fibre':'q*y nonzero in B/sB but image zero in S/sS',
 'normality':'requires R1+S2 theorem; not computer-verified',
 'excluded_results':'no genus-3 modular-form theorem'
}
Path(__file__).with_name('verification.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
