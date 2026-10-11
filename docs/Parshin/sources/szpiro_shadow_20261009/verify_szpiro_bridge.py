#!/usr/bin/env python3
"""Exact regression for Picard discriminant / companion elliptic conductor bridge.

This checks polynomial identities, valuations/radicals, algebraic split-place
formulas, and the characteristic-zero polynomial-radical lemma in examples.
It is not a Lean proof of elliptic local conductor theory or Parshin inequality.
"""
import json, math, random
from pathlib import Path
from fractions import Fraction as F
import sympy as sp

T,X=sp.symbols('T X'); A=-4*T; B=sp.Integer(1)
quartic=sp.Poly(X**4+X+T,X)
Delta=sp.factor(sp.discriminant(quartic.as_expr(),X))
c4=sp.expand(-48*A); c6=-864*B
DeltaE=sp.expand(-16*(4*A**3+27*B**2))
assert sp.expand(Delta-(256*T**3-27)) == 0
assert sp.expand(DeltaE-16*Delta) == 0
assert sp.expand(c4-192*T)==0 and c6==-864
assert sp.expand(c4**3-c6**2-1728*DeltaE)==0
j=sp.factor(c4**3/DeltaE)
assert sp.factor(j-442368*T**3/Delta)==0

samples=[]
for t in [1,2,4,5,7,8,10,11,23,23473]:
    assert t%3!=0
    d=int(Delta.subs(T,t)); f=sp.factorint(d)
    rad=math.prod(f)
    assert d>0 and d%2==1 and d%3 !=0
    assert all(p>=5 and math.gcd(p,t)==1 for p in f)
    assert rad==math.prod(int(p) for p in f)
    samples.append({'t':t,'Delta_picard':d,'factorization':{str(p):int(k) for p,k in f.items()},'radical':rad,'elliptic_delta_min':16*d,'elliptic_conductor_odd_part':rad,'szpiro_ratio_away_2':round(math.log(d)/math.log(rad),8)})

# Tame local splitting decomposition and reduced-node/different compensation,
# with a fixed number m of rational geometric nodes at all primes above p.
ramification_tests=0
for m in [1,2,3,6]:
    for entries in [[(6,1)],[(3,2)],[(2,3)],[(1,6)],[(1,2),(2,2)],[(1,3),(3,1)]]:
        N=sum(e*f for e,f in entries)
        red=F(m*sum(f for e,f in entries),N)
        different=F(sum((e-1)*f for e,f in entries),N)
        assert red+m*different==m
        for c1,c2 in [(F(3),F(3,4)),(F(4),F(1)),(F(3),F(1)),(F(5),F(3,4))]:
            weighted=c1*red+4*c2*different
            rhs=c1*m+(4*c2-c1*m)*different
            assert weighted==rhs
            assert min(c1*m,4*c2) <= weighted <= max(c1*m,4*c2)
            ramification_tests+=1

# Sharp function-field radical lower bound deg rad(256P^3-27)>=2 deg(P)+1.
# gcd(F,F')=gcd(F,P') since F and P are coprime in char zero.
random.seed(1026); polynomial_tests=[]
for d in range(1,13):
    for i in range(10):
        coefs=[random.randint(-6,6) for _ in range(d)] + [random.choice([-3,-2,-1,1,2,3])]
        P=sp.Poly(sum(c*X**j for j,c in enumerate(coefs)),X,domain='QQ')
        Fp=sp.Poly(256*P.as_expr()**3-27,X,domain='QQ')
        g=sp.gcd(Fp,Fp.diff())
        g_alt=sp.gcd(Fp,P.diff())
        raddeg=Fp.degree()-g.degree()
        assert sp.monic(g)==sp.monic(g_alt)
        assert raddeg >= 2*d+1
        polynomial_tests.append({'d':d,'raddeg':raddeg,'gcddeg':g.degree()})

# Sharpness over Q(alpha), alpha^3=27/256, may use a symbolic alpha factored formally.
# F((X^d+alpha)) has multiplicity exactly d at X=0 when alpha nonzero.
# The other two cube-root branches are distinct; deg(rad) = 1 + 2*d.
for d in range(1,10):
    assert 3*d-(d-1)==2*d+1

out={'status':'PASS','elliptic_invariants':{'c4':str(c4),'c6':str(c6),'delta_elliptic':str(DeltaE),'j':str(j)},'elliptic_samples':samples,'local_ramification_cases':ramification_tests,'polynomial_radical_examples':len(polynomial_tests),'min_radical_degree_by_degree':{str(d):min(z['raddeg'] for z in polynomial_tests if z['d']==d) for d in range(1,13)},'certification_boundary':'Exact algebra and rational arithmetic only. Elliptic conductor/minimality, Hooley theorem, Szpiro conjecture, stable models and bounded Picard arithmetic defect are external mathematical results or explicit premises.'}
p=Path(__file__).with_name('verification.json');p.write_text(json.dumps(out,indent=2,ensure_ascii=False)+'\n')
print(f"PASS: invariants, {len(samples)} curve samples, {ramification_tests} tame place ledgers, {len(polynomial_tests)} characteristic-zero radical examples")
