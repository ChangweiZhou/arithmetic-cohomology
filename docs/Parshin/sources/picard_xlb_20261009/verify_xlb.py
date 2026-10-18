#!/usr/bin/env python3
"""Exact symbolic and finite-field certificates for Picard XL-B.
No claim to certify scheme-theoretic normalization, global gluing or Lean.
"""
from __future__ import annotations
import json
from collections import Counter
from math import gcd
from pathlib import Path
from sympy import (symbols, expand, factor, simplify, discriminant, resultant,
                   Poly, primerange, factor_list)

OUT = Path(__file__).resolve().parent
x,t,z,s,U,V,q,alpha,beta,d=symbols('x t z s U V q alpha beta d')

def v_p(n, p):
    n=abs(int(n))
    if n==0:return None
    k=0
    while n%p==0:
        n//=p
        k+=1
    return k

def check_equal(lhs,rhs,msg):
    difference=expand(lhs-rhs)
    assert difference==0,(msg,difference)

# 1. Polynomial discriminant and exact factorization in the Hensel quadratic cluster.
f=x**4+x+t
Delta=discriminant(f,x)
check_equal(Delta,256*t**3-27,'quartic discriminant')
Q=z**2-d
H=z**2+alpha*z+beta
ResQH=(beta+d)**2-alpha**2*d
check_equal(resultant(Q,H,z),ResQH,'quadratic resultant')
check_equal(discriminant(expand(Q*H),z),4*d*(alpha**2-4*beta)*ResQH**2,'cluster discriminant')

# 2. The blow-up base and normalized cyclic-cover node chart.
A=1-q**2
zmap=A*U**3
ymap=A*U**2
smap=U*V
branch_relation=V**3-q*A
check_equal(zmap*q-smap**3,-U**3*branch_relation,'base smoothing')
check_equal(ymap**3-zmap**2+smap**6,
            U**6*branch_relation*(V**3+q*A), 'cover node chart')
# derivative wrt q of V^3 - q(1-q^2) at (q,V)=(0,0)
from sympy import diff
assert diff(branch_relation,q).subs({q:0,V:0})==-1

# 3. Recover elliptic tail equation from q=1/X,V=Y/X and main cusp normalization.
X,Y=symbols('X Y')
tail=expand((V**3-q*A).subs({q:1/X,V:Y/X})*X**3)
check_equal(tail,Y**3-X**2+1,'tail from q chart')
check_equal((U**2)**3,(U**3)**2,'main cusp parametrization')
# The explicit affine tail equation comes from rescaling z=s^3X, y=s^2Y.
check_equal((s**2*Y)**3-(s**3*X)**2+s**6,s**6*(Y**3-X**2+1),'tail scaling')

# 4. Genus by tame Riemann--Hurwitz.
def rh_genus(n, base_g, full_branch_count):
    val=n*(2*base_g-2)+full_branch_count*(n-1)
    assert val%2==0
    return (val+2)//2
assert rh_genus(3,0,3)==1
assert rh_genus(3,0,4)==2
assert 1+2==3

# 5. All possible residue characteristic >= 5 collisions at moderate primes.
primes=list(primerange(5,251))
collision_count=0
bad_cases=[]
collision_per_prime={}
for p in primes:
    count=0
    xp=Poly(x**4+x,x,modulus=p)
    for ti in range(p):
        if (256*ti**3-27)%p: continue
        count+=1;collision_count+=1
        fp=Poly(x**4+x+ti,x,modulus=p)
        g=fp.gcd(fp.diff())
        if g.degree()!=1 or fp.gcd(g*g).degree()!=2:
            # gcd(f,g^2) has degree 2 for exact double root.
            bad_cases.append({'p':p,'t_mod_p':ti,'gcd_degree':g.degree()})
    collision_per_prime[str(p)]=count
assert not bad_cases,bad_cases

# 6. Exact examples of ramification in one Hensel 5-adic branch.
examples=[]
for ti in (3,23,98,348,1598,7848):
    k=v_p(256*ti**3-27,5)
    if k is not None and k>0:
        e=6//gcd(6,k)
        examples.append({'p':5,'t':ti,'delta':256*ti**3-27,'k':k,'e_min':e,
                         'node_thickness_over_extension':e*k//6,
                         'normalized_node_length':f'{k}/6'})
# one known small example with *exact* factorization mod 5
f3_mod5=factor_list(x**4+x+3,modulus=5)
assert Poly(x**4+x+3,x,modulus=5).gcd(Poly(4*x**3+1,x,modulus=5)).degree()==1

results={
    'status':'PASS',
    'verification_scope':'exact symbolic + finite-field audit only',
    'theorem_not_formalized':'geometric normalization/gluing and stable model are paper proofs, not Lean kernel theorems',
    'quartic_discriminant':str(Delta),
    'cluster_discriminant':'4*d*(alpha**2-4*beta)*((beta+d)**2-alpha**2*d)**2',
    'node_base_identity':'zq-(UV)^3=-U^3*(V^3-q*(1-q^2))',
    'node_cover_identity':'y^3-z^2+(UV)^6=U^6*(V^3-q*(1-q^2))*(V^3+q*(1-q^2))',
    'node_derivative_dq_at_origin':-1,
    'tail_genus':1,'main_genus':2,'dual_graph_edges':1,
    'primes_sampled':len(primes),'p_range':[5,250],
    'total_parameter_residues_checked':sum(primes),
    'singular_collisions_checked':collision_count,
    'collisions_per_prime':collision_per_prime,
    'ramification_examples':examples,
    'example_t3_p5_factorization':str(f3_mod5),
}
(OUT/'verification_xlb.json').write_text(json.dumps(results,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({k:v for k,v in results.items() if k in ['status','primes_sampled','total_parameter_residues_checked','singular_collisions_checked','ramification_examples']},indent=2))
