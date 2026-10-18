#!/usr/bin/env python3
"""Exact algebraic regression of corrected genus-three graph identities.
Does not replace the analytic graph theorems, semistable model comparison,
or the unproved global Gross--Schoen upper bound.
"""
from fractions import Fraction as F
from itertools import product
from math import gcd

def check(name, condition):
    if not condition: raise AssertionError(name)
    print('PASS:',name)

L=F(1)
def invariants(tau,theta,length):
    lamb=(12*tau+theta/F(2)+2*length)/28
    eps=F(8,3)*tau+theta/6
    phi=21*(lamb-(length+eps)/12)
    B=eps+F(4,7)*phi
    check('Zhang lambda relation', lamb==phi/21+(length+eps)/12)
    check('Combined correction = 12lambda-L', B==12*lamb-length)
    check('Combined tau-theta formula', B==F(36,7)*tau+F(3,14)*theta-length/7)
    return lamb,eps,phi,B

check('loop coefficients',invariants(F(1,12),F(0),L)==(F(3,28),F(2,9),F(1,9),F(2,7)))
check('bridge coefficients',invariants(F(1,4),F(6),L)==(F(2,7),F(5,3),F(4,3),F(17,7)))
for a,b in product(range(1,12), repeat=2):
    A,B=F(a),F(b); U=A+B;r=A*B/U
    lam,eps,phi,cost=invariants(U/12,8*r,U)
    check('banana rational closed form '+str((a,b)), cost==F(2,7)*U+F(12,7)*r)
    assert cost<=F(13,14)*U
check('critical finite coefficient 13/14', F(36,7)/12+F(3,14)*3-F(1,7)==F(13,14))
check('strong-budget equality for D0', F(4,7)*F(1,8)+F(13,14)==1)
check('strong-budget equality for D1', F(4,7)*(-6)+F(17,7)==-1)
check('coefficient-three equality for D0', F(4,7)*F(29,8)+F(13,14)==3)
check('coefficient-three equality for D1', F(4,7)*1+F(17,7)==3)
for vec in product(range(5), repeat=5):
    if sum(vec)!=4:continue
    Ksum=sum(x*x for x in vec)
    assert Ksum>=4
    offdiag=16-Ksum
    assert offdiag<=12
check('canonical degree four integer-theta bound',True)
for a,b in product(range(1,35),repeat=2):
    # Rayleigh bound for two edge-disjoint simple paths.
    assert F(a*b,a+b)<=F(a+b,4)
check('two-path effective resistance upper bound',True)
print('All checks passed; none establish global BMY or a full Lean proof.')
