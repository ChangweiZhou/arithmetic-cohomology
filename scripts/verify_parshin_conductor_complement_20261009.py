#!/usr/bin/env python3
"""Exact local arithmetic checks for the Parshin reduced-node/different complement.
No global semistable model or arithmetic BMY inequality is asserted.
"""
from fractions import Fraction as Q
from math import gcd

def local_data(N, places, m):
    # places=(ramification index e, residue degree f, different exponent a)
    assert sum(e*f for e,f,a in places) == N
    assert all(e >= 1 and f >= 1 and a >= e-1 for e,f,a in places)
    R=Q(m*sum(f for e,f,a in places),N)
    d=Q(sum(f*a for e,f,a in places),N)
    excess=Q(sum(f*(a-e+1) for e,f,a in places),N)
    assert R + m*d == m*(1+excess)
    return R,d,excess

for N,places,m in [
    (6,[(6,1,5)],1),
    (6,[(3,2,2)],1),
    (6,[(2,3,1)],1),
    (6,[(1,6,0)],1),
    (6,[(1,2,0),(2,2,1)],1),
    (6,[(6,1,11)],1),
    (24,[(2,6,1),(3,4,2)],3),
]:
    local_data(N,places,m)

for k in range(1,145):
    e0=6//gcd(6,k)
    for e in (e0,2*e0):
        for wild in (0,2):
            R,d,excess=local_data(e,[(e,1,e-1+wild)],1)
            D=Q(k,6)
            for c1,c2 in [(Q(3),Q(3,4)),(Q(3),Q(1)),(Q(4),Q(1))]:
                assert 3*D-c1*R-4*c2*d == Q(k,2)-c1+(c1-4*c2)*d-c1*excess
for g in range(2,21):
    assert Q(3,2)*(2*g-2) >= 3*g-3
assert 24*2*3**6*3*8 == 839808
print("PASS: exact different/reduced-node identities, tame and wild cases")
