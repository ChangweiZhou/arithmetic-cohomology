#!/usr/bin/env python3
"""Exact arithmetic regression only; Yu's published p-adic theorem is an external input."""
from itertools import combinations
from math import gcd, log
from sympy import factorint
import json

COEFS=[(1,-1),(3,1),(2,1),(5,3)]
WEIGHTS=(2,6,1,4)
S=(2,3,5)

def valuation(n,p):
    k=0
    while n%p==0 and n!=0:
        n//=p
        k+=1
    return k

def terms(n):
    x=5**n
    return [a*x+b for a,b in COEFS]

assert [abs(a2*b1-a1*b2) for (a1,b1),(a2,b2) in combinations(COEFS,2)]==[4,3,8,1,4,1]
assert sum(WEIGHTS)==13

rows=[]
for n in [3,6,7,9,12,14,15,18,20]:
    v=terms(n)
    assert all(z>0 for z in v)
    for i,j in combinations(range(4),2):
        assert gcd(v[i],v[j]) in (1,2,3,4,6,8,12,24)
        assert all(not (gcd(v[i],v[j])%p==0) for p in (5,7,11,13,17,19))
    assert valuation(v[0],2)==2+valuation(n,2)
    assert valuation(v[0],3)==(1+valuation(n,3) if n%2==0 else 0)
    assert all(z%5!=0 for z in v)
    assert v[1]%3 and v[3]%3 and v[2]%2
    E=S_cost=rad_log=0.
    repeated=[]
    for i,(v_i,w) in enumerate(zip(v,WEIGHTS),1):
        for p,e in factorint(v_i).items():
            if p in S:
                S_cost+=w*e*log(p)
            else:
                rad_log+=w*log(p)
                E+=w*(e-1)*log(p)
                if e>1: repeated.append((i,p,e))
    exactlog=sum(w*log(z) for z,w in zip(v,WEIGHTS))
    assert abs(rad_log+E+S_cost-exactlog)<1e-7
    rows.append({'N':n,'weighted_radical':round(rad_log,6),'S_cost':round(S_cost,6),
                 'non_S_repeated_excess':round(E,6),'outside_S_square_factors':repeated,
                 'constant_offset':round(exactlog-13*n*log(5),6)})
assert rows[2]['outside_S_square_factors']==[(4,7,2)]
assert rows[5]['outside_S_square_factors']==[(3,19,2)]
for n in range(1,100):
    a=terms(n)
    assert valuation(a[0],2)==2+valuation(n,2)
    assert valuation(a[0],3)==(1+valuation(n,3) if n%2==0 else 0)
    assert all(z%5!=0 for z in a)
    for i,j in combinations(range(4),2):
        for p in [7,11,13,17,19,23,29,31,37,41,43,47]:
            assert not (a[i]%p==0 and a[j]%p==0)
with open('/mnt/data/parshin_radical_excess_round/verification.json','w') as f:
    json.dump({'exact_checks':'PASS','external_padic_input':'Yu 1999 Theorem 1 not machine-proved',
               'resultants':[4,3,8,1,4,1], 'weights':WEIGHTS,'rows':rows},f,indent=2)
print(json.dumps(rows,indent=2))
