#!/usr/bin/env python3
"""Deterministic constrained construction, not an ordinary parameter census.
The exact remaining-cofactor gate is a sufficient asymptotic admission test.
Passing it would still require complete local/field/metric certificates.
Failure to pass is not a proof of BMY or a proof no adverse points exist.
"""
from math import gcd, log
import hashlib
import json
from pathlib import Path

ATTEMPTS = 256
DEPTHS = (6, 12)
LIMIT = 20000

def primes(n):
    sieve = bytearray(b'\x01') * (n + 1)
    sieve[0:2] = b'\x00\x00'
    for p in range(2, int(n**0.5) + 1):
        if sieve[p]:
            sieve[p*p:n+1:p] = b'\x00' * ((n-p*p)//p + 1)
    return [p for p in range(5,n+1) if sieve[p]]

def value(m):
    return 432*m**4 - 1

def lift(root, p, depth):
    modulus = p
    for _ in range(1, depth):
        assert value(root) % modulus == 0
        derivative = (1728*root**3) % p
        assert derivative != 0
        step = (-value(root)//modulus * pow(derivative,-1,p)) % p
        root += step*modulus
        modulus *= p
        assert 0 <= root < modulus and value(root) % modulus == 0
    return root, modulus

rows=[]
for p in primes(LIMIT):
    roots=[r for r in range(1,p) if (432*pow(r,4,p)-1)%p==0]
    if not roots:
        continue
    for depth in DEPTHS:
        # Choose the least positive root satisfying the elementary mod-6 control.
        # This is NOT a certificate for the unknown required 2/3-adic precision.
        candidates=[]
        for root in roots:
            lifted,modulus=lift(root,p,depth)
            for j in range(6):
                m=lifted+j*modulus
                if m>0 and m%6==1:
                    candidates.append(m)
        m=min(candidates)
        P=value(m)
        k=0;rem=P
        while rem%p==0:
            rem//=p;k+=1
        Z=p**(k//6)
        A=P//Z**6
        assert P==A*Z**6 and gcd(m,P)==1 and P%6==5 and k>=depth
        # eta=1/100: 2/15-eta=37/300. An entirely exact integer gate.
        admitted = A**300 <= P**37
        rows.append(dict(prime=p, prescribed_depth=depth, actual_depth=k,
                         parameter=str(m), value=str(P), sixth_root_factor=str(Z),
                         remaining_cofactor=str(A), cofactor_gate=admitted,
                         cofactor_ratio_diagnostic=log(A)/log(P),
                         status='cofactor-admitted; geometry pending' if admitted
                                else 'not admitted by this sufficient cofactor gate'))
        if len(rows)>=ATTEMPTS:
            break
    if len(rows)>=ATTEMPTS:
        break
assert len(rows)==ATTEMPTS
ranked=sorted(rows,key=lambda row:row['cofactor_ratio_diagnostic'])
output=dict(
    target='Full stable thickness plus retained field discriminant; coefficient beta=3 calibration',
    attempt_cap=ATTEMPTS, completed_attempts=len(rows), prescribed_depths=list(DEPTHS),
    prime_cap=LIMIT, seed=None, random_choices=False,
    exact_gate='A^300 <= P^37, with P=432M^4-1=A Z^6 and eta=1/100',
    admitted_count=sum(row['cofactor_gate'] for row in rows),
    conclusion='This constrained fixed-prime lifting construction did not produce sufficient whole-value cofactor savings.'
       if not any(row['cofactor_gate'] for row in rows)
       else 'Cofactor admission only; complete field/stable/metric certificates still required.',
    conclusions_not_supported=['BMY proved', 'no adverse points', 'actual full arithmetic scores'],
    best_five_diagnostics=ranked[:5], rows=rows,
    script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
print(json.dumps(output,indent=2))
