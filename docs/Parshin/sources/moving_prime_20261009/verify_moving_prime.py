#!/usr/bin/env python3
"""Exact sanity checks for the algebraic components of the Stewart--Yu application.
This is NOT a proof of Stewart--Yu or any asymptotic radical estimate."""
from math import prod, log
from sympy import symbols, resultant, factorint, totient
import json
from pathlib import Path

x=symbols('x')
L=[x-1,3*x+1,2*x+1,5*x+3]
w=[2,6,1,4]
res=[abs(int(resultant(L[i],L[j],x))) for i in range(4) for j in range(i+1,4)]
assert res==[4,3,8,1,4,1],res
ladders=[]
for j in range(2,6):
    F=5**(2**(j-1))+1
    assert F % 8 == 2
    fac=factorint(F)
    primes=[int(p) for p in fac if int(p)>3]
    assert primes
    q=primes[0]
    assert (q-1)%(2**j)==0
    assert pow(5,2**(j-1),q)==q-1
    assert pow(5,2**j,q)==1
    ladders.append({'j':j,'F':F,'prime_q':q,'factorization':{str(k):int(v) for k,v in fac.items()}})

S={2,3,5}
def terms(N):
    z=5**N
    return [z-1,3*z+1,2*z+1,5*z+3]
def masses(N):
    Ls=terms(N)
    rad=excess=exceptional=0.0
    gcdoutside=True
    fs=[factorint(int(t)) for t in Ls]
    for wi,Li,fi in zip(w,Ls,fs):
        for p,e in fi.items():
            if int(p) in S: exceptional +=wi*int(e)*log(int(p))
            else:
                rad+=wi*log(int(p))
                excess+=wi*(int(e)-1)*log(int(p))
    gcdoutside=all(not(set(fs[i])-S).intersection(set(fs[j])-S) for i in range(4) for j in range(i+1,4))
    total=sum(wi*log(li) for wi,li in zip(w,Ls))
    assert abs(rad+excess+exceptional-total)<2e-10*max(1,total)
    assert gcdoutside
    return {'N':N,'radical_log':round(rad,7),'excess_log':round(excess,7), 'exceptional_log':round(exceptional,7), 'weighted_total':round(total,7)}
values=[masses(n) for n in [3,6,7,12,14,18,20]]
report={'status':'PASS','resultants':res,'ladder':ladders,'samples':values,
        'limitations':'Exact finite tests only. Theorem 1/2 of Stewart--Yu and asymptotic inversion are mathematical paper arguments, not Python-verified.'}
out=Path(__file__).with_name('verification_receipt.json')
out.write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
