#!/usr/bin/env python3
"""Exact algebraic audit for the LaTeX note.

Requires SymPy. Checks only the labelled elementary claims; it does NOT
certify arithmetic surfaces, stable models, metric comparisons or BMY.
"""
from math import log, prod
from sympy import factorint, resultant, symbols, Poly, expand, simplify, Rational

s, X, Y, Z, u = symbols('s X Y Z u')
factors = (1-2*s**2, 1-s**2, 3-2*s**2, 1+2*s**2)
w = (6,1,4,2)
A = expand(prod(f**weight for f, weight in zip(factors,w)))
assert Poly(A,s).degree() == 26
assert Poly(A,s).LC() == -(2**12)
res = [int(resultant(factors[i],factors[j],s))
       for i in range(4) for j in range(i+1,4)]
assert res == [1, 16, 16, 1, 9, 64], res
Q = X*Z-Y**2
G = X**4+Y**4+Z**4
assert expand(2*Q**2-G - (Y**2-(X+Z)**2)*(Y**2+(X-Z)**2)) == 0
assert simplify(Rational(1,252)+u/9-u*(1-u)/7 -
                (Rational(5,2268)+(u-Rational(1,9))**2/7)) == 0

def valuation(n,p):
    a = 0
    while n and n%p == 0:
        a += 1
        n//=p
    return a

for k in [1,7,13,19]:
    n = 5**k
    vals = [int(f.subs(s,n)) for f in factors]
    v2 = sum(a*valuation(abs(b),2) for a,b in zip(w,vals))
    v3 = sum(a*valuation(abs(b),3) for a,b in zip(w,vals))
    v5 = sum(a*valuation(abs(b),5) for a,b in zip(w,vals))
    assert (v2,v3,v5) == (3,3,0)

S=[1,5]
T=[1,7]
for _ in range(6):
    S.append(6*S[-1]-S[-2])
    T.append(6*T[-1]-T[-2])
assert all(t*t-2*z*z == -1 for z,t in zip(S,T))
a,b=1,5
pmod=[]
for j in range(12):
    pmod.append(a)
    a,b=b,(6*b-a)%72
assert (a,b)==(1,5)
assert pmod[1]==5

print('Polynomial degree, leading coefficient, resultants and sign: PASS')
print('De Jong completion-of-square identity: PASS')
print('Fixed-prime small valuations: PASS')
print('Pell recurrence and mod-72 period 12: PASS')
print('\nPell exact-factorization diagnostics')
print(f"{'s':>8s} {'R_ge5/log(s)':>18s} {'D_ge5/log(s)':>18s}")
for z in S[1:]:
    vals=[int(f.subs(s,z)) for f in factors]
    fs=[factorint(abs(v)) for v in vals]
    rad = sum(weight*log(prod(p for p in f if p>=5))
              for weight,f in zip(w,fs))
    thick = sum(weight*sum(e*log(p) for p,e in f.items() if p>=5)
                for weight,f in zip(w,fs))
    print(f'{z:8d} {rad/log(z):18.5f} {thick/log(z):18.5f}')
print('\nAll algebraic audits passed; geometric claims were not tested.')
