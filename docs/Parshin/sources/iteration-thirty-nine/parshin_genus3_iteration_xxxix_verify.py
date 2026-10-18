#!/usr/bin/env python3
"""Exact reproducible tests for Iteration XXXIX.
Finite algebra and modular checks only; not a proof of tropical continuity.
"""
from sympy import symbols, factor, diff, simplify, expand, Rational
from fractions import Fraction

j,x,a,t=symbols('j x a t')
A=-3*j*(j-1728)
B=-2*j*(j-1728)**2
cubic=x**3+A*x+B
disc3= -4*A**3-27*B**2
assert expand(disc3-432**2*j**2*(j-1728)**3)==0
assert expand(16*disc3-2985984*j**2*(j-1728)**3)==0

F=j*t**2*(1-16*t)**2-(1-16*t+256*t**2)**3
polyval=expand(F.subs({j:a**2,t:1/a})*a**6)
polyder=expand(diff(F,t).subs({j:a**2,t:1/a})*a**5)
assert simplify(polyval-16*(a**5-80*a**4+1792*a**3-24576*a**2+196608*a-1048576))==0
assert simplify(polyder-2*(a-32)*(a**5+8*a**4-768*a**3+18432*a**2-196608*a+1572864))==0

def v2(n):
    if n==0:return float('inf')
    n=abs(int(n));return (n & -n).bit_length()-1

def even_root_mod(jj,N=52):
    aa=int(A.subs(j,jj));bb=int(B.subs(j,jj))
    rr=0
    for k in range(1,N+1):
        modulus=1<<k
        value=(rr**3+aa*rr+bb)%modulus
        if value:
            rr+=1<<(k-1)
        assert (rr**3+aa*rr+bb)%modulus==0,(jj,k)
    return rr

samples=[-99,-47,-17,-9,-7,-5,-3,-1,1,3,5,7,9,11,17,25,27,31,35,101,1727,1729,2025,1000001,9999991]
print('SAMPLE_CHECKS (j, j mod 8, v2(Dquadratic), (Dquadratic /256) mod 8)')
for jj in samples:
    rr=even_root_mod(jj,52)
    aa=int(A.subs(j,jj));bb=int(B.subs(j,jj))
    fprime=3*rr*rr+aa
    dquad=-4*aa-3*rr*rr
    assert rr%2==0 and fprime%2==1
    assert v2(dquad)==8,(jj,v2(dquad))
    assert ((dquad//256)%8)==(jj%8),jj
    assert (jj-1728)%8==jj%8
    print(jj,jj%8,v2(dquad), (dquad//256)%8)

# Rational Hurwitz counts for the two genus-one components
for exps in [(1,1,2),(2,1,3)]:
    from math import gcd
    ram=sum(4-gcd(4,e) for e in exps)
    assert 2*1-2 == 4*(-2)+ram

mu=Rational(1,2);ra=rb=Rational(1,4)
eps=Rational(2,9)*(ra+rb)+Rational(4,3)*ra*rb/(ra+rb)
assert eps==Rational(5,18)
assert mu+eps==Rational(7,9)
assert 1-Rational(7,9)==Rational(2,9)
assert Rational(2,9)-3*Rational(7,9)==-Rational(19,9)
assert Rational(2,9)/Rational(7,9)==Rational(2,7)
print('FORMAL_IDENTITIES, LOCAL_ROOT_VALUATIONS, GRAPH, SLOPES: ALL PASS')
