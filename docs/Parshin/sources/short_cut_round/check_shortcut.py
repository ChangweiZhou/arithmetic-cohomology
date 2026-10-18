#!/usr/bin/env python3
"""Exact algebra-only checks for canonical Picard thickness proof.
This does not construct schemes or prove the external de Jong/Noether theorems.
"""
from fractions import Fraction
from math import gcd
import sympy as S
x,z,t,eps,r,u,beta=S.symbols('x z t eps r u beta')
f=x**4+x+t
assert S.factor(S.discriminant(f,x))==256*t**3-27
assert S.factor(S.discriminant(x**4+1+eps*x,x))==256-27*eps**4
# Unique repeated root in good residual characteristics.
assert S.simplify(f.subs(x,r).subs(t,-3*r/4))==r**4+r/4
# Degenerate discriminant at r satisfying 4r^3=-1.
assert S.factor(f.subs(t,3*r**4)-((x-r)**2*(x*x+2*r*x+3*r*r))) == x*(4*r**3+1)
# Riemann-Hurwitz: genus 2 from four full e=3 ramification points;
# genus 1 from three full e=3 ramification points.
assert 3*(-2)+4*(3-1)==2
assert 3*(-2)+3*(3-1)==0
# For a one-node e-fold semistable model, k=v_p(Delta), s^6=d.
for k in range(1,61):
    e=6//gcd(6,k)
    n=e*k//6
    assert n*6==e*k
    assert Fraction(6*n,e)==k
    assert Fraction(n,e)==Fraction(k,6)
# Check local canonical vanishing sequence at P on genus-two M:u^3=zH(z)^2.
# Near P, z = u^3/beta^2 + higher terms. dz/du=(3/beta^2)u^2+...
assert S.simplify((3*u*u/beta**2)/u)==3*u/beta**2
assert S.simplify(beta*(3*u*u/beta**2)/u**2)==3/beta
# Modular order = 6n, normalized = k; stable D = n/e log p = k/6 log p.
for k in range(1,61):
    e=6//gcd(6,k);n=e*k//6
    assert Fraction(6*n,e)==k
    assert Fraction(n,e)==Fraction(k,6)
# Apply 18h=6D-A and 12h=W+D+delta-12c.
h,D,A,W,delta,c=S.symbols('h D A W delta c')
identity=S.solve([18*h-6*D+A,12*h-W-D-delta+12*c],[h,W],dict=True)[0]
assert S.expand(identity[W]-3*(D+delta)-(12*c-S.Rational(2,3)*A-4*delta))==0
print('PASS: polynomial discriminants, local genus, Weierstrass vanishing, ramification normalization, and modular/Noether ledger')
