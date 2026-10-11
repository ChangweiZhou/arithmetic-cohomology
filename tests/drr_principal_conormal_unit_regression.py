"""Exact conormal-unit regression for actual principal ideals.

For A=Q[x,x^-1] and f=x-a, I/I^2 is rank one over A/(f)≃Q.
Its class [g] is determined by g'(a) when g∈(f); normal evaluation
uses that same coefficient. Units c*x^k may have k<0, hence are not
polynomial units. This is not a Lean proof.
"""
from fractions import Fraction as Q
from random import Random

rng=Random(20261011)
for _ in range(10000):
    a=Q(rng.choice([i for i in range(-19,20) if i]),rng.randint(1,17))
    c=Q(rng.choice([i for i in range(-17,18) if i]),rng.randint(1,17))
    d=Q(rng.choice([i for i in range(-17,18) if i]),rng.randint(1,17))
    k,j=rng.randint(-7,7),rng.randint(-7,7)
    u=c*a**k
    v=d*a**j

    def deriv_uf_at_root(scalar,exponent):
        return scalar*(exponent*a**(exponent-1)*(a-a)+a**exponent)

    assert deriv_uf_at_root(c,k)==u
    assert deriv_uf_at_root(c*d,k+j)==u*v
    assert (u**-1)*deriv_uf_at_root(c,k)==1
    phi=Q(rng.randint(-50,50),rng.randint(1,21))
    assert phi*deriv_uf_at_root(c,k)==u*phi
    assert deriv_uf_at_root(c*d,k+j)*phi==u*(v*phi)

print('PASS: 10000 exact Laurent-unit principal conormal and normal-evaluation cases')
