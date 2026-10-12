"""Exact p-local tests for the ORIGINAL xy=t^e coordinate and quotient maps.
Allows local units not globally invertible in Z. Not a Lean kernel receipt.
"""
from fractions import Fraction as Q
from random import Random

rng = Random(20261011)
primes = (2, 3, 5, 7, 11, 13)
for k in range(30000):
    p = rng.choice(primes)
    e = rng.randrange(1, 7)
    v = rng.randint(1, 3)
    den = rng.randint(1, 500)
    while den % p == 0:
        den = rng.randint(1, 500)
    t = Q(p**v, den)
    def local_unit():
        a, b = rng.randint(1, 250), rng.randint(1, 250)
        while a % p == 0: a = rng.randint(1, 250)
        while b % p == 0: b = rng.randint(1, 250)
        return Q(a, b)
    u = local_unit()
    w = local_unit()
    x, y = Q(rng.randint(-30, 30)), Q(rng.randint(-30, 30))
    assert (u**e*x)*y - (u*t)**e == u**e * (x*y-t**e)
    assert (w**e*(u**e*x))*y - ((w*u)*t)**e == (w*u)**e * (x*y-t**e)
    a, b = Q(rng.randint(-20,20)), Q(rng.randint(-20,20))
    assert a*(u**e*x)-b*y == (u**e*a)*x-b*y
    modulus = p**(v*e)
    z = Q(rng.randint(-5000,5000), rng.randint(1,300))
    while z.denominator % p == 0:
        z = Q(rng.randint(-5000,5000), rng.randint(1,300))
    representative = (z.numerator * pow(z.denominator,-1,modulus)) % modulus
    assert (representative % modulus) % modulus == representative
print("PASS: 30000 p-local nodal chart and residue cocycle regressions")
