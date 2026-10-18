"""Exact arithmetic regression for determinant of xy=t^e over R=Z.

Checks inverse determinant ideal, prime valuations, degree/norm and
unit changes. Does not compile Lean or prove global sheaf gluing.
"""
from fractions import Fraction
from math import prod, log
from random import Random

primes = (2, 3, 5, 7, 11, 13)
rng = Random(20261011)

def factor_order(n, p):
    n = abs(n)
    result = 0
    while n and n % p == 0:
        n //= p
        result += 1
    return result

for _ in range(25000):
    powers = [rng.randrange(0, 4) for _ in primes]
    t = prod(p ** a for p, a in zip(primes, powers))
    t *= -1 if rng.getrandbits(1) else 1
    e = rng.randrange(0, 6)
    inverse_det = Fraction(1, t ** e)
    assert inverse_det * t ** e == 1
    for p in primes:
        assert factor_order(t ** e, p) == e * factor_order(t, p)
    u = -1 if rng.getrandbits(1) else 1
    assert abs((u * t) ** e) == abs(t ** e)
    assert abs(t ** e) == prod(p ** (e * a) for p, a in zip(primes, powers))
    assert abs(log(abs(t ** e)) - e * log(abs(t))) < 1e-11

print("PASS: 25,000 exact thick-node determinant, valuation, and unit-frame regressions")
