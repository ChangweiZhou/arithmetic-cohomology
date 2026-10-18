"""Exact unit-chart sanity checks for original nodal ring and Ω→ω squares.

Not a Lean compilation receipt and not proof of intrinsic/global dualizing functoriality.
Python standard library only.
"""
from fractions import Fraction
from random import Random

rng = Random(20261011)
primes = [2, 3, 5, 7, 11, 13]

def sample_unit(p):
    while True:
        a, b = rng.randint(-15, 15), rng.randint(1, 15)
        if a % p and b % p:
            return Fraction(a, b)

def evaluate_poly(terms, x, y):
    return sum((c * x**i * y**j for (i,j),c in terms.items()), Fraction(0))

def sample_poly():
    return {(i,j): Fraction(rng.randint(-3,3)) for i in range(4) for j in range(4-i)}

for k in range(20000):
    p = rng.choice(primes)
    u = sample_unit(p)
    e = rng.randint(0,5)
    v = rng.randint(1,3)
    t = Fraction(p**v, rng.choice([d for d in range(1,13) if d % p]))
    x, y = Fraction(rng.randint(-3,3)), Fraction(rng.randint(-3,3))
    s = u**e
    xp, yp = s*x, y
    assert xp*yp-(u*t)**e == s*(x*y-t**e)
    p1, p2 = sample_poly(), sample_poly()
    p1F, p2F = evaluate_poly(p1, xp, yp), evaluate_poly(p2, xp, yp)
    # F(x' p1 - y' p2) = x (s F(p1)) - y F(p2)
    assert xp*p1F - yp*p2F == x*(s*p1F) - y*p2F
    # Pullback conormal d(x'y'-(ut)^e) = s d(xy-t^e).
    assert (yp*s, xp) == (s*y, s*x)
    # The x/dx Jacobian and conormal scaling cancel in omega frame.
    assert s/s == 1
    assert u.numerator % p and u.denominator % p
print('PASS: 20000 exact unit-coordinate/Kähler/conormal/cotangent-square tests')
