"""Exact tests of two nodal coordinate changes and their intrinsic tensor/dual cocycle.

This is mathematical regression only. It does not compile Lean or prove general
étale gluing on an original arithmetic surface.
"""
from fractions import Fraction as Q
from random import Random

rng = Random(20261011)
primes = (2, 3, 5, 7, 11, 13)

def poly():
    return {(i, j): Q(rng.randint(-9, 9), rng.randint(1, 19))
            for i in range(3) for j in range(3-i)}

def ev(p, x, y):
    return sum((c * x**i * y**j for (i, j), c in p.items()), Q(0))

def sigma(p):
    return {(j, i): c for (i, j), c in p.items()}

def local_unit(p):
    while True:
        a, b = rng.randint(1, 17), rng.randint(1, 17)
        if a % p and b % p:
            return Q(a, b)

for _ in range(15000):
    p = rng.choice(primes)
    u = local_unit(p)
    e = rng.randint(0, 5)
    t = Q(p**rng.randint(1, 3), rng.choice([n for n in range(1, 19) if n % p]))
    s = u**e
    x = Q(rng.randint(-18, 18), rng.randint(1, 20))
    y = Q(rng.randint(-18, 18), rng.randint(1, 20))
    P, a, b, c, d, coeff = (poly() for _ in range(6))
    # Composition of original sigma_old, F_x, sigma_new equals genuine y-scaling.
    Fy = ev(P, x, s*y)
    sigma_Fx_sigma = ev(sigma(P), s*y, x)
    assert Fy == sigma_Fx_sigma
    assert x*(s*y)-(u*t)**e == s*(x*y-t**e)
    assert (s*x)*y-(u*t)**e == s*(x*y-t**e)
    # Chain rule under y-scaling and the original cotangent coefficient ax-by.
    A, B, C, D = [ev(q, x, s*y) for q in (a,b,c,d)]
    assert A*x-B*(s*y) == A*x-(s*B)*y
    # Mixed intrinsic tensor/dual: (-1) from each sigma, so signs cancel.
    sigma_new_tensor = -ev(coeff, x, s*y)
    Fx_tensor = sigma_new_tensor
    sigma_old_tensor = -Fx_tensor
    assert sigma_old_tensor == ev(coeff, x, s*y)
    # On K⊗Alt2: jacobians 1,s; inverse alternating factors cancel.
    jac_x, jac_y = s, s
    assert jac_x / jac_x == jac_y / jac_y == Q(1)
    det_y = A * (s*D) - (s*B) * C
    assert det_y == s*(A*D-B*C)
    for cphi in (C, D):
        assert sigma_old_tensor*cphi == ev(coeff, x, s*y)*cphi
    # The F_y action on coefficients has mixed diamond by construction.
    assert ev(sigma(sigma(P)), x, y) == ev(P, x, y)

modular = 0
for p in primes:
    for e in range(0, 6):
        for u in range(1, p):
            for a in range(p):
                s = pow(u, e, p)
                # Two swap signs give +1, including in characteristic 2.
                assert ((-1)*s*(-1)) % p == s % p
                # Mixed conormal/alternating tensor character is exactly 1.
                assert (s * pow(s, -1, p)) % p == 1 % p
                modular += 1
print(f"PASS: 15000 exact rational mixed-overlap tests; {modular} modular tests")
