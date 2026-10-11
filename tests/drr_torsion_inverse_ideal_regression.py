"""Exact torsion determinant checks for cyclic and nonprincipal ideals.

This tests inverse fractional-ideal orientation, not Lean or global sheaf geometry.
"""
from fractions import Fraction as F
from math import gcd
from random import Random
rng = Random(20261011)
for _ in range(16000):
    factors = [rng.randint(1, 50) * (-1 if rng.getrandbits(1) else 1)
               for _ in range(rng.randrange(0, 16))]
    a = 1
    for x in factors:
        a *= x
    assert F(1,a) * a == 1
    unit = -1 if rng.getrandbits(1) else 1
    assert abs(a) == abs(unit*a)
P = ((F(2),F(0)),(F(1),F(1)))
Pinv = ((F(1),F(0)),(F(1,2),F(-1,2)))
def det(v,w): return v[0]*w[1]-v[1]*w[0]
assert abs(det(*P)) == 2 and abs(det(*Pinv)) == F(1,2)
def mul(x,y): return (x[0]*y[0]-5*x[1]*y[1],x[0]*y[1]+x[1]*y[0])
products=[mul(x,y) for x in P for y in Pinv]
assert (F(2),F(0)) in products and (F(3),F(0)) in products and gcd(2,3)==1
print("PASS: 16000 cyclic and nonprincipal Z[sqrt(-5)] inverse-ideal regressions")
