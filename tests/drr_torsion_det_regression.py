"""Exact Smith-diagonal torsion determinant/discriminant regression for R=Z.

For (Z/p**e)^f, the genuine free presentation diag(p**e) on Z^f
has determinant p**(e*f), hence inverse determinant lattice
(1/p**(e*f)) Z. Repeated nodes over one prime add valuations.
This is NOT a Lean kernel check and not proof of global sheaf gluing.
"""
import random
from fractions import Fraction
from collections import defaultdict

rng = random.Random(20261011)
primes = [2, 3, 5, 7, 11, 13, 17, 19]
for case in range(12000):
    nodes = [(rng.choice(primes), rng.randint(1, 5), rng.randint(1, 4))
             for _ in range(rng.randint(0, 16))]
    multiplicity = defaultdict(int)
    det = 1
    for p, e, f in nodes:
        det *= (p**e)**f
        multiplicity[p] += e*f
    via_resolution = Fraction(1, det)
    via_divisor = Fraction(1)
    for p, n in multiplicity.items():
        via_divisor *= Fraction(1, p**n)
    assert via_resolution == via_divisor
print("PASS: 12000 exact integer torsion-determinant regressions")
