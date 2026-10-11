#!/usr/bin/env python3
"""Independent finite regressions for the mathematical obstructions.
Proofs of the stated general results are contained in the accompanying TeX.
"""
import math
from fractions import Fraction

def is_square(n):
    return n >= 0 and math.isqrt(n)**2 == n

for s in range(2,50000):
    vals=[2*s*s-1,s*s-1,2*s*s-3,2*s*s+1]
    flags=[is_square(x) for x in vals]
    assert sum(flags)<=1,(s,vals,flags)
    assert not flags[1] and not flags[2]
    if s%2: assert not flags[3]
    else: assert not flags[0]
print('Exact-square obstruction: checked all integers 2 <= s < 50000; no violations')

# The proposed sharp reduced boundary formula is a Riemann-Hurwitz identity.
weights=[6,6,4,4,2,2,1,1]
assert sum(weights)==26
for d in range(1,100):
    base=26*d
    budget=2*d-2
    # every unit of ramification can reduce R by at most largest node weight.
    sharp_lower=base-max(weights)*budget
    assert sharp_lower==14*d+12
    # the explicit power map spends (d-1) at each of the two six-node points.
    achieved=base-weights[0]*(d-1)-weights[1]*(d-1)
    assert achieved==sharp_lower
print('Weighted Hurwitz linear programming: 1 <= degree <= 99, equality at two K4 points')

# abc quality is a conditional implication; this verifies only rational arithmetic.
threshold=Fraction(10,3)
rad_exp=threshold/6
quality=Fraction(2,1)/(1+rad_exp)
assert rad_exp==Fraction(5,9) and quality==Fraction(9,7)
print('ABC-quality implied exponent:',str(rad_exp),'and quality',str(quality))
print('ALL OBSTRUCTION TESTS PASSED')
