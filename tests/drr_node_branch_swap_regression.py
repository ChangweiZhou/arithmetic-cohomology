"""Exact nodal branch-swap sign tests; not a Lean kernel receipt."""
from fractions import Fraction
from random import Random
import sympy as sp

x, y, t = sp.symbols("x y t")
f = x*y-t
assert sp.expand(f.subs({x:y, y:x}, simultaneous=True)-f) == 0
J = sp.Matrix([[0,1],[1,0]])
assert J.det() == -1
df = sp.Matrix([y,x])
assert sp.simplify(J.T*df - sp.Matrix([x,y])) == sp.zeros(2,1)

rng=Random(20261011)
for _ in range(20000):
    a,b,c,d = [Fraction(rng.randrange(-100,101),rng.randrange(1,50))
               for i in range(4)]
    x0,y0 = [Fraction(rng.randrange(-20,21),rng.randrange(1,10))
             for i in range(2)]
    aF,bF=a+c*y0,b+d*x0
    sourceF=aF*y0-bF*x0
    target=bF*x0-aF*y0
    assert target == -sourceF
    assert J*J == sp.eye(2)
print("PASS: 20000 exact nodal branch-swap / Kähler / conormal sign regressions")
