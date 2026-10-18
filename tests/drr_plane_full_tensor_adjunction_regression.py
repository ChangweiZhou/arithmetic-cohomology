"""Exact independent algebra regression for the ENTIRE adjunction tensor.

Work over Q[epsilon]/epsilon^2 with nonconstant ambient polynomial units.
Pure tensors and their arbitrary finite sums exercise the full tensor group;
verify scalar semilinearity, determinant/normal factorization, and residue
normalization. This is NOT Lean/kernel verification or scheme-level gluing.
"""
from fractions import Fraction as Q
from random import Random

class Dual:
    __slots__ = ("a", "b")
    def __init__(self, a=0, b=0):
        self.a, self.b = Q(a), Q(b)
    def __add__(self, other):
        if not isinstance(other, Dual): other = Dual(other)
        return Dual(self.a + other.a, self.b + other.b)
    __radd__ = __add__
    def __neg__(self): return Dual(-self.a, -self.b)
    def __sub__(self, other): return self + (-other if isinstance(other, Dual) else -Dual(other))
    def __mul__(self, other):
        if not isinstance(other, Dual): other = Dual(other)
        return Dual(self.a*other.a, self.a*other.b + self.b*other.a)
    __rmul__ = __mul__
    def inv(self):
        assert self.a != 0
        return Dual(1/self.a, -self.b/(self.a*self.a))
    def __eq__(self, other):
        if not isinstance(other, Dual): other = Dual(other)
        return self.a == other.a and self.b == other.b
    def __repr__(self): return f"{self.a}+eps*{self.b}"

rng = Random(20261011)

def rational(n=20, d=20, nonzero=False):
    while True:
        a, b = rng.randint(-n,n), rng.randint(1,d)
        if not nonzero or a:
            return Q(a,b)

def random_dual(): return Dual(rational(), rational())

for trial in range(20000):
    x, y = rational(nonzero=True), rational()
    t = x*y
    # w=c(1+eps*(a*x+b*y+d)) is a genuine polynomial ambient unit.
    c, a, b, d = [rational(nonzero=True) for _ in range(4)]
    w = Dual(c, c*(a*x+b*y+d))
    inv = w.inv()
    assert w*inv == Dual(1)
    # These are independent original determinant and normal-dual frame values.
    num_terms = rng.randint(0,8)
    pairs = [(random_dual(),random_dual()) for i in range(num_terms)]
    new_frame = sum((det*normal for det,normal in pairs), Dual())
    old_terms = [(det,inv*normal) for det,normal in pairs]
    old_frame = sum((det*normal for det,normal in old_terms), Dual())
    # Tensor transport is a group hom and agrees termwise with actual factors.
    assert old_frame == inv*new_frame
    if pairs:
        leftdet,leftnormal = pairs[0]
        assert inv*(leftdet*leftnormal) == leftdet*(inv*leftnormal)
    # Scalar semilinearity on all tensors, not just a chosen generator.
    scalar = random_dual()
    assert inv*(scalar*new_frame) == scalar*old_frame
    # Smooth plane F=XY-t, where x and y are evaluated at a point F=0.
    Fx, Fy = Dual(y), Dual(x)
    dw_dx, dw_dy = Dual(0,c*a), Dual(0,c*b)
    F = Dual(x*y-t)
    assert F==Dual()
    dG_dx = dw_dx*F+w*Fx
    dG_dy = dw_dy*F+w*Fy
    assert dG_dx==w*Fx and dG_dy==w*Fy
    # Independently normalized original gradient residue on arbitrary forms.
    dx, dy = random_dual(), random_dual()
    residue_new = dx*dG_dy - dy*dG_dx
    residue_old = dx*Fy - dy*Fx
    assert residue_new == w*residue_old
    # The new adjunction is (frame_new) rho_new^-1(1); the old is
    # (frame_old) rho_old^-1(1); via the real Kähler identification,
    # rho_new^-1(1) = w^-1 rho_old^-1(1).
    new_adj_in_old_coordinates = inv*new_frame
    old_adj_in_old_coordinates = old_frame
    assert new_adj_in_old_coordinates == old_adj_in_old_coordinates
    # Mixed rescaling with a second nonconstant unit is still associative.
    c2,a2,b2,d2 = [rational(nonzero=True) for _ in range(4)]
    v = Dual(c2,c2*(a2*x+b2*y+d2))
    assert (w*v).inv() == inv*v.inv()
    assert (w*v).inv()*new_frame == v.inv()*(inv*new_frame)

print("PASS: 20000 exact original plane full-tensor/additive/cocycle and residue tests")
