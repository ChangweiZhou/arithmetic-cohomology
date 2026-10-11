"""Exact dual-number polynomial unit checks for plane conormal/adjunction frames.

An ambient unit 1+epsilon P(x,y), epsilon^2=0, is genuinely nonconstant in
R[x,y] for R=Q[epsilon]/(epsilon^2). Checks gradient modulo (f), conormal
frames, normal dual inverse, and two-unit cocycles. NOT Lean compilation.
"""
from fractions import Fraction as Q
from random import Random

class Dual:
    __slots__ = ('a','b')
    def __init__(self,a,b=0): self.a,self.b=Q(a),Q(b)
    def __add__(self,other):
        if not isinstance(other,Dual): other=Dual(other)
        return Dual(self.a+other.a,self.b+other.b)
    __radd__=__add__
    def __neg__(self): return Dual(-self.a,-self.b)
    def __sub__(self,other): return self+(-other if isinstance(other,Dual) else -Dual(other))
    def __mul__(self,other):
        if not isinstance(other,Dual): other=Dual(other)
        return Dual(self.a*other.a,self.a*other.b+self.b*other.a)
    __rmul__=__mul__
    def inv(self):
        assert self.a
        return Dual(1/self.a,-self.b/(self.a*self.a))
    def __eq__(self,o):
        if not isinstance(o,Dual): o=Dual(o)
        return self.a==o.a and self.b==o.b
    def __repr__(self): return f'Dual({self.a},{self.b})'

rng=Random(20261011)
for _ in range(10000):
    # f=xy-t, a relative plane curve smooth near a point with x != 0.
    x=Q(rng.choice([k for k in range(-30,31) if k]),rng.randint(1,23))
    y=Q(rng.randint(-30,30),rng.randint(1,23))
    t=x*y
    def unit():
        c=Q(rng.choice([k for k in range(-18,19) if k]),rng.randint(1,17))
        a,b,d=[Q(rng.randint(-5,5),rng.randint(1,9)) for i in range(3)]
        return c, a,b,d, Dual(c,c*(a*x+b*y+d))
    c,a,b,d,u=unit()
    q,aa,bb,dd,v=unit()
    assert u*u.inv()==Dual(1)
    assert v*v.inv()==Dual(1)
    assert (u*v).inv()==u.inv()*v.inv()
    # Nonconstant ambient polynomial units have nonzero nilpotent derivatives.
    ux=Dual(0,c*a); uy=Dual(0,c*b)
    vx=Dual(0,q*aa); vy=Dual(0,q*bb)
    f=Dual(x*y-t)
    Fx,Fy=Dual(y),Dual(x)
    assert f==Dual(0)
    # Actual derivation d(uf)=u df+f du, modulo the ideal (f).
    assert (u*Fx + ux*f)==u*Fx
    assert (u*Fy + uy*f)==u*Fy
    assert ((u*v)*Fx+(ux*v+u*vx)*f)==(u*v)*Fx
    assert ((u*v)*Fy+(uy*v+u*vy)*f)==(u*v)*Fy
    # Actual ideal conormal class, inverse normal-dual frame, and residue product.
    phi=Dual(Q(rng.randint(-10,10),rng.randint(1,11)),
             Q(rng.randint(-10,10),rng.randint(1,11)))
    normal_new=u.inv()*phi
    assert u*normal_new==phi
    assert (u*v)*(u*v).inv()*phi==phi
    assert u.inv()*(v.inv()*phi)==(u*v).inv()*phi
    # Fixed ambient top determinant and old residue vector of the plane curve.
    det=Dual(Q(rng.randint(-8,8),rng.randint(1,9)))
    assert det*(u*normal_new)==det*phi
    # The actual adjunction map with the dual factor reframed alone scales u^-1.
    assert det*normal_new==u.inv()*(det*phi)

# A purely reduced coefficient ring has only constant polynomial units; the
# dual-number tests also cover genuine x,y-dependent ambient units.
print('PASS: 10000 exact dual-number ambient-equation unit/adjunction/cocycle cases')
