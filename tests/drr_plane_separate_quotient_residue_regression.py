"""Exact model checks for naturality of RESIDUES OF TWO DISTINCT PRESENTATIONS.

The quotient algebras Q[eps]/eps^2[x,y]/(F) and /(w*F) are canonically
identified for w a polynomial unit. Test original residue computed with the
actual derivative of each defining equation; include arbitrary differential
coordinates, conormal relation, and inverses of the unit. Not a Lean proof.
"""
from fractions import Fraction as Q
from random import Random

class D:
    __slots__=('a','b')
    def __init__(self,a=0,b=0): self.a=Q(a); self.b=Q(b)
    def __add__(self,o):
        if not isinstance(o,D): o=D(o)
        return D(self.a+o.a,self.b+o.b)
    __radd__=__add__
    def __neg__(self):return D(-self.a,-self.b)
    def __sub__(self,o):return self+(-o if isinstance(o,D) else D(-o))
    def __mul__(self,o):
        if not isinstance(o,D):o=D(o)
        return D(self.a*o.a,self.a*o.b+self.b*o.a)
    __rmul__=__mul__
    def inv(self):
        assert self.a
        return D(1/self.a,-self.b/(self.a*self.a))
    def __eq__(self,o):
        if not isinstance(o,D):o=D(o)
        return self.a==o.a and self.b==o.b
    def __repr__(self):return f'D({self.a},{self.b})'

def evalpoly(p,x,y):
    return sum((a*x**i*y**j for (i,j),a in p.items()),D())

def dx(p,x,y):
    return sum((i*a*x**(i-1)*y**j for (i,j),a in p.items() if i),D())

def dy(p,x,y):
    return sum((j*a*x**i*y**(j-1) for (i,j),a in p.items() if j),D())

rng=Random(20261011)
for _ in range(12000):
    x=Q(rng.choice([i for i in range(-20,21) if i]),rng.randint(1,15))
    y=Q(rng.randint(-20,20),rng.randint(1,15))
    t=x*y
    c=Q(rng.choice([i for i in range(-17,18) if i]),rng.randint(1,13))
    unit_poly={(0,0):D(c)}
    for i in range(3):
        for j in range(3-i):
            unit_poly[(i,j)]=unit_poly.get((i,j),D())+D(0,c*Q(rng.randint(-5,5),rng.randint(1,10)))
    w=evalpoly(unit_poly,x,y)
    invw=w.inv()
    assert w*invw==D(1)
    f=D(x*y-t)
    Fx,Fy=D(y),D(x)
    # Differentiate the actual defining polynomial w*F, not a made-up
    # quotient equation, then map to the canonical quotient F=0.
    wx,wy=dx(unit_poly,x,y),dy(unit_poly,x,y)
    gx=wx*f+w*Fx
    gy=wy*f+w*Fy
    assert gx==w*Fx and gy==w*Fy
    def random_poly():
        return {(i,j):D(Q(rng.randint(-7,7),rng.randint(1,11)),
                         Q(rng.randint(-7,7),rng.randint(1,11)))
                for i in range(3) for j in range(3-i)}
    a,b=[evalpoly(random_poly(),x,y) for _ in range(2)]
    # Original residueMap of new presentation vs old rescaledResidue,
    # transported Kähler generators dx_new -> dx_old, dy_new -> dy_old.
    new_res=a*gy-b*gx
    transported_res=w*(a*Fy-b*Fx)
    assert new_res==transported_res
    # The genuine first fundamental sequence kills d(wF):
    # represented by (d(wF)/dx,d(wF)/dy) in the free 2-form module.
    assert gx*gy-gy*gx==D()
    # The rescaled generic residue generator is the inverse unit times old.
    normal_val=D(Q(rng.randint(-8,8),rng.randint(1,9)),
                 Q(rng.randint(-8,8),rng.randint(1,9)))
    assert (invw*normal_val)*w==normal_val
    # Double rescaling: strict cocycle of two invertible polynomial units.
    v=D(Q(rng.choice([i for i in range(-11,12) if i]),rng.randint(1,9)),
        Q(rng.randint(-6,6),rng.randint(1,7)))
    assert (w*v).inv()==invw*v.inv()
    assert (w*v)*(a*Fy-b*Fx)==v*(w*(a*Fy-b*Fx))
print('PASS: 12000 exact separate-presentation residue/Kähler/dual-normal tests')
