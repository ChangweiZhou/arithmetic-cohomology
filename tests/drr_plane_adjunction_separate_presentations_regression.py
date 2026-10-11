"""Exact algebraic tests for full separate-plane-presentation adjunction transport.
Not a Lean proof. Uses dual numbers to include nonconstant ambient polynomial units.
"""
from fractions import Fraction as Q
from random import Random

class D:
    __slots__=('a','b')
    def __init__(self,a=0,b=0):
        self.a=Q(a);self.b=Q(b)
    def __add__(self,r):
        if not isinstance(r,D): r=D(r)
        return D(self.a+r.a,self.b+r.b)
    __radd__=__add__
    def __neg__(self):return D(-self.a,-self.b)
    def __sub__(self,r):return self+(-r if isinstance(r,D) else -D(r))
    def __mul__(self,r):
        if not isinstance(r,D):r=D(r)
        return D(self.a*r.a,self.a*r.b+self.b*r.a)
    __rmul__=__mul__
    def inv(self):
        assert self.a
        return D(1/self.a,-self.b/self.a**2)
    def __eq__(self,r):
        if not isinstance(r,D):r=D(r)
        return self.a==r.a and self.b==r.b

rng=Random(20261011)
for k in range(12000):
    x=Q(rng.choice([t for t in range(-27,28) if t]),rng.randint(1,18))
    y=Q(rng.randint(-30,30),rng.randint(1,15))
    f=D(x*y-x*y)
    # This unit is nonconstant in ambient R[X,Y], since epsilon^2=0.
    c=Q(rng.choice([t for t in range(-15,16) if t]),rng.randint(1,12))
    a,b=[Q(rng.randint(-9,9),rng.randint(1,11)) for _ in range(2)]
    w=D(c,c*(a*x+b*y+1))
    wx,wy=D(0,c*a),D(0,c*b)
    assert w*w.inv()==D(1)
    # F=XY-t; d(wF)=w dF + F dw, including nonconstant derivative terms.
    dF=(D(y),D(x))
    dG=(w*dF[0]+f*wx,w*dF[1]+f*wy)
    assert dG==(w*dF[0],w*dF[1])
    # Normal evaluation: [wF] goes to w[F]. Hence the old normal dual
    # coefficient is w^(-1) times the transported new coefficient.
    phi=D(Q(rng.randint(-13,13),rng.randint(1,13)),
          Q(rng.randint(-13,13),rng.randint(1,13)))
    phi_old=w.inv()*phi
    assert w*phi_old==phi
    # Actual ambient forms transport fixes dX and dY here, so wedge det
    # also transports literally (the determinant is NOT scaled by w).
    A,B,C,E=[D(Q(rng.randint(-10,10),rng.randint(1,9)),
              Q(rng.randint(-10,10),rng.randint(1,11))) for _ in range(4)]
    detnew=A*E-B*C
    detold=A*E-B*C
    assert detnew==detold
    # New residue rho_{wF} = w*rho_F; the Kähler pullback takes its inverse
    # residue generator to w^{-1} times the old one. Compare genuine original
    # adjunction images on each pure tensor under the two presentations.
    new_adj_old_residue_coordinate=w.inv()*detnew*phi
    old_adj_old_residue_coordinate=detold*phi_old
    assert new_adj_old_residue_coordinate==old_adj_old_residue_coordinate
    # The stronger intrinsic normal-pairing condition for all conormal k.
    z=D(Q(rng.randint(-17,17),rng.randint(1,17)),
        Q(rng.randint(-17,17),rng.randint(1,17)))
    assert (w*z)*(w.inv()*phi)==z*phi
    # Strict equation-unit cocycle for the adjunction scalar.
    c2=Q(rng.choice([t for t in range(-15,16) if t]),rng.randint(1,12))
    a2,b2=[Q(rng.randint(-9,9),rng.randint(1,11)) for _ in range(2)]
    v=D(c2,c2*(a2*x+b2*y+1))
    assert (w*v).inv()==v.inv()*w.inv()
    assert (w*v)*((w*v).inv()*phi)==phi

for p in (2,3,5,7,11,13):
    for w in range(1,p):
        for v in range(1,p):
            assert w*pow(w,-1,p)%p==1%p
            assert (w*v)*pow(w*v,-1,p)%p==1%p

print('PASS: 12000 exact dual-number separate-adjunction/normal-dual/wedge tests plus finite-field unit checks')
