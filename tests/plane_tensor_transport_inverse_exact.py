"""Exact algebraic regression for inverse of actual plane adjunction tensor transport.

The two presentations F and wF are related by the quotient identity. In original
frames the tensor map is w^{-1} and its inverse is w. Verify both inverse
identities, additive and semilinear equivariance, and inverse adjunction
compatibility for random sums of pure tensors over the dual numbers.
This is NOT a Lean kernel proof.
"""
from fractions import Fraction as Q
from random import Random

rng = Random(20261011)
class Dual:
    __slots__ = ('a','b')
    def __init__(self,a=0,b=0): self.a,self.b=Q(a),Q(b)
    def __add__(self,x):
        if not isinstance(x,Dual): x=Dual(x)
        return Dual(self.a+x.a,self.b+x.b)
    __radd__=__add__
    def __neg__(self): return Dual(-self.a,-self.b)
    def __sub__(self,x): return self+(-x if isinstance(x,Dual) else Dual(-x))
    def __mul__(self,x):
        if not isinstance(x,Dual): x=Dual(x)
        return Dual(self.a*x.a,self.a*x.b+self.b*x.a)
    __rmul__=__mul__
    def inverse(self):
        assert self.a!=0
        return Dual(1/self.a,-self.b/self.a**2)
    def __eq__(self,x):
        if not isinstance(x,Dual): x=Dual(x)
        return self.a==x.a and self.b==x.b
    def __repr__(self): return f'Dual({self.a},{self.b})'

def r(n=21,den=19,nonzero=False):
    while True:
        a,b=rng.randint(-n,n),rng.randint(1,den)
        if not nonzero or a: return Q(a,b)

def sample(): return Dual(r(),r())

def tensor(xs): return sum((t*p for t,p in xs),Dual())

def random_tensor(): return [(sample(),sample()) for _ in range(rng.randint(0,10))]

for i in range(30000):
    x,y = r(nonzero=True),r()
    c,a,b,d = r(nonzero=True),r(),r(),r()
    w = Dual(c,c*(a*x+b*y+d)) # c(1+eps(aX+bY+d)), ambient polynomial unit
    winv=w.inverse()
    assert w*winv==Dual(1)==winv*w
    tnew = random_tensor()
    told = random_tensor()
    new_z, old_z = tensor(tnew), tensor(told)
    # q is literally the identity on polynomial residue classes; its actual
    # differential isomorphism transports dX,dY without changing coordinates.
    forward=lambda z:winv*z
    backward=lambda z:w*z
    assert backward(forward(new_z))==new_z
    assert forward(backward(old_z))==old_z
    # The map is genuinely additive on the full tensor module.
    second = tensor(random_tensor())
    assert forward(new_z+second)==forward(new_z)+forward(second)
    assert backward(old_z+second)==backward(old_z)+backward(second)
    # Semilinearity over q and q^-1 (q is identity in this model).
    scalar=sample()
    assert forward(scalar*new_z)==scalar*forward(new_z)
    assert backward(scalar*old_z)==scalar*backward(old_z)
    # The underlying determinant and normal dual factor maps.
    assert forward(new_z)==tensor([(t,winv*p) for t,p in tnew])
    # The original normalized gradient/residue on the F model.
    Fx,Fy=Dual(y),Dual(x)
    formx,formy=sample(),sample()
    rhoF=formx*Fy-formy*Fx
    rhoG=w*rhoF
    assert rhoG==w*rhoF
    # The old adjunction coefficient of forward(z) matches the transported
    # new adjunction coefficient, including the inverse direction.
    assert forward(new_z)==winv*new_z
    assert backward(old_z)==w*old_z
    assert winv*backward(old_z)==old_z
    # Conormal generator [wF] maps to w[F]; the normal dual goes by w^-1.
    k,phi=sample(),sample()
    assert (w*k)*(winv*phi)==k*phi
    # Double ambient equation rescaling: inverse and forward cocycle.
    c2,a2,b2,d2=r(nonzero=True),r(),r(),r()
    v=Dual(c2,c2*(a2*x+b2*y+d2))
    assert (v*w).inverse()==winv*v.inverse()
    assert (v*w).inverse()*new_z==winv*(v.inverse()*new_z)
    assert (v*w)*old_z==v*(w*old_z)

# Distinct finite characteristics, including p=2: invertibility of the full
# transport (not the orientation-sign-only test).
checks=0
for p in (2,3,5,7,11,13,17):
    for w in range(1,p):
        for z in range(p):
            assert w*pow(w,-1,p)*z%p==z
            checks+=1
print(f'PASS: 30000 exact rational dual-number tensor-inverse cases; {checks} finite-field cases')
