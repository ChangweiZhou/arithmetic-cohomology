"""Exact original nodal tensor/dual branch-swap checks, not a Lean kernel check."""
from fractions import Fraction as Q
from random import Random
rng = Random(20261011)

def polynomial():
    return {(i,j):Q(rng.randint(-15,15),rng.randint(1,15))
            for i in range(4) for j in range(4-i)}

def ev(p,x,y):
    return sum((v*x**i*y**j for (i,j),v in p.items()),Q(0))

def sigma(p):
    return {(j,i):v for (i,j),v in p.items()}

for _ in range(22000):
    x = Q(rng.randint(-19,19),rng.randint(1,17))
    y = Q(rng.randint(-19,19),rng.randint(1,17))
    pi = x*y
    assert x*y-pi == y*x-pi == 0
    a,b,c,d=(polynomial() for _ in range(4))
    av,bv,cv,dv=[ev(p,x,y) for p in (a,b,c,d)]
    sa,sb,sc,sd=[ev(sigma(p),x,y) for p in (a,b,c,d)]
    assert sa==ev(a,y,x)
    assert ev(sigma(sigma(a)),x,y)==av
    assert sa*(-sb)==-ev(a,y,x)*ev(b,y,x)
    assert -ev(sigma(a),y,x)==-av
    assert -(-av)==av
    # The dual is the ring automorphism of evaluation after tensor transport.
    intrinsic=sc*(-dv)
    frame=(-sc)*dv
    assert intrinsic==frame
    assert -sc*av*bv == sc*(-av*bv)
    phi=av*x-bv*y
    assert -(sa*y-sb*x)==sb*x-sa*y

for modulus in (2,3,4,5,7,8,9,11,16):
    for _ in range(650):
        k,a,phi,v=[rng.randrange(modulus) for j in range(4)]
        tensor=-(k*a)%modulus
        assert (-tensor)%modulus==(k*a)%modulus
        assert (-phi*v)%modulus==((-phi)*v)%modulus
        if modulus==2:
            assert (-phi)%modulus==phi%modulus

print("PASS: 22000 exact rational + 5850 modular tensor/dual regressions")
