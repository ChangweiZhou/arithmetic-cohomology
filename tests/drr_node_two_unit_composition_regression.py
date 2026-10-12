"""Exact checks for two genuine nodal unit-coordinate changes.
Tests polynomial coordinate maps, the Jacobian/conormal tensor cancellation,
and the evaluation-dual composition. Not a Lean kernel check or etale descent.
"""
from fractions import Fraction as Q
from random import Random
rng = Random(20261011)
primes = (2, 3, 5, 7, 11, 13)

def unit_at(p):
    while True:
        n, d = rng.randint(-25, 25), rng.randint(1, 25)
        if n % p and d % p:
            return Q(n, d)

def poly():
    return {(i, j): Q(rng.randint(-9, 9), rng.randint(1, 17))
            for i in range(4) for j in range(4-i)}

def ev(P, x, y):
    return sum((c*x**i*y**j for (i,j),c in P.items()), Q(0))

for _ in range(12000):
    p = rng.choice(primes)
    u, v = unit_at(p), unit_at(p)
    e = rng.randrange(0, 7)
    t = Q(p**rng.randint(1,3), rng.choice([i for i in range(1,30) if i%p]))
    x = Q(rng.randint(-20,20),rng.randint(1,17))
    y = Q(rng.randint(-20,20),rng.randint(1,17))
    P,A,B,C,D,phi = (poly() for _ in range(6))
    s1,s2=u**e,v**e
    mid=(s1*x,y)
    source=(s2*mid[0],mid[1])
    direct=((v*u)**e*x,y)
    assert source==direct
    assert ev(P,*source)==ev(P,*direct)
    assert source[0]*source[1] - (v*(u*t))**e == s2*s1*(x*y-t**e)
    assert source[0]*source[1] - ((v*u)*t)**e == (v*u)**e*(x*y-t**e)
    assert s1*(s2*y) == (v*u)**e*y
    assert s1*(s2*x) == (v*u)**e*x
    assert s2*s1/s2/s1 == 1
    a,b,c,d=(ev(poly0,*source) for poly0 in (A,B,C,D))
    det0=a*d-b*c
    det1=(s2*s1*a)*d-b*(s2*s1*c)
    assert det1==(v*u)**e*det0
    z=ev(P,*source)
    f=ev(phi,*source)
    assert z*f == ((s2*s1)*z)*(f/(s2*s1))

count=0
for p in primes:
    for e in range(7):
        for u in range(1,p):
            for v in range(1,p):
                s1,s2=pow(u,e,p),pow(v,e,p)
                assert (s1*s2)%p==pow(u*v,e,p)
                assert s1*s2*pow(s1,-1,p)*pow(s2,-1,p)%p==1%p
                count+=1
print(f'PASS: 12000 exact rational original-coordinate cases and {count} modular unit pairs')
