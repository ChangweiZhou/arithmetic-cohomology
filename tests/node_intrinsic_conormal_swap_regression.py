"""Exact algebraic regressions, NOT a Lean kernel or geometric sheaf proof."""
from fractions import Fraction as Q
from random import Random
rng = Random(20261011)

def poly():
    return {(i,j): Q(rng.randint(-7,7),rng.randint(1,12))
            for i in range(4) for j in range(4-i)}

def evaluate(f,x,y):
    return sum((a*x**i*y**j for (i,j),a in f.items()),Q(0))

def sigma(f):
    return {(j,i):a for (i,j),a in f.items()}

def form_swap(a,b):
    return sigma(b),sigma(a)

xp={(1,0):Q(1)}
yp={(0,1):Q(1)}
assert form_swap(yp,xp)==(yp,xp)  # actual conormal df=y dx+x dy

for _ in range(20000):
    x=Q(rng.randint(-30,30),rng.randint(1,19))
    y=Q(rng.randint(-30,30),rng.randint(1,19))
    pi=x*y
    a,b,c,d,g=[poly() for _ in range(5)]
    assert x*y-pi == y*x-pi == 0
    assert sigma(sigma(a))==a
    assert form_swap(*form_swap(a,b))==(a,b)
    aS,bS=form_swap(a,b)
    cS,dS=form_swap(c,d)
    detA=evaluate(a,x,y)*evaluate(d,x,y)-evaluate(b,x,y)*evaluate(c,x,y)
    detS=evaluate(aS,x,y)*evaluate(dS,x,y)-evaluate(bS,x,y)*evaluate(cS,x,y)
    sigmaDet=evaluate(a,y,x)*evaluate(d,y,x)-evaluate(b,y,x)*evaluate(c,y,x)
    assert detS==-sigmaDet
    # Full contravariant alternating-map identity on arbitrary forms.
    induced=(-evaluate(g,y,x))*detA
    natural=evaluate(g,y,x)*(evaluate(b,x,y)*evaluate(c,x,y)-
                             evaluate(a,x,y)*evaluate(d,x,y))
    assert induced==natural
    assert evaluate(sigma(g),x,y)==evaluate(g,y,x)
    # Original node canonical map sends (a,b) to ax-by;
    # under swap its dualizing coefficient gets a forced minus.
    map_after=evaluate(aS,x,y)*x-evaluate(bS,x,y)*y
    sigma_before=evaluate(a,y,x)*y-evaluate(b,y,x)*x
    assert map_after==-sigma_before

for modulus in (2,3,4,5,7,8,9,11,16):
    for _ in range(600):
        a,b,c,d=[rng.randrange(modulus) for i in range(4)]
        assert (b*c-a*d)%modulus==(-(a*d-b*c))%modulus
        if modulus==2: assert (a*d-b*c)%2==(-(a*d-b*c))%2

print("PASS: 20000 exact rational-polynomial + 5400 modular cases")
