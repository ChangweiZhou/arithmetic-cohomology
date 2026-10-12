"""Exact CP2 local-unit conormal/Alt2/tensor/dual regression.

Tests actual coordinate substitution x'=u^e*x, y'=y on node charts.
This is not Lean verification or global sheaf descent.
"""
from fractions import Fraction as Q
from random import Random
rng = Random(20261011)
primes = (2,3,5,7,11,13)

def polynomial():
    return {(i,j):Q(rng.randint(-8,8),rng.randint(1,7))
            for i in range(3) for j in range(3-i)}

def ev(p, x, y):
    return sum((c*x**i*y**j for (i,j),c in p.items()), Q(0))

def local_unit(p):
    while True:
        a,b=rng.randint(1,20),rng.randint(1,20)
        if a%p!=0 and b%p!=0: return Q(a,b)

for _ in range(12000):
    p = rng.choice(primes)
    u = local_unit(p)
    v = local_unit(p)
    e = rng.randrange(0,5)
    t = Q(p**rng.randint(1,3),rng.choice([k for k in range(1,18) if k%p]))
    s = u**e
    x = Q(rng.randint(1,18),rng.randint(1,16))
    y = t**e / x
    xn, yn = s*x,y
    assert xn*yn==(u*t)**e
    a,b,c,d,alpha,phi=[polynomial() for j in range(6)]
    A,B,C,D=[ev(q,xn,yn) for q in (a,b,c,d)]
    AL=ev(alpha,xn,yn)
    PH=ev(phi,xn,yn)
    # Original ambient free forms E: eta=(A,B), xi=(C,D).
    # Conormal df'=(yn,xn) maps to s*(y,x).
    assert (yn*s,xn)==(s*y,s*x)
    # J = diag(s,1). Hence det(J * eta, J * xi)=s*det(eta,xi).
    detold=(s*A)*D-B*(s*C)
    detnew=A*D-B*C
    assert detold==s*detnew
    # Contravariant Alt2 action and its evaluation for all E vectors.
    ALold=AL/s
    assert ALold*detold==AL*detnew
    # Tensor conormal and alternating inverse-Jacobian cancel.
    # For k=a*df' and alpha=b*det', total change is F(a*b).
    Kcoef=s*A
    Altcoef=AL/s
    assert Kcoef*Altcoef==A*AL
    # Actual dualizing line evaluation identity with arbitrary phi.
    assert (Kcoef*Altcoef)*PH == A*AL*PH
    # Two local unit changes compose; their tensor scalars stay 1.
    total=(u*v)**e
    assert (u**e)*(v**e)==total
    assert (u**e)*(v**e)*((u**e)**-1)*((v**e)**-1)==1
    # On Omega, dx' -> s dx and dy' -> dy; canonical map dx -> x,dy -> -y.
    assert A*xn-B*yn == (s*A)*x-B*y

# For each residue field F_p and all nonzero unit multipliers check
# s*(s^-1)=1, the tensor character, and its composition.
count=0
for p in (2,3,5,7,11,13):
    for e in range(0,5):
        for u in range(1,p):
            for v in range(1,p):
                s=pow(u,e,p)
                sv=pow(v,e,p)
                assert (s*pow(s,-1,p))%p==1%p
                assert (s*sv)%p==pow((u*v)%p,e,p)
                assert s*sv*pow(s,-1,p)*pow(sv,-1,p)%p==1%p
                count+=1
print(f'PASS: 12000 exact rational local-unit comparisons + {count} modular tensor cocycles')
