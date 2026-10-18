# Check: for a=u/v and d = (squarefree part of v carried by odd valuations), the twisted curve
#   C_a^(d): (XZ - d Y^2)^2 = a^2 f0(X,Z)
# has good reduction at every prime p>=5 with v_p(v) odd, via the explicit substitution of the note.
import sympy as sp
X,Y,Z,V=sp.symbols('X Y Z V')
f0=X**4-8*X**3*Z-16*X*Z**3-4*Z**4
def check(u,v):
    fv=sp.factorint(v); odd=[p for p,e in fv.items() if e%2==1 and p>=5]
    d=sp.prod(odd) if odd else 1
    out=[]
    for p in odd:
        m=(fv[p]-1)//2
        b=sp.Rational(v,u)                                     # v_p(b)=2m+1
        eps=sp.Rational(b*d, p**(2*m+2))                       # unit at p
        assert sp.Rational(eps).p % p and sp.Rational(eps).q % p
        # (XZ - dY^2)^2 = a^2 f0  <=>  (bXZ - b d Y^2)^2 = f0 ; put Y = V/p^(m+1): b d Y^2 = eps V^2
        G=sp.expand((b*X*Z-eps*V**2)**2-f0)
        num,den=sp.fraction(sp.together(G))
        # reduce mod p: b == 0 mod p
        Gp=sp.Poly(sp.expand(num),X,Z,V,modulus=p)
        red=sp.Poly(sp.expand(eps**2*V**4-f0)*sp.Rational(1,1),X,Z,V)
        # smoothness of eps^2 V^4 = f0 mod p: f0 squarefree mod p and p != 2
        disc=sp.discriminant(sp.Poly(f0.subs(Z,1),X))
        out.append((p, fv[p], int(sp.Mod(disc,p))!=0))
    return d,out
for (u,v) in [(5,8),(131,275),(7,6)]:
    print((u,v),check(u,v))
