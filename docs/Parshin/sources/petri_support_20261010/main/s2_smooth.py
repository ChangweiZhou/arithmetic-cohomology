# Check smoothness over F_l of C: (XZ-Y^2)^2 - p^(2N) (YZ - p^(6j) X^2)(X^2+Z^2) for sample (p,N,j),
# by exhaustive search for singular points over F_l and F_{l^2}? -> use Groebner over GF(l) instead.
import sympy as sp
X,Y,Z = sp.symbols('X Y Z')
def quartic(p,N,j):
    return sp.expand((X*Z-Y**2)**2 - p**(2*N)*(Y*Z - p**(6*j)*X**2)*(X**2+Z**2))
def singular_over(Fq, l):
    # affine charts X=1, Y=1, Z=1: Groebner basis of (F, F_X, F_Y, F_Z) mod l
    res=[]
    for chart in (X,Y,Z):
        G = [sp.Poly(sp.diff(Fq,v).subs(chart,1), *[w for w in (X,Y,Z) if w!=chart], modulus=l) for v in (X,Y,Z)]
        G.append(sp.Poly(Fq.subs(chart,1), *[w for w in (X,Y,Z) if w!=chart], modulus=l))
        gb = sp.groebner([g.as_expr() for g in G], *[w for w in (X,Y,Z) if w!=chart], modulus=l, order='grevlex')
        res.append(list(gb.exprs)==[1])
    return all(res)
for (p,N,j) in [(5,4,1),(5,5,1),(7,4,1),(11,7,2)]:
    Fq = quartic(p,N,j)
    oks=[l for l in (101,103,107,109,113,127) if singular_over(Fq,l)]
    print((p,N,j), "smooth mod", oks)
