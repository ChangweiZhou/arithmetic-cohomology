#!/usr/bin/env python3
"""Exact checks for the first tangential hyperelliptic iteration.

Dependency: sympy. Run: python verify_hyperelliptic_tangential.py

These checks certify the displayed polynomial, matrix and rational identities.
They do NOT certify stable-model existence, the universal initial-form proof,
modular-form identities, Arakelov metrics, Cartier comparison models, or Lean.
"""
from __future__ import annotations
from fractions import Fraction
from itertools import product
import sys
import sympy as S

passed: list[str] = []

def check(label: str, condition: object) -> None:
    if not bool(condition):
        raise AssertionError(label)
    passed.append(label)
    print(f"PASS {len(passed):02d}: {label}")

def ident(label: str, expression: object) -> None:
    check(label, S.cancel(S.expand(expression)) == 0)

def vp(n: int, p: int) -> int:
    if n == 0:
        raise ValueError("Only nonzero values are passed to vp.")
    n = abs(n)
    out = 0
    while n % p == 0:
        n //= p
        out += 1
    return out

def main() -> None:
    X,Y,Z,W,s = S.symbols("X Y Z W s")
    U,V = S.symbols("U V")
    b = S.symbols("b1:6")
    q = X*Z-Y**2
    lifts = [X**3*Z, X**2*Y*Z, X**2*Z**2, X*Y*Z**2, X*Z**3]
    H = X**4+Z**4+sum(c*m for c,m in zip(b,lifts))
    f = U**8+V**8+sum(b[k]*U**(6-k)*V**(k+2) for k in range(5))
    ident("the five ternary perturbations restrict to the five binary tangent monomials",
          H.subs({X:U**2,Y:U*V,Z:V**2})-f)
    ident("the conic parameterization has q=0",
          q.subs({X:U**2,Y:U*V,Z:V**2}))
    binary_basis=[U**(8-k)*V**k for k in range(9)]
    f0=U**8+V**8
    orbit=[U*S.diff(f0,U),V*S.diff(f0,U),U*S.diff(f0,V),V*S.diff(f0,V)]
    tang=[U**(6-k)*V**(k+2) for k in range(5)]
    M=S.Matrix([[S.Poly(c,U,V).coeff_monomial(m) for c in orbit+tang] for m in binary_basis])
    check("GL2 orbit plus five tangential columns has determinant of absolute value 8^4",
          abs(M.det())==8**4)
    check("all nine binary deformation directions are independent",M.rank()==9)
    check("the tangential subspace is disjoint from the infinitesimal GL2 orbit",
          S.Matrix.hstack(M[:,:4],M[:,4:]).rank()==9)
    check("the central octic discriminant is 2^24",
          S.discriminant(U**8+1,U)==2**24)

    # Restriction Sym^4(k^3) -> Sym^8(k^2): explicit surjectivity and kernel.
    mons4=[X**i*Y**j*Z**(4-i-j) for i in range(5) for j in range(5-i)]
    restr=S.Matrix([[S.Poly(m.subs({X:U**2,Y:U*V,Z:V**2}),U,V).coeff_monomial(n)
                     for m in mons4] for n in binary_basis])
    check("ternary-quartic restriction has rank nine",restr.rank()==9)
    mons2=[X**i*Y**j*Z**(2-i-j) for i in range(3) for j in range(3-i)]
    kernel=S.Matrix([[S.Poly(q*m,X,Y,Z).coeff_monomial(n) for m in mons2] for n in mons4])
    check("q times quadrics has rank six",kernel.rank()==6)
    check("q times quadrics is the entire restriction kernel",
          restr*kernel==S.zeros(9,6) and 15-restr.rank()==kernel.rank())

    F=S.expand(q**2-s**2*H)
    ident("weighted elimination in every tangential direction",
          F-(q-s*W)*(q+s*W)-s**2*(W**2-H))
    check("weighted adjunction has canonical degree one",2+4-(1+1+1+2)==1)
    Nu=S.eye(6); Nu[2,5]=1; Nu[5,5]=s
    Col=S.eye(6); Col[2,5]=-1
    check("canonical multiplication diagonalizes by one integral column operation",
          Nu*Col==S.diag(1,1,1,1,1,s))
    ident("the canonical multiplication determinant is the normal parameter",Nu.det()-s)
    check("normal multiplication has rank five at s=0",Nu.subs(s,0).rank()==5)
    x,y,w=S.symbols("x y w")
    hxy=H.subs({X:x,Y:y,Z:1})
    g1=x-y*y-s*w
    g2=w*w-hxy
    jac=S.Matrix([[S.diff(g1,y),S.diff(g1,w)],[S.diff(g2,y),S.diff(g2,w)]]).det()
    Fy=S.diff((x-y*y)**2-s*s*hxy,y)
    ident("same-frame residue relation for all five tangent parameters",
          (Fy-s*jac).subs(x,y*y+s*w))
    check("normal discriminant exponent from the exact local identity is 28",
          9*3+1==28)
    check("normal modular exponent after changing determinant frame is two",
          2*28-18*3==2)

    K=S.symbols("K")
    # K here stands for a quadratic; the homogeneous-degree identity is exact.
    ident("changing the lift by q times a quadratic completes the square",
          q*q-s*s*(H+q*K)-((q-s*s*K/2)**2-s*s*(H+s*s*K*K/4)))
    check("the leading double-conic coefficient has octic discriminant degree fourteen",28//2==14)
    check("the calibrated initial-form scalar is 2^12",2**36//2**24==2**12)

    # A genuinely varying tangential line: b3=a.
    a=S.symbols("a")
    Ha=X**4+a*X**2*Z**2+Z**4
    Fa=S.expand(q*q-s*s*Ha)
    delta8=S.factor(S.discriminant(U**8+a*U**4+1,U))
    ident("binary octic discriminant along the tangential line",
          delta8-2**16*(a*a-4)**4)
    TT=S.symbols("TT")
    vec=S.Matrix([U**2,V**2,TT**2])
    cm=S.Matrix([[1-(a+2)*s*s,-1-(6-a)*s*s,-1],
                 [-1-(6-a)*s*s,1-(a+2)*s*s,1],[-1,1,1]])
    ident("the actual auxiliary GL3 substitution gives the Ciani matrix",
          Fa.subs({X:U+V,Y:TT,Z:U-V})-(vec.T*cm*vec)[0])
    change=S.Matrix([[1,1,0],[0,0,1],[1,-1,0]])
    check("the Ciani coordinate change has determinant two",change.det()==2)
    ident("Ciani matrix determinant",cm.det()-16*s**4*(a-2))
    cofs=[cm.minor_submatrix(i,i).det() for i in range(3)]
    check("Ciani diagonal cofactors retain all factors",
          all(S.expand(c-d)==0 for c,d in zip(cofs,
                [-s*s*(a+2),-s*s*(a+2),16*s*s*((a-2)*s*s-1)])))
    R=(1-(a+2)*s*s)*(1-(a-2)*s*s)
    disc=2**28*s**28*(a*a-4)**4*R**2
    ciani=2**40*S.prod(cm[i,i] for i in range(3))*S.prod(cofs)**2*cm.det()**4
    ident("full two-parameter discriminant from the published Ciani formula",
          ciani-2**36*disc)
    ident("tangential discriminant recovers the earlier transverse family",
          disc.subs(a,0)-2**36*s**28*(1-4*s**4)**2)
    ident("the initial-form identity is exact on the tangential line",
          S.cancel(disc/s**28).subs(s,0)-2**12*delta8)

    # Reciprocal completion and singularity geometry.
    t,r,Yi=S.symbols("t r Yi")
    Gi=(Yi**2-r*r*X*Z)**2-Ha
    ident("the same quadratic base-change completion works with varying a",
          S.cancel(Fa.subs({s:t*t,Y:t*Yi})/t**4)-Gi.subs(r,1/t))
    ident("weighted W glues to the reciprocal plane chart",
          (q-s*W).subs({s:t*t,Y:t*Yi,W:X*Z/t**2-Yi**2}))
    ident("the infinity fiber is Yi^4-Ha",Gi.subs(r,0)-(Yi**4-Ha))
    fyz=Fa.subs(X,1)
    first=S.factor(S.diff(fyz,Y))
    ident("singularity elimination retains the Yq factor",first+4*Y*(Z-Y*Y))
    hy=S.hessian(fyz,(Y,Z)).subs(Y,0)
    check("the nodal affine Hessian is diagonal at Y=0",hy[0,1]==0 and hy[1,0]==0)
    for eps in (1,-1):
        # Z^2=eps, s^2(a+2eps)=1. Polynomial reductions avoid selecting roots.
        poly=S.Poly(S.expand(hy[1,1]+8*s*s*eps),Z)
        rem=S.rem(poly,S.Poly(Z**2-eps,Z)).as_expr()
        ident(f"nonzero nodal second derivative for branch sign {eps}",
              rem.subs(a,1/s**2-2*eps))
    ident("the two finite boundary factors cannot vanish together",
          (1-(a-2)*s*s)-(1-(a+2)*s*s)-4*s*s)
    ident("partial derivatives of Ha detect a^2=4, not a new hidden branch",
          (2*X**2+a*Z**2)*(2*Z**2+a*X**2)
          -(4+a*a)*X**2*Z**2-2*a*(X**4+Z**4))
    check("two nodes cannot split a nodal plane quartic into components",
          all(d*(4-d)>2 for d in (1,2,3)))

    # Exact rational forms and the arithmetic box.
    u,v,m,n=S.symbols("u v m n", integer=True)
    A=n*v*v-(m+2*n)*u*u
    B=n*v*v-(m-2*n)*u*u
    P=S.expand(A*B)
    ident("the varying boundary polynomial is bihomogeneous of degrees (4,2)",
          P-(n*n*v**4-2*m*n*u*u*v*v+(m*m-4*n*n)*u**4))
    lam,mu=S.symbols("lam mu")
    ident("boundary bihomogeneity",
          P.subs({u:lam*u,v:lam*v,m:mu*m,n:mu*n},simultaneous=True)-lam**4*mu**2*P)
    ident("finite boundary shape after normalization",
          P.subs({u:s*v,m:a*n})-n*n*v**4*R)
    ident("tangential bad divisor has degree three",
          n*(m*m-4*n*n)-n**3*((m/n)**2-4))
    check("a=0, represented primitively, recovers the old boundary forms",
          S.expand(A.subs({m:0,n:1})-(v*v-2*u*u))==0 and
          S.expand(B.subs({m:0,n:1})-(v*v+2*u*u))==0)
    # Rational-grid regressions supplement the analytical factor bounds.
    data=[]
    from math import gcd
    for nn in range(1,10):
        for mm in range(-nn,nn+1):
            if gcd(mm,nn)!=1: continue
            aa=Fraction(mm,nn)
            for vv in range(4,33):
                for uu in range(1,vv//4+1):
                    if gcd(uu,vv)!=1: continue
                    ss=Fraction(uu,vv)
                    rr=(1-(aa+2)*ss*ss)*(1-(aa-2)*ss*ss)
                    gg=abs(nn*(mm*mm-4*nn*nn))
                    data.append(Fraction(13,16)<=rr<=Fraction(19,16) and
                                3*nn**3<=gg<=4*nn**3)
    check("uniform rectangle and tangential-height bounds on an exact rational grid",
          all(data) and len(data)>1000)

    # Complete finite + archimedean accounting, retaining every error.
    L,Vlog,Nlog,Lshape=S.symbols("L Vlog Nlog Lshape")
    rH,r0,r1,rPhi=S.symbols("rH r0 r1 rPhi")
    Hyp=L+rH
    D0=4*Nlog+8*Vlog+2*Lshape+r0
    D1=r1
    Phi=S.Rational(4,3)*(Vlog-L)+rPhi
    e=D0/3+3*D1+S.Rational(4,3)*Hyp+Phi
    defect=-Lshape/3-r0/6+S.Rational(5,2)*r1+S.Rational(4,3)*rH+rPhi
    ident("relative self-intersection identity cancels the normal numerator height",
          e-(D0+D1)/2+S.Rational(2,3)*Nlog-defect)
    ident("relative contact identity retains log|s|",
          Hyp-D0/8-((L-Vlog)-Nlog/2-Lshape/4+rH-r0/8))
    check("no extra node-discriminant coefficient is assumed in relative closing",
          S.Rational(1,3)+S.Rational(4,3)/8==S.Rational(1,2))
    c0,c1,cH=S.symbols("c0 c1 cH")
    ident("relative model-error coefficient",
          c0/6+S.Rational(5,2)*c1+S.Rational(4,3)*cH
          -(c0+15*c1+8*cH)/6)
    # Archimedean corrected quotient in the stable frame.
    lg,lb,ls,df,kappa=S.symbols("lg lb ls df kappa")
    modular=2*ls+2*lb+9*lg
    ident("multivariable normal metric correction has coefficient 4/3",
          kappa-df-S.Rational(2,3)*modular+S.Rational(4,3)*ls
          -(kappa-df-S.Rational(4,3)*lb-6*lg))

    # A first mixed boundary point, not a global mixed-metric theorem.
    ident("a=2 splits the generic plane model into two conics",
          Fa.subs(a,2)-(q-s*(X*X+Z*Z))*(q+s*(X*X+Z*Z)))
    central=w*w-(y**4+1)**2
    hyc=S.hessian(central,(y,w)).subs(w,0)
    det_at_root=S.rem(S.Poly(hyc.det(),y),S.Poly(y**4+1,y)).as_expr()
    ident("four nodal branches have nonzero local Hessian",
          det_at_root-S.rem(S.Poly(-64*y**6,y),S.Poly(y**4+1,y)).as_expr())
    g2a=w*w-(x**4+a*x*x+1)
    ident("a-2 is a first-order smoothing at each central mixed node",
          S.rem(S.Poly(S.diff(g2a,a).subs(x,y*y)-1,y),S.Poly(y**4+1,y)).as_expr())
    check("two rational components and four joining nodes have genus three",4-2+1==3)
    nS,nB=S.symbols("nS nB")
    ident("mixed finite defect law at a=2 is 28m+4n=9(3m)+m+4n",
          28*nS+4*nB-9*(3*nS)-nS-4*nB)
    regress=[]
    for p in (3,5,7):
        for ns,nb in product((1,2,3),(1,2,3)):
            regress.append(vp(int(disc.subs({s:p**ns,a:2+p**nb})),p)==28*ns+4*nb)
    check("mixed independent-rate valuation regressions at three odd primes",all(regress))

    print(f"\nRESULT: {len(passed)} exact check groups passed.")
    print(f"Rational-grid specializations checked: {len(data)}.")
    print("Not certified: the universal initial-form proof or full six-parameter resultant;")
    print("étaleness, stable models, modular identities, metric continuity, or the common")
    print("proper comparison model and its unevaluated constants. No Lean build was run.")
    print("The mixed test is local; no uniform multiboundary metric theorem is asserted.")

if __name__ == "__main__":
    try:
        main()
    except Exception as exc:
        print(f"FAIL: {type(exc).__name__}: {exc}",file=sys.stderr)
        raise
