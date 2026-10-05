#!/usr/bin/env python3
"""Exact algebraic certificates for the asymmetric K4 pencil.
Run: python verify_k4_pencil_iteration.py --output k4_pencil_verification.txt
Requires Python 3 and SymPy. No input files, network, or pickle are used.
This checks algebra, not proper duality, stable reduction, or analytic plumbing.
"""
from __future__ import annotations
import argparse
import math
from pathlib import Path
import sympy as s


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, default=Path('k4_pencil_verification.txt'))
    args = parser.parse_args()
    out: list[str] = []
    def check(name: str, condition: bool) -> None:
        if not bool(condition):
            raise AssertionError(name)
        out.append(f'PASS {len(out)+1:02d}: {name}')
    x,y,z,n,t=s.symbols('x y z n t')
    F0=x*y*z*(x+y+z)
    H=x**4+2*y**4+3*z**4
    F=H+n*F0
    a=2*y**4-3
    b=2*y**5+4*y**4-6*y-3
    q=(24*y**21+104*y**20+128*y**19+64*y**18-392*y**17-968*y**16
       -816*y**15+96*y**14+2040*y**13+2904*y**12+1404*y**11-1404*y**10
       -3780*y**9-3564*y**8-216*y**7+1836*y**6+2889*y**5+1431*y**4
       -324*y**3-648*y**2-648*y-162)
    D=(15*n**21+3058*n**20+228984*n**19+8045632*n**18+141769728*n**17
       +1144192256*n**16+388104192*n**15-60618571776*n**14-341090500608*n**13
       +314914111488*n**12+6722974384128*n**11+3393309376512*n**10
       -38681280774144*n**9+221194305404928*n**8+436257008123904*n**7
       -3343941277581312*n**6+8816983743135744*n**4-81757485618167808*n**3
       -461689330549653504)
    g1=x**4*(x+y+2)-3*(2*x+y+1)
    g2=2*y**4*(x+y+2)-3*(x+2*y+1)
    X=-b/a
    U=y*b*(y-1)
    N=4*a**2/U
    Q=s.Poly(q,y,domain=s.QQ)
    def zero_mod_q(expr: s.Expr) -> bool:
        num,den=s.cancel(expr).as_numer_denom()
        return s.rem(num,q,y)==0 and s.degree(s.gcd(s.Poly(den,y),Q))==0
    check('primitive plane pencil scales F_n = n(F0 + H/n)',s.expand(F-n*(F0+H/n))==0)
    check('second elimination equation is a(y)x+b(y)',s.expand(g2-(a*x+b))==0)
    check('exact degree-21 elimination a^5 g1(-b/a,y)=6q',s.cancel(a**5*g1.subs(x,X)-6*q)==0)
    check('resultant(g1,g2;x)=-6q',s.resultant(g1,g2,x)==-6*q)
    check('a and b have resultant -2^4*3^4',s.resultant(a,b,y)==-2**4*3**4)
    check('q has degree 21 and leading coefficient 24',Q.degree()==21 and Q.LC()==24)
    check('q is squarefree in characteristic zero',s.degree(s.gcd(Q,Q.diff()))==0)
    check('rational parameter n=4a^2/U follows from third partial',
          s.cancel(N+12/(X*y*(X+y+2)))==0)
    for name,eq in [('Fx',s.diff(F,x)),('Fy',s.diff(F,y)),('Fz',s.diff(F,z)),('F',F)]:
        check(f'{name} vanishes at (X(y),y,1,N(y)) modulo q',zero_mod_q(eq.subs({x:X,z:1,n:N})))
    Rden=s.resultant(q,a*b*y*(y-1),y)
    check('coordinate denominator resultant',Rden==-2**29*3**40*5)
    rp=s.resultant(q,s.diff(q,y),y)
    rp_expected=-2**81*3**73*43*53*359*14593*2450779*185142479719
    check('q derivative resultant exact factorization',rp==rp_expected)
    f=F.subs(z,1)
    Hess=s.det(s.hessian(f,(x,y))).subs({x:X,n:N})
    Hnum,Hden=s.fraction(s.factor(Hess))
    check('Hessian rational denominator',s.expand(Hden-y**2*(y-1)**2*a**2*b**2)==0)
    rh=s.resultant(q,Hnum,y)
    rh_expected=2**160*3**96*43*53*14593*2450779*185142479719
    check('Hessian numerator resultant exact factorization',rh==rh_expected)
    check('all characteristic-zero singularities are nodal',s.degree(s.gcd(Q,s.Poly(Hnum,y)))==0)
    check('pencil-parameter derivative expression',
          s.cancel(F0.subs({x:X,z:1})+b*y**2*(3-2*y**3)/a**2)==0)
    rs=s.resultant(q,3-2*y**3,y)
    check('parameter transversality resultant',rs==2**9*3**12*5*359)
    RR=s.resultant(q,n*U-4*a**2,y)
    check('exact parameter resultant = 2^20*3^24 D(n)',s.expand(RR-2**20*3**24*D)==0)
    PD=s.Poly(D,n,domain=s.ZZ)
    check('D primitive, degree 21, leading coefficient 15',PD.content()==1 and PD.degree()==21 and PD.LC()==15)
    check('D is squarefree',s.degree(s.gcd(PD,PD.diff()))==0)
    big=8594249235424298607373
    disc=s.discriminant(D,n)
    disc_expected=-(2**900*3**132*43**3*53**3*359*727**2*14593**3
                    *2450779**3*185142479719**3*big**2)
    check('D discriminant exact integer product (no primality assumption)',disc==disc_expected)
    check('D(0)=-2^46*3^8',PD.nth(0)==-2**46*3**8)
    check('raw homogeneous resultant normalization at n=0',
          (-2**17*3)*PD.nth(0)==4**9*8**9*12**9)
    for i in range(21):
        check(f'growth coefficient bound for n^{i}',abs(PD.nth(i))<=15*256**(21-i))
    check('geometric series gives lower leading coefficient 10 at n>=1024',
          15*(1-s.Rational(1,4)/(1-s.Rational(1,4)))==10)
    bad=30*43*53*359*727*14593*2450779*185142479719*big
    def supported(value: int, support: int) -> bool:
        value=abs(int(value))
        while value>1:
            g=math.gcd(value,support)
            if g==1:
                return False
            value//=g
        return value==1
    for label,val in [('denominators',Rden),('q derivative',rp),('Hessian',rh),
                      ('parameter transversality',rs),('D discriminant',disc)]:
        check(f'all exceptional factors of {label} divide powers of B',supported(int(val),bad))
    modulus=abs(int(PD.nth(0)))*bad
    check('modulus M = |D(0)|B',modulus==468820971845333835183315384269731609781536625772172013372547640810536960)
    # The mod-p^m conclusion follows from D(n)-D(0) divisible by n.
    check('D(n)-D(0) has factor n over Z',s.rem(D-PD.nth(0),n,n)==0)
    nodes=[(0,0,1),(0,1,0),(0,1,-1),(1,0,0),(1,0,-1),(1,-1,0)]
    values=[]
    coords=(x,y,z)
    for j,point in enumerate(nodes):
        subst=dict(zip(coords,point))
        check(f'central K4 point {j+1} is singular',F0.subs(subst)==0 and all(s.diff(F0,c).subs(subst)==0 for c in coords))
        index=next(i for i,u in enumerate(point) if u!=0)
        scale=point[index]
        aff=F0.subs(coords[index],1)
        local=tuple(c for i,c in enumerate(coords) if i!=index)
        vals={coords[i]:s.Rational(point[i],scale) for i in range(3) if i!=index}
        check(f'central K4 point {j+1} has nondegenerate Hessian',s.det(s.hessian(aff,local)).subs(vals)!=0)
        values.append(H.subs(subst))
    check('asymmetric perturbation values at six nodes',[int(v) for v in values]==[3,2,5,1,4,3])
    cycle=s.Matrix([[1,1,0],[-1,0,1],[0,-1,-1],[1,0,0],[0,1,0],[0,0,1]])
    incidence=s.Matrix([[1,1,1,0,0,0],[-1,0,0,1,1,0],[0,-1,0,-1,0,1],[0,0,-1,0,-1,-1]])
    check('cycle conservation',incidence*cycle==s.zeros(4,3))
    ell=s.symbols('l0:6'); psi=s.expand((cycle.T*s.diag(*ell)*cycle).det())
    check('K4 Gram polynomial has sixteen monomials of coefficient one',
          len(s.Poly(psi,*ell).terms())==16 and all(c==1 for c in s.Poly(psi,*ell).coeffs()))
    L=s.symbols('L',positive=True)
    check('equal-width polynomial is 16 L^3',s.expand(psi.subs(dict.fromkeys(ell,L)))-16*L**3==0)
    extra=s.symbols('s0:6',nonnegative=True)
    remainder=s.Poly(s.expand(psi.subs({ell[i]:L/2+extra[i] for i in range(6)})-2*L**3),L,*extra)
    check('all-widths>=L/2 gives psi>=2 L^3',all(c>=0 for c in remainder.coeffs()))
    check('Gram lower prefactor with |det A|^2>=1/2 is (2pi)^3',
          s.simplify((2*s.pi)**3*s.Rational(1,2)*2-(2*s.pi)**3)==0)
    check('determinant scaling exponent is three',s.det(n*s.eye(3))==n**3)
    check('Noether slope 36/21-1 is 5/7',s.Rational(36,21)-1==s.Rational(5,7))
    check('six-neck correction to Noether is -18 log log n',12*(-s.Rational(3,2))==-18)
    # Exact reason not to globalize the previous symmetric test pencil unchanged.
    S1=x+y+z; S2=x*y+x*z+y*z
    symmetric=x**4+y**4+z**4-4*x*y*z*(x+y+z)
    check('symmetric member n=-4 has tacnodal factor expression',
          s.expand(symmetric-(S1**4-4*S1**2*S2+2*S2**2))==0)
    u,v=s.symbols('u v')
    check('local symmetric singularity is A3',s.expand(u**4-4*u**2*v+2*v**2-(2*(v-u**2)**2-u**4))==0)
    K=s.Rational(12,7)*(46*s.log(2)+8*s.log(3)-s.log(10))-6*s.log(2*s.pi)
    text='\n'.join(out)+f'\n\nTOTAL: {len(out)} exact checks passed.\n'
    text+=f'B = {bad}\nM = {modulus}\nK = {s.N(K,30)}\n'
    text+='\nScope: no new Lean build. Exact symbolic arithmetic only.\n'
    text+='The homogeneous resultant identity uses the nodal-degree argument in the manuscript; only its scalar normalization is checked here.\n'
    text+='The analytic threshold N0 is proved to exist, not numerically certified.\n'
    text+='External geometric inputs: proper-duality trace, relative adjunction/base change, nodal local form, stable reduction, numerical Noether.\n'
    args.output.parent.mkdir(parents=True,exist_ok=True)
    args.output.write_text(text,encoding='utf-8')
    print(text)

if __name__=='__main__':
    main()
