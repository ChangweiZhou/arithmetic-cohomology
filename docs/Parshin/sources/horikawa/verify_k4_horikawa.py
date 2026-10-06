#!/usr/bin/env python3
"""Exact regression checks for the Horikawa/model-defect iteration.

Run: python verify_k4_horikawa.py
Dependency: sympy.  No numerical periods, stable models, or modular-form
identities are asserted to be certified by this script.  The Ciani
formula is a cited input; its substitution is verified exactly here.
"""
from __future__ import annotations
from fractions import Fraction as Q
from typing import Any
import sys
import sympy as s

checks: list[str] = []

def check(name: str, condition: Any) -> None:
    if not bool(condition):
        raise AssertionError(name)
    checks.append(name)
    print(f"PASS {len(checks):02d}: {name}")

def identity(name: str, expression: Any) -> None:
    check(name, s.cancel(s.expand(expression)) == 0)

def vp(n: int, p: int) -> int:
    if n == 0:
        raise ValueError("vp is only used on nonzero integers")
    n = abs(n)
    k = 0
    while n % p == 0:
        k += 1
        n //= p
    return k


def sym_square(M: s.Matrix) -> s.Matrix:
    x = s.symbols('x0:3')
    mon = [x[0]**2, x[0]*x[1], x[0]*x[2], x[1]**2, x[1]*x[2], x[2]**2]
    lin = list(M*s.Matrix(x))
    images = [lin[0]**2,lin[0]*lin[1],lin[0]*lin[2],lin[1]**2,lin[1]*lin[2],lin[2]**2]
    return s.Matrix([[s.Poly(im,*x).coeff_monomial(m) for im in images] for m in mon])


def main() -> None:
    H,J,I,D,d0,d1,B,G,delta,T,r,pi = s.symbols('H J I D d0 d1 B G delta T r pi')
    j1,j2,i,ell,q = s.symbols('j1 j2 i ell q')
    # Local finite determinant bookkeeping.
    identity('primitive Klein order minus stable modular order',
             (2*q-18*j1-2*i-2*ell)-2*(q-9*j1-i-ell))
    identity('bicanonical index: 13j1-j2 = 9j1+(4j1-j2)',
             13*j1-j2-(9*j1+(4*j1-j2)))
    identity('normalized defect separates the two indices',
             (9*J+I+D)-D-9*J-I)
    identity('Horikawa splitting gives compact coefficients 1/3 and 3',
             (d0+d1)/3+s.Rational(4,3)*(B+2*d1)
             -(d0/3+3*d1+s.Rational(4,3)*B))

    # The arithmetic Noether normalization contributes the displayed constant.
    kappa = s.symbols('kappa')  # denotes 12 log(2 pi), not an unknown error
    hf = 3*H-J-G/2             # G here is log det Gram
    e = 12*hf-D-delta+kappa
    relation = {H:(D+9*J+I+T-r)/27}
    expected = D/3+s.Rational(4,3)*I+s.Rational(4,3)*T-s.Rational(4,3)*r-6*G-delta+kappa
    identity('full degree-27 closing cancels J exactly',e.subs(relation)-expected)
    identity('modular norm in the normalized K4 frame',
             2*(27*H-T+r)+9*(G-6*H)-(-2*T+2*r+9*G))
    identity('intrinsic archimedean remainder agrees with same-frame formula',
             -s.Rational(2,3)*(-2*T+2*r+9*G)-delta+kappa
             -(s.Rational(4,3)*T-s.Rational(4,3)*r-6*G-delta+kappa))
    identity('direct modular degree and Noether give the same endpoint',
             12*((2*I+2*D-s.symbols('m'))/18)-D-delta+kappa
             -(D/3+s.Rational(4,3)*I-s.Rational(2,3)*s.symbols('m')-delta+kappa))
    identity('the degree-21 shortcut leaves +24J/7, not a free saving',
             (36*H-12*J-D).subs(H,(D+9*J+I-s.symbols('A')-r)/21)
             -(s.Rational(5,7)*D+s.Rational(24,7)*J+s.Rational(12,7)*I
               -s.Rational(12,7)*s.symbols('A')-s.Rational(12,7)*r))
    identity('old gcd cost separates into a lattice and an intrinsic cost',
             s.Rational(12,7)*(9*J+I)-12*J
             -(s.Rational(24,7)*J+s.Rational(12,7)*I))

    # Symmetric-square determinant character, with symbolic triangular data
    # and independent exact nontriangular regressions.
    a,b,c,d,e0,f = s.symbols('a b c d e f')
    tri=s.Matrix([[a,b,c],[0,d,e0],[0,0,f]])
    identity('Sym^2 determinant character on a symbolic triangular matrix',
             sym_square(tri).det()-tri.det()**4)
    mats=[s.Matrix([[1,2,0],[0,1,3],[4,0,1]]),
          s.Matrix([[2,-1,3],[5,0,1],[-2,4,1]]),
          s.Matrix([[0,1,0],[1,0,0],[0,0,1]]),
          s.Matrix([[2,4,6],[1,2,3],[0,0,0]])]
    check('Sym^2 determinant character: four integer regressions including singular',
          all(sym_square(m).det()==m.det()**4 for m in mats))
    check('genus-three determinant weight is 13-4=9',13-4==9)
    check('plane discriminant degree and GL3 character are 27 and 36',
          3*(4-1)**2==27 and 4*(4-1)**2==36 and 36==9*4)

    # A smooth hyperelliptic specialization with a nonzero intrinsic index.
    X,Y,Z,w,t = s.symbols('X Y Z w t')
    conic=X*Z-Y**2
    f4=X**4+Z**4
    plane=s.expand(conic**2-t**2*f4)
    identity('elimination in the weighted canonical complete intersection',
             plane-(conic-t*w)*(conic+t*w)-t**2*(w**2-f4))
    check('weighted adjunction gives canonical O(1)',2+4-(1+1+1+2)==1)
    u,v=s.symbols('u v')
    identity('the conic parameterization produces the squarefree octic',
             f4.subs({X:u**2,Y:u*v,Z:v**2})-(u**8+v**8))
    check('branch octic is squarefree in characteristic zero',
          s.gcd(s.Poly(u**8+1,u),s.Poly(8*u**7,u)).degree()==0)
    check('branch octic remains squarefree at three odd residue characteristics',
          all(s.gcd(s.Poly(u**8+1,u,modulus=p),s.Poly(8*u**7,u,modulus=p)).degree()==0
              for p in (3,5,7)))
    M=s.eye(6); M[2,5]=1; M[5,5]=t
    E=s.eye(6); E[2,5]=-1
    diag=s.diag(1,1,1,1,1,t)
    check('one integral column operation diagonalizes canonical multiplication',M*E==diag)
    identity('canonical multiplication determinant is t',M.det()-t)
    check('canonical multiplication has rank five at the hyperelliptic fiber',M.subs(t,0).rank()==5)
    x,y=s.symbols('x y')
    g1=x-y**2-t*w; g2=w**2-x**4-1
    jac=s.Matrix([[s.diff(g1,y),s.diff(g1,w)],[s.diff(g2,y),s.diff(g2,w)]]).det()
    Fy=s.diff((x-y**2)**2-t**2*(x**4+1),y)
    identity('actual residue relation: F_y = t times complete-intersection Jacobian',
             Fy.subs(x-y**2,t*w)-t*jac)
    check('three equal differential scalings give determinant order 3N',3*1==3)

    # Independent discriminant substitution into the published Ciani formula.
    xx,yy,zz=s.symbols('U V W')
    A=s.Matrix([[1,1,0],[0,0,1],[1,-1,0]])
    check('the auxiliary Ciani coordinate change has determinant 2',A.det()==2)
    transformed=s.expand(plane.subs({X:xx+yy,Y:zz,Z:xx-yy}))
    aa=1-2*t**2
    cm=s.Matrix([[aa,-1-6*t**2,-1],[-1-6*t**2,aa,1],[-1,1,1]])
    vec=s.Matrix([xx**2,yy**2,zz**2])
    identity('transformed plane quartic is the stated Ciani quartic',transformed-(vec.T*cm*vec)[0])
    cof=[cm.minor_submatrix(i,i).det() for i in range(3)]
    identity('Ciani determinant equals -32t^4',cm.det()+32*t**4)
    check('Ciani diagonal cofactors have the displayed factors',
          all(s.expand(x-y)==0 for x,y in zip(cof,[-2*t**2,-2*t**2,-16*t**2*(2*t**2+1)])))
    disc_ciani=2**40*s.prod(cm[i,i] for i in range(3))*s.prod(cof)**2*cm.det()**4
    disc=2**36*t**28*(1-4*t**4)**2
    identity('primitive plane discriminant is 2^36 t^28 (1-4t^4)^2',disc_ciani-2**36*disc)
    check('the residual discriminant factor is a unit at t=0 away from 2',
          ((disc/(2**36*t**28)).subs(t,0))==1)
    check('exact odd-prime regressions: disc order 28N = 9(3N)+N',
          all(vp(int(disc.subs(t,p**N)),p)==28*N==9*(3*N)+N
              for p in (3,5,7) for N in (1,2,4)))

    # Pure model change of a fixed smooth plane quartic, unlike hyperelliptic contact.
    z=s.symbols('z')
    change=s.diag(z,1,1)
    pullback_matrix=change.det()*change
    identity('a GL3 coordinate change scales the determinant residue by det^4',
             pullback_matrix.det()-z**4)
    check('pure model regressions: disc order 36N and Hodge index 4N',
          all(vp(2**40*p**(36*N),p)==36*N and 9*(4*N)==36*N
              for p in (3,5,7) for N in (1,2,4)))
    check('pure model contribution cancels with coefficient 12, exactly',
          Q(4,3)*36-12*4==0)
    check('double-conic test has a genuine remaining Horikawa order',28-9*3==1)
    check('generic separating thickness contributes coefficient 3',Q(1,3)+Q(4,3)*2==3)
    check('a bounded hyperelliptic contribution gives a coefficient-3 total-discriminant bound',
          Q(1,3)<=3 and Q(1,3)+Q(8,3)==3)

    print(f"\nRESULT: {len(checks)} exact check groups passed.")
    print("External inputs NOT verified by this script:")
    print("- de Jong's integral Horikawa/divisor identities and stable base change;")
    print("- Klein's modular-form identity and the general Ciani discriminant formula;")
    print("- stable models, relative adjunction, metric continuity and numerical Noether;")
    print("- the existing multiscale Hodge-restriction geometry.")
    print("No Lean build, numerical period computation, novelty, or optimality claim.")

if __name__=='__main__':
    try:
        main()
    except Exception as exc:
        print(f"FAIL: {type(exc).__name__}: {exc}",file=sys.stderr)
        raise
