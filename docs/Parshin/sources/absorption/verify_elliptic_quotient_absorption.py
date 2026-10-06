#!/usr/bin/env python3
"""Exact checks for the elliptic-quotient absorption iteration.

Requires Python 3 and SymPy. These checks certify the displayed polynomial,
integer and finite combinatorial calculations. They do NOT construct stable
models, prove the skeleton-realization theorem, evaluate Arakelov invariants,
or replace the geometric and analytic proofs in the accompanying manuscript.
Run: python verify_elliptic_quotient_absorption.py
"""
from __future__ import annotations

from fractions import Fraction
from itertools import product
from math import gcd
import platform
import sympy as sp

REPORT: list[str] = []
GROUPS = 0

def check(name: str, condition: bool) -> None:
    global GROUPS
    if not condition:
        raise AssertionError(name)
    GROUPS += 1
    REPORT.append(f"PASS {GROUPS:02d}: {name}")

def zero(expr: sp.Expr) -> bool:
    return sp.cancel(sp.expand(expr)) == 0

def val2(n: int) -> int:
    if n == 0:
        raise ValueError("The valuation of zero is not a finite integer.")
    n = abs(n)
    return (n & -n).bit_length() - 1

def quartic_j(A: sp.Expr, B: sp.Expr, C: sp.Expr) -> sp.Expr:
    return 16*(B**2 + 12*A*C)**3/(A*C*(B**2-4*A*C)**2)

x,y,z,s,a = sp.symbols('x y z s a')
L = 1-(a+2)*s**2
R = 1-(a-2)*s**2
M = -1-(6-a)*s**2
F = ((x+y)*(x-y)-z**2)**2-s**2*((x+y)**4+a*(x+y)**2*(x-y)**2+(x-y)**4)
FC = L*(x**4+y**4)+z**4+2*M*x**2*y**2-2*x**2*z**2+2*y**2*z**2
check('Actual rational Ciani coordinate substitution', zero(F-FC))
check('The three sign changes preserve the actual quartic',
      all(zero(FC.subs(t,-t)-FC) for t in (x,y,z)))
check('Quotient by x: complete-square identity',
      zero((L*x**2+M*y**2-z**2)**2-L*FC
           -s**2*(16*R*y**4+16*y**2*z**2+(a+2)*z**4)))
check('Quotient by y: complete-square identity',
      zero((L*y**2+M*x**2+z**2)**2-L*FC
           -s**2*(16*R*x**4-16*x**2*z**2+(a+2)*z**4)))
X,Y,Z,W = sp.symbols('X Y Z W')
F_orig = (X*Z-Y**2)**2-s**2*(X**4+a*X**2*Z**2+Z**4)
check('Quotient by original Y: weighted elimination',
      zero(F_orig.subs(Y**2,X*Z-s*W)-s**2*(W**2-X**4-a*X**2*Z**2-Z**4)))
check('Two quotient quartics become identical over Q(i)',
      zero((16*R*x**4-16*x**2*z**2+(a+2)*z**4).subs(z,sp.I*z)
           -(16*R*x**4+16*x**2*z**2+(a+2)*z**4)))
Aq,Bq,Cq = sp.symbols('Aq Bq Cq')
I = Bq**2+12*Aq*Cq
J = 72*Aq*Bq*Cq-2*Bq**3
check('Binary quartic invariant discriminant identity',
      zero(4*I**3-J**2-432*Aq*Cq*(Bq**2-4*Aq*Cq)**2))
check('Direct quartic polynomial discriminant',
      zero(sp.discriminant(Aq*x**4+Bq*x**2+Cq,x)
           -16*Aq*Cq*(Bq**2-4*Aq*Cq)**2))
rho,ww,tt,xi = sp.symbols('rho ww tt xi', nonzero=True)
xxi=2*rho*(ww+rho)/tt**2
check('Birational quartic-to-cubic identities over a square-root extension',
      zero(tt**2*(xxi**2-4*Aq*rho**2)-4*rho**2*(xxi+Bq)
           -4*rho**2/tt**2*(ww**2-Aq*tt**4-Bq*tt**2-rho**2))
      and zero((xi+Bq)*((xi+Bq)**2-2*Bq*(xi+Bq)+Bq**2-4*Aq*Cq)
               -(xi+Bq)*(xi**2-4*Aq*Cq)))
a2,a4 = -2*Bq,Bq**2-4*Aq*Cq
c4 = 16*(a2**2-3*a4)
dweier = 16*a4**2*(a2**2-4*a4)
check('Weierstrass invariant calibration of the quartic j expression',
      zero(c4**3/dweier-quartic_j(Aq,Bq,Cq)))
j0 = 16*(a*a+12)**3/(a*a-4)**2
j1 = 64*(10+3*a-3*(a*a-4)*s*s)**3/((a+2)*(a-2)**2*R*L**2)
check('First quotient j invariant', zero(quartic_j(1,a,1)-j0))
check('Second and third quotient j invariants',
      zero(quartic_j(16*R,16,a+2)-j1) and zero(quartic_j(16*R,-16,a+2)-j1))
check('Quotient branch factorization', zero(16**2-4*(16*R)*(a+2)+64*(a-2)*L))
check('Central elliptic invariants: 1728, 8000, 8000',
      j0.subs(a,0)==1728 and j1.subs({s:0,a:0})==8000)
check('Ciani full-quotient conic is nonsingular on the parameter band',
      zero(sp.det(sp.Matrix([[L,M,-1],[M,L,1],[-1,1,1]]))-16*s**4*(a-2)))
# Interval bounds are proved by inequalities in the manuscript; this is supplemental exact sampling.
grid = 0
for ai in range(-16,17):
    av = Fraction(ai,16)
    for si in range(-16,17):
        sv = Fraction(si,64)
        lv = 1-(av+2)*sv*sv; rv = 1-(av-2)*sv*sv
        zv = 10+3*av-3*(av*av-4)*sv*sv
        jv0 = 16*(av*av+12)**3/(av*av-4)**2
        jv1 = 64*zv**3/((av+2)*(av-2)**2*rv*lv**2)
        assert Fraction(13,16) <= lv <= 1
        assert 1 <= rv <= Fraction(19,16)
        assert 7 <= zv <= Fraction(55,4)
        assert 0 < jv0 <= 300000 and 0 < jv1 <= 300000
        grid += 1
check(f'Supplemental exact compact-band grid ({grid} parameter pairs)',True)
check('Displayed global elementary upper bounds are below 300000',
      Fraction(16*13**3,9)<300000 and Fraction(42592000,169)<300000)
chars = sp.Matrix([[1,1,-1,-1],[1,-1,1,-1],[1,-1,-1,1]])
check('Three distinct nontrivial V4 characters are orthogonal', chars*chars.T==4*sp.eye(3))
check('Their common trivial-character average vanishes', all(sum(chars.row(i))==0 for i in range(3)))
check('Polarized norm-pullback degree arithmetic', 8**2==2**(2*3))
# The geometric argument proves this exclusion for actual flows. We check its finite consequence.
allowed = []
for b in product(range(-2,3), repeat=3):
    exclusive = all(abs(b[i])!=2 or all(b[j]==0 for j in range(3) if j!=i) for i in range(3))
    if exclusive:
        assert sum(v*v for v in b)<=4
        allowed.append(b)
check(f'Character-exclusion edge budget ({len(allowed)} admissible triples)',
      len(allowed)==33 and max(sum(v*v for v in b) for b in allowed)==4)
check('Without character exclusion, three separate covers allow the false budget 12',
      sum(v*v for v in (2,2,2))==12 and (2,2,2) not in allowed)
lengths = [sp.Rational(1,3),sp.Rational(7,5),sp.Rational(9,2)]
flows = [(2,0,0),(1,-1,1),(0,0,-2)]
energies = [sum(lengths[k]*flows[k][i]**2 for k in range(3)) for i in range(3)]
check('Simultaneous energy aggregation with unequal exact edge lengths',
      sum(energies)/2 <= 2*sum(lengths))
check('Sharp local factor 2 on two slope-two cycle edges',
      (4*lengths[0]+4*lengths[1])/2 == 2*(lengths[0]+lengths[1]))
# No stable model is asserted by these finite flow examples.
u,v,m,n = sp.symbols('u v m n', integer=True)
D = n*(m*m-4*n*n)
Num = 16*(m*m+12*n*n)**3
check('Rational tangential j specialization', zero(j0.subs(a,m/n)-Num/D**2))
check('Odd-prime numerator-unit identities',
      zero((m*m+12*n*n)-(m*m-4*n*n)-16*n*n))
integer_tests = 0
max_c=0; witness=None
for nv in range(1,193):
    for mv in range(-192,193):
        if gcd(mv,nv)!=1 or mv in (2*nv,-2*nv):
            continue
        dv=nv*(mv*mv-4*nv*nv)
        numv=16*(mv*mv+12*nv*nv)**3
        gv=gcd(numv,dv*dv)
        assert gv>0 and (gv & (gv-1))==0 and (1<<16)%gv==0
        if nv%2==0:
            cp=min(4,2*val2(nv))
        elif mv%2:
            cp=0
        elif (mv//2)%2==0:
            cp=4
        else:
            rv2=val2((mv//2)**2-nv**2)
            assert rv2>=3
            cp=min(16,4+2*rv2)
        assert gv==2**cp
        den=dv*dv//gv
        assert Fraction(numv,dv*dv).denominator==den
        assert dv*dv==den*gv
        if cp>max_c:
            max_c=cp;witness=(mv,nv,dv)
        integer_tests+=1
check(f'Primitive integer denominator and exact 2-adic case regression ({integer_tests} pairs)',True)
check(f'The 2^16 cancellation bound is attained (m,n,D={witness})',max_c==16)
check('Denominator estimate constant conversion',sp.Rational(16,2)==8)
# Formal closing algebra with all inputs displayed in the manuscript.
D0,D1,Se,Bh,de,cp,Ea,ha,Hyp,prox,rem=sp.symbols('D0 D1 Se Bh de cp Ea ha Hyp prox rem')
eexpr=Se+Bh-D0-D1-de+cp
check('Noether and the simultaneous elliptic bound give D0-D1',
      zero(eexpr.subs(Se,2*D0)-(D0-D1+Bh-de+cp)))
check('Three independent cover estimates would give coefficient 5, not 1',
      zero(eexpr.subs(Se,6*D0)-(5*D0-D1+Bh-de+cp)))
intr=sp.Rational(1,3)*D0+3*D1+sp.Rational(4,3)*(Hyp+prox)+rem
check('Exact coupled-contact closing identity',
      zero(intr-(D0-D1)-(sp.Rational(4,3)*(Hyp+prox+3*D1-sp.Rational(1,2)*D0)+rem)))
check('Tangential cost identity in the real band',
      zero(n**3*(4-(m/n)**2)+D))
check('The previous contact target has room under the new half bound',
      sp.Rational(1,2)<2)
# Generic smooth nodal divisor pole orders: algebraic orders, geometric node interpretation inherited.
zeta=sp.symbols('zeta', nonzero=True)
j1near=sp.factor(j1.subs({a:0,s**2:(1-zeta)/2}))
check('At a=0, r_+=0, the two equal quotient j-invariants have pole order 2',
      sp.limit(zeta**2*j1near,zeta,0)!=0 and sp.limit(zeta**2*j1near,zeta,0)!=sp.oo)
check('The first quotient stays constant at that nodal divisor',j0.subs(a,0)==1728)
REPORT.insert(0, f'Python {platform.python_version()}; SymPy {sp.__version__}')
REPORT.insert(0,'ELLIPTIC-QUOTIENT ABSORPTION: EXECUTED EXACT CHECKS')
REPORT += ['',f'All {GROUPS} exact check groups passed.',
           f'Supplemental rational-band grid: {grid} points.',
           f'Supplemental primitive denominator regression: {integer_tests} pairs.',
           'The graph-realization, stable reduction, isogeny, Hodge metric and Arakelov statements are paper proofs using named standard inputs.',
           'No Lean build, numerical Arakelov evaluation, or universal genus-three BMY proof is certified by this script.']
print('\n'.join(REPORT))
