#!/usr/bin/env python3
"""Exact symbolic regression for the Parshin Petri--Plucker iteration.

Scope: polynomial identities, ordinary-node Hessians, a local evaluation
matrix, and illustrative maximal-minor functoriality. NOT a verification
of global stable models, arithmetic heights, or a conductor inequality.
"""
from itertools import combinations
from math import gcd
import sympy as sp

X, Y, Z, a, s = sp.symbols('X Y Z a s')
Q = X*Z - Y**2
f = X**4 + Y**4 + Z**4
F = sp.expand((a+1)*Q**2 + a*f)
I = sp.I
rt2 = sp.sqrt(2)
centers = [
    ('A', (I, 0, 1), sp.Integer(1), a-1),
    ('B', (1, 0, 1), -sp.Rational(1, 3), 3*a+1),
    ('C', (0, 1, 0), -sp.Rational(1, 2), 2*a+1),
    ('D', (-1, rt2, 1), -sp.Rational(3, 5), 3*(5*a+3)),
]
print('Four nodal projection centres')
for name, point, critical_a, factor in centers:
    sub = dict(zip((X, Y, Z), point))
    assert sp.simplify(F.subs(sub)-factor) == 0
    assert sp.simplify(factor.subs(a,critical_a)) == 0
    grad = [sp.simplify(sp.diff(F,var).subs(sub).subs(a,critical_a))
            for var in (X,Y,Z)]
    assert grad == [0,0,0], (name,grad)
    if point[2] != 0:
        local = F.subs({Z:1,a:critical_a})
        hessian = sp.hessian(local,(X,Y)).det().subs({X:point[0],Y:point[1]})
    else:
        local = F.subs({Y:1,a:critical_a})
        hessian = sp.hessian(local,(X,Z)).det().subs({X:point[0],Z:point[2]})
    hessian=sp.simplify(hessian)
    assert hessian != 0
    print(name, 'F_a(P)=',sp.factor(factor),'Hessian=',hessian)

linear=[(1,-1),(3,1),(2,1),(5,3)]
resultants=[]
for (m,b),(n,c) in combinations(linear,2):
    resultants.append(abs(m*c-n*b))
assert resultants == [4,3,8,1,4,1]
print('Pairwise linear resultants:',resultants)

x=sp.symbols('x');oct= x**8 + x**4 + 1
assert sp.discriminant(oct,x) == 2**16 * 3**4
assert [int(oct.subs(x,k))%5 for k in range(5)]==[1,3,3,3,3]
print('Binary octic discriminant:',sp.factorint(sp.discriminant(oct,x)))

xs=list(range(5));ws=sp.symbols('w0:5')
# bicanonical basis [Z², YZ, Y², XY, X², W] on the conic chart
rows=[[1,z,z*z,z**3,z**4,ws[i]] for i,z in enumerate(xs)]
rows += [[1,0,0,0,0,-ws[0]]]
Ev2=sp.Matrix(rows)
assert sp.factor(Ev2.det()) == -576*ws[0]
assert gcd(576,5)==1
M=sp.eye(6)
# Sym² basis [Z², YZ, Y², XY, X², XZ]. Relation XZ=Y²+sW.
M[2,5]=1
M[5,5]=s
assert M.det()==s
assert sp.expand((Ev2*M).det()) == -576*s*ws[0]
print('6x6 bicanonical determinant:',Ev2.det())
print('6x6 canonical quadratic composite:',sp.factor((Ev2*M).det()))

Ev1=sp.Matrix([[1,z,z*z] for z in (0,1,-1)])
assert Ev1.det() == 2
u=x/(x*x-1)
assert sp.diff(u,x).subs(x,0)==-1
assert sp.diff(1/u,x).subs(x,1)==2
assert sp.diff(1/u,x).subs(x,-1)==2
print('3x3 canonical evaluation determinant:',Ev1.det())
print('Projection Y/(X-Z) on conic: x/(x²-1), local derivatives -1,2,2')

# Three fixed base values 0, infinity, sqrt(2) for the degree-four
# projection pi_B. These are unramified above 5 and are all defined over
# the same fixed auxiliary number field Q(i,sqrt(2)).
c = sp.symbols('c')
phi = c*x**2-x-c
branch_resultant = sp.factor(sp.resultant(oct,phi,x))
assert sp.expand(branch_resultant-(c**2+1)**2*(3*c**2+1)**2) == 0
assert sp.simplify(branch_resultant.subs(c,sp.sqrt(2)))==441
assert sp.simplify((1+4*c**2).subs(c,sp.sqrt(2)))==9
assert sp.Poly(x**2-1,x,modulus=5).gcd(sp.Poly(oct,x,modulus=5)).degree()==0
assert sp.expand((sp.sqrt(2))**8+(sp.sqrt(2))**4+1)%5 == 1
assert sp.expand((2*sp.sqrt(2))**8+(2*sp.sqrt(2))**4+1)%5 == 1
x5=[0,1,-1,sp.sqrt(2),2*sp.sqrt(2)]
vand5=sp.expand(sp.prod(x5[j]-x5[i] for i in range(5) for j in range(i+1,5)))
assert sp.simplify(vand5-56*sp.sqrt(2))==0
print('pi_B third finite fibre c=sqrt(2): branch resultant=441, conic discriminant=9')
print('Explicit 12-point packet includes bicanonical 6x6 unit minor:', -2*vand5)

# Illustrative row-minor multiplication. General proof is the Cauchy--Binet
# square-matrix identity det(E_I M)=det(E_I)det(M), for each row subset I.
E=sp.Matrix([[k**j for j in range(6)] for k in range(8)])
M2=sp.eye(6);M2[4,5]=3;M2[5,5]=s
for inds in combinations(range(8),6):
    Ei=E[list(inds),:]
    assert sp.expand((Ei*M2).det()-s*Ei.det())==0
print('All 28 row-maximal-minor identities checked for illustrative 8x6 matrix')
print('PASS: exact algebraic regression. Geometric and adelic theorems remain open.')
