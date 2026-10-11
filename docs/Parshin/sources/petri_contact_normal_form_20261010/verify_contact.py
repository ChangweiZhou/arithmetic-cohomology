#!/usr/bin/env python3
"""Finite symbolic regressions for the *algebra* of Petri normal form.

Not a proof of the existence of a geometric versal stable-curve family,
principal-part sheaf comparison, or global arithmetic estimates.
"""
import json
import sympy as sp
from pathlib import Path

s, w, a = sp.symbols('s w a')
# An honest square matrix of generic rank six and special-boundary rank four;
# the Schur complement has a first-order block whose determinant is w+s*a.
I = sp.eye(4)
B = sp.Matrix([[s,0], [0,s], [s,s], [0,0]])
C = sp.Matrix([[s,0,s,0], [0,s,0,s]])
L = sp.Matrix([[1,1], [0,w+s*a]])
mat = I.row_join(B).col_join(C.row_join(s*L+C*B))
assert sp.factor(mat.det()) == s**2*(w+s*a)
assert mat.subs(s,0).rank()==4
assert sp.factor(sp.cancel(mat.det()/s**2).subs(s,0)) == w

# The first jet matrix from an elliptic factor times two genus-two sections.
a0,a1,b10,b11,b20,b21=sp.symbols('a0 a1 b10 b11 b20 b21')
Q=sp.Matrix([[a0*b10,a0*b20],[a0*b11+a1*b10,a0*b21+a1*b20]])
assert sp.expand(Q.det()-a0**2*(b10*b21-b20*b11))==0

# Exact Wronskian on a degree-six hyperelliptic curve.
x,u=sp.symbols('x u')
f=sp.prod(x-i for i in range(6))
assert f.subs(x,6)==720
# x=u^2, y^2=u^2*g(u)^2, so Wr=8u/g(u)^2.
g2=sp.prod(u**2-i for i in range(1,6))
wru=8*u/g2
assert sp.limit(wru/u,u,0)==sp.Rational(-1,15)
assert sp.simplify(wru.subs(u,0))==0

# Any contact m (including m>n) is possible as an abstract formal arc.
contact=[]
pi=sp.symbols('pi')
for n in (1,2,3,5):
    for m in (1,2,4,8,13):
        # w=-a*s+pi^m sets the intrinsic transverse coordinate to pi^m.
        det_arc=sp.expand((s**2*(w+s*a)).subs({s:pi**n,w:-a*pi**n+pi**m}))
        assert sp.simplify(det_arc-pi**(2*n+m))==0
        contact.append({'n':n,'m':m,'petri_order':2*n+m,'excess':m})

result={
 'status':'PASS',
 'algebraic_tests':{'schur_complement': True,'special_rank_four': True,
   'Wronskian_jet': True,'genus2_sextic_branch': True},
 'formal_arc_cases':contact,
 'qualification':'Symbolic matrix/arcs are a regression, not a geometric family producer.'
}
Path(__file__).with_name('verification.json').write_text(json.dumps(result,indent=2)+'\n')
print('PASS: normal-form algebra, Wronskian and',len(contact),'formal contact cases')
