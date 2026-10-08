#!/usr/bin/env python3
"""Iteration XIII: exact checks for the six-dimensional Fermat slice.

The accompanying manuscript supplies uniform proofs over characteristic != 2,3,5.
This script verifies polynomial identities over Q and illustrates the universal
claims at a range of residue characteristics. It is NOT a Lean kernel check.
"""
from __future__ import annotations
import json
from pathlib import Path
import sympy as sp

x,y,z,t,q=sp.symbols('x y z t q')
F0=x**4+y**4+z**4-x*y*z*(x+y+z)
Ft=sp.expand(F0+t*x**2*y**2)

# 1. The exact 15 x 15 differential of the GL3 x A6 coefficient map.
coords=[(4,0,0),(3,1,0),(3,0,1),
        (1,3,0),(0,4,0),(0,3,1),
        (1,0,3),(0,1,3),(0,0,4),
        (2,2,0),(2,0,2),(0,2,2),
        (2,1,1),(1,2,1),(1,1,2)]
all_quartic={(i,j,4-i-j) for i in range(5) for j in range(5-i)}
assert len(coords)==len(set(coords))==len(all_quartic)==15
assert set(coords)==all_quartic
orbit=[]
vars=(x,y,z)
Fermat=x**4+y**4+z**4
for i in range(3):
    for j in range(3):
        orbit.append(sp.expand(vars[j]*sp.diff(Fermat,vars[i])))
slice_terms=[x*x*y*y,x*x*z*z,y*y*z*z,x*x*y*z,x*y*y*z,x*y*z*z]
forms=orbit+slice_terms
matrix=sp.Matrix([[sp.Poly(form,x,y,z).coeff_monomial(x**i*y**j*z**k)
                  for form in forms] for i,j,k in coords])
assert matrix==sp.diag(*([4]*9+[1]*6))
assert matrix.det()==4**9

# 2. Unique geometric singular point: an exact independent Groebner check.
ff=sp.expand(F0.subs(z,1))
fx=sp.diff(ff,x);fy=sp.diff(ff,y)
GB=sp.groebner([ff,fx,fy],x,y,order='lex',domain=sp.QQ)
assert [sp.expand(p.as_expr()) for p in GB.polys]==[x-1,y-1]
assert all(expr.subs({x:1,y:1})==0 for expr in (ff,fx,fy))
H=sp.hessian(ff,(x,y)).subs({x:1,y:1})
assert H==sp.Matrix([[10,-5],[-5,10]]) and H.det()==75
assert sp.gcd(sp.Poly(x**4+1,x),sp.Poly(4*x**3,x)).degree()==0
u,v=sp.symbols('u v')
expansion=sp.expand(ff.subs({x:1+u,y:1+v}))
expected=5*(u*u-u*v+v*v)+(u+v)*(4*u*u-5*u*v+4*v*v)+u**4+v**4
assert sp.expand(expansion-expected)==0
# The two node branches carry opposite exact residues of dx/F_y.
alpha=(1+sp.sqrt(-3))/2
residue=sp.simplify(alpha/(5*(2-alpha)))
assert sp.simplify(residue**2+sp.Rational(1,75))==0
assert sp.simplify(sp.expand_complex(residue*sp.conjugate(residue))-sp.Rational(1,75))==0
# The node-adapted integral coordinate basis (Z,X-Z,Y-Z) has determinant +/-1.
frame=sp.Matrix([[0,0,1],[1,0,-1],[0,1,-1]])
assert abs(frame.det())==1

# 3. Transverse normal deformation and explicit critical-point relation.
f_t=sp.expand(Ft.subs(z,1))
critical=sp.expand((4+2*t)*q*q-3*q-1)
assert sp.expand(sp.diff(f_t,x).subs({x:q,y:q})-q*critical)==0
assert sp.expand(sp.diff(f_t,y).subs({x:q,y:q})-q*critical)==0
value=sp.expand(f_t.subs({x:q,y:q}))
assert sp.expand(2*value-(2-q*q*(q+1)+q*q*critical))==0
assert critical.subs({q:1,t:0})==0
assert sp.diff(critical,q).subs({q:1,t:0})==5
assert sp.diff(critical,t).subs({q:1,t:0})==2
assert sp.diff(f_t,t).subs({x:1,y:1,t:0})==1
# Hensel/implicit-function calculation gives q'(0)=-2/5.
assert -sp.diff(critical,t).subs({q:1,t:0})/sp.diff(critical,q).subs({q:1,t:0})==-sp.Rational(2,5)
# h(t) = F_t(q(t),q(t)) therefore h'(0) = 1.

# 4. Sample reductions; the manuscript gives an all-characteristic proof.
primes=[7,11,13,17,19,23,29,31,37,41,43,47,101]
for p in primes:
    gro=sp.groebner([ff,fx,fy],x,y,modulus=p,order='lex')
    assert [sp.expand(z.as_expr()) for z in gro.polys]==[x-1,y-1]
    assert (75%p)!=0
    assert sp.gcd(sp.Poly(x**4+1,x,modulus=p),
                  sp.Poly(4*x**3,x,modulus=p)).degree()==0

payload={
    'status':'Exact symbolic/CAS checks; all-characteristic proof in markdown; NOT a Lean proof',
    'github_base':'ee75a67029c10a99fd13daa59a7166ee9c1c15c7',
    'slice_jacobian':{'rank':matrix.rank(),'determinant':str(matrix.det()),'coefficient_matrix_diagonal':[4]*9+[1]*6},
    'node':{'equation':'X^4+Y^4+Z^4-XYZ(X+Y+Z)',
            'unique_projective_singular_point':'[1:1:1]',
            'affine_groebner_basis':['x-1','y-1'],
            'hessian_at_node':[[10,-5],[-5,10]],
            'hessian_determinant':75,
            'tangent_quadratic':'5*(u^2-u*v+v^2)',
            'node_residue_squared':'-1/75',
            'node_residue_absolute_squared':'1/75'},
    'deformation':{'direction':'X^2 Y^2','parameter_derivative_at_node':1,
                   'critical_diagonal_equation':'(4+2*t)*q^2-3*q-1',
                   'critical_q_derivative_at_basepoint':5,
                   'critical_q_prime_at_zero':'-2/5',
                   'critical_value_prime_at_zero':1,
                   'local_smoothing_order':1},
    'sampled_primes_not_universal_proof':primes,
    'arithmetic_BMY_proved':False
}
out=Path(__file__).with_name('genus3_iteration_xiii_receipt.json')
out.write_text(json.dumps(payload,indent=2)+'\n')
print('PASS: quartic coordinate differential has determinant 4^9 =',matrix.det())
print('PASS: nodal quartic singular ideal = (x-1,y-1) over Q')
print('PASS: Hessian determinant =',H.det(),'infinity smooth, |node residue|^2 = 1/75')
print('PASS: transverse perturbation F_t = F_0+t X^2 Y^2, critical value derivative = 1')
print('PASS: prime-field samples:',', '.join(map(str,primes)))
print('UNIVERSAL p >= 7 assertion uses the manuscript proof, not sample enumeration')
print('Saved:',out)
