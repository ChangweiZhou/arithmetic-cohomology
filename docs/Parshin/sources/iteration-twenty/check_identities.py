#!/usr/bin/env python3
"""Exact coefficient/normalization checks for genus-three energy-defect identity.

This checks algebraic identities only. It does NOT prove the geometric or
analytic input theorems, norm compatibility, or arithmetic BMY.
"""
import sympy as s
D0,D1,H,Dhyp,loga,logchi,K,deltaF,c3,C3,E,J=s.symbols('D0 D1 H Dhyp loga logchi K deltaF c3 C3 E J')
pi=s.pi
D_ar=Dhyp+s.Rational(2,3)*loga-K
phi=12*s.log(2*pi)-(c3-6*D_ar)-s.Rational(2,3)*logchi
W=s.Rational(1,3)*D0+3*D1+s.Rational(4,3)*H+phi
B=s.expand(W-3*(D0+D1))
expected=s.Rational(4,3)*(H-2*D0)+12*s.log(2*pi)-c3+6*Dhyp+4*loga-6*K-s.Rational(2,3)*logchi
assert s.simplify(B-expected)==0
K_decomp=E/(48*pi)+s.Rational(2,3)*J
expected_energy=s.Rational(4,3)*(H-2*D0)+12*s.log(2*pi)-c3+6*Dhyp+4*loga-s.Rational(2,3)*logchi-E/(8*pi)-4*J
assert s.simplify(B.subs(K,K_decomp)-expected_energy)==0
# Generic hyperelliptic transversal: modular norm = c |u|^2; other terms bounded.
L=s.symbols('L',positive=True)
assert s.simplify((-s.Rational(2,3)*(-2*L))-s.Rational(4,3)*L)==0
# Gauss--Bonnet: for genus three chi=-4, hyperbolic area=8*pi, scalar R=-2.
chi=-4; area=8*pi
assert s.simplify(4*pi*chi/area+2)==0
assert s.simplify(8*pi*chi/area+4)==0
print('PASS 1: Horikawa + bosonization + normalized Ricci identity')
print('PASS 2: K = Dirichlet/(48pi) + (2/3) Jensen, including all signs')
print('PASS 3: chi18 double zero gives +4/3 * log(1/|s|) in Phi_infinity')
print('PASS 4: normalized scalar curvature r=-2 on genus-three hyperbolic area; old printed r=-4')
print('LIMITATION: these are formal algebra checks; no new global BMY estimate proved')
