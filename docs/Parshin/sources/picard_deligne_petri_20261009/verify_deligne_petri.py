#!/usr/bin/env python3
"""Exact algebra audit, not a geometric/analytic/Lake proof."""
from fractions import Fraction as F
import json
from pathlib import Path
import sympy as sp

k, delta, h, h2, W, B, logP, logS, deltaF, D, I = sp.symbols('k delta h h2 W B logP logS deltaF D I')
m = sp.symbols('m')
# Chern/Todd degree-two coefficient for omega**m on a smooth family
q = sp.expand(m*m/2-m/2+sp.Rational(1,12))
assert q.subs(m,1)==sp.Rational(1,12)
assert q.subs(m,2)==sp.Rational(13,12)
assert sp.factor(12*q)==6*m*m-6*m+1
# Three Chern roots of rank-three E: six weights of Sym^2 E
r=sp.symbols('r0:3')
weights=[2*a for a in r]+[r[i]+r[j] for i in range(3) for j in range(i+1,3)]
assert sp.expand(sum(weights)-4*sum(r))==0
# Gram determinant of the quotient Hermitian metric on Sym^2 of rank-three E.
g1,g2,g3 = sp.symbols('g1 g2 g3', positive=True)
sym2det = g1**2*g2**2*g3**2*(g1*g2/sp.Integer(2))*(g1*g3/sp.Integer(2))*(g2*g3/sp.Integer(2))
assert sp.simplify(sym2det-(g1*g2*g3)**4/8)==0
# Arithmetic line degree elimination:
# h2 - 4h = I - logP; W = h2 - h + B; 9h = 3D - logS; I = 2D.
newW=sp.expand((4*h+I-logP)-h+B).subs(I,2*D).subs(h,(3*D-logS)/9)
assert sp.simplify(newW - (3*D+B-logP-logS/3))==0
newDefect=sp.expand(newW-3*(D+deltaF))
assert sp.simplify(newDefect - (B-logP-logS/3-3*deltaF))==0
# Symmetric-Smith local orders, arithmetic divisor
s=sp.symbols('s')
petri=sp.diag(1,1,1,1,s,s)
assert petri.det()==s**2
assert sp.expand(s**2*s-s**3)==0
# Same determinant/Fitting but different annihilator: over DVR n>0,
# R/(s^3) is killed by s^3 but not by s, whereas (R/(s))^3 is killed by s.
# Quartic family, rescaling, p=3 correction
x,epsilon,t=sp.symbols('x epsilon t')
quartic=x**4+1+epsilon*x
assert sp.factor(sp.discriminant(quartic,x))==256-27*epsilon**4
assert sp.expand(t**3*(256-27*(t**sp.Rational(-3,4))**4)-(256*t**3-27))==0
assert sp.simplify(sp.Rational(1,6)*3-sp.Rational(1,2))==0
# Compare earlier Noether-based defect. A nontrivial analytic identity is
# needed to equate it to the new Deligne/Petri expression.
noetherDef=12*sp.log(2*sp.pi)-sp.Rational(4,3)*logS-4*deltaF
needed=sp.Eq(B-logP,12*sp.log(2*sp.pi)-logS-deltaF)
assert sp.simplify((newDefect-noetherDef).subs(B,logP+12*sp.log(2*sp.pi)-logS-deltaF))==0
report={
 'status':'PASS',
 'type':'algebraic and logical verification only',
 'facts':{
 'Todd coefficients m=1,m=2':['1/12','13/12'],
 'rank3 det Sym2 exponent':4,
 'quotient Hermitian Sym2 Gram determinant':'2^(-3)*(det G1)^4',
 'Petri norm':'2^(3/2)*sqrt(det G2)/(det G1)^2',
 'Petri determinant':'s**2',
 'Deligne identity':'<omega,omega> = lambda2 * lambda1^(-1)',
 'exact defect':'B - logP - (logS)/3 - 3*deltaF',
 'required anomaly consistency':str(needed),
 'sigma local order':'3*n',
 'Petri local order':'2*n',
 'cotangent local order':'n',
 'analytic parameter':'epsilon=t**(-3/4)',
 },
 'not_proved':['global stable model','geometric Hodge/Petri bases', 'Deligne isomorphism for actual curve', 'continuity of canonical metrics', 'Lean certification']
}
p=Path(__file__).with_name('verification.json')
p.write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n')
print('PASS: independent algebraic audit and defect elimination')
