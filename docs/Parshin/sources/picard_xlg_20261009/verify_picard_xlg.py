#!/usr/bin/env python3
"""Exact symbolic checks for Picard XL-G.
Scope: coordinate scaling, Hodge frame constants, local valuations, and Noether algebra.
External inputs NOT proved: primitive ternary discriminant formula; genuine proper
stable models and their Hodge bases; analytic delta lower wall; modular metric.
"""
import json
from fractions import Fraction
from pathlib import Path
import sympy as S

l,a,x,t,Q,G,delta,b = S.symbols('l a x t Q G delta b', nonzero=True)
D=S.discriminant(x**4+x+t,x)
assert S.factor(D)==256*t**3-27
# Projective map old coordinates = M(new); transformed polynomial is l^-12 F(M*new)
M=S.Matrix([[l**3,0,-1],[-l**3,l**4,a],[0,0,1]])
assert S.factor(M.det())==l**7
# GL3 weight of ternary quartic discriminant: degree 27 in coefficients, det-weight 36.
assert (-12*27+7*36)==-72
assert (-72)==(-9*8)
# Old naive differential frame / new smooth good-model residue basis.
A=S.Matrix([[l**3,0,0],[-l**3,l**6,0],[a*l**3,-l**6,l**7]])
assert S.factor(A.det())==l**16
# The original ternary residue frame is naive frame /27.
# Since l^8=3, old residue determinant/new residue determinant= l^16/27=1/3.
assert S.simplify((S.Integer(3)**2)/S.Integer(27))==S.Rational(1,3)
assert S.Integer(3)**9/S.Integer(3)**27==S.Integer(3)**(-18)
# At p=3, naive = 3^2 good: normalized section is exactly quarticDisc² good^9.
assert S.Integer(3)**(-18)*(S.Integer(3)**2)**9==1
# Along a tame double-root collision of thickness n, discr order 6n and Hodge shift n.
n=S.symbols('n')
assert S.expand(2*(6*n)-9*n)==3*n
# Stable Faltings height and Noether identity algebra. Let T=log t, U=log(256-27eps^4),
# P=log det G, J=log3, B=log(2pi), H=stable Hodge height, D=stable boundary.
T,U,P,J,B,df=S.symbols('T U P J B df')
logDelta=3*T+U
h=S.Rational(2,3)*T-S.Rational(1,6)*logDelta+2*J-S.Rational(1,2)*P
bdry=S.Rational(1,6)*logDelta
W=12*h-bdry-df+12*B
err=S.expand(W-3*(bdry+df))
expected=24*J+12*B-S.Rational(8,3)*U-6*P-4*df
assert S.expand(err-expected)==0
logSigma=-18*J+2*U+S.Rational(9,2)*P
assert S.expand((9*h-3*bdry)+logSigma)==0
assert S.expand(err-(12*B-S.Rational(4,3)*logSigma-4*df))==0
# Smoothness and compact discriminant: Q(e)=256-27e^4 >=229 on [0,1].
e=S.symbols('e')
assert S.factor(S.discriminant(x**4+1+e*x,x))==256-27*e**4
assert 256-27==229
# In char 3, the special quartic P=W^3*T+W*T^3-X^4 has
# partials (-4X^3,3W^2*T+T^3,W^3+3W*T^2) => (-X^3,T^3,W^3).
X,Y,Z=S.symbols('X Y Z')
F=Y**3*Z+Y*Z**3-X**4
partials=[S.diff(F,v) for v in [X,Y,Z]]
assert [S.Poly(p, X,Y,Z,modulus=3).as_expr() for p in partials]==[-X**3,Z**3,Y**3]
# Generic local p=2: ternary discriminant odd for any integer t, quartic Δ mod2 =1.
assert S.Poly(D, t, modulus=2).as_expr()==1
sample=[]
for tt in [1,2,3,4,5,13,23,98]:
  disc=256*tt**3-27
  factors=S.factorint(abs(disc))
  sample.append({'t':tt,'quartic_discriminant':disc,'primes':{str(p):int(k) for p,k in factors.items()},
                 'stable_boundary_log_coefficients':{str(p):f'{k}/6' for p,k in factors.items() if p>=5}})
report={
  'scope':'algebraic scaling and valuation/bookkeeping only; mathematical geometric and analytic inputs external',
  'status':'PASS',
  'quartic_discriminant':str(D),
  'ternary_discriminant':'-3^9*(256*t^3-27)^2 (published formula, externally sourced)',
  'GL3_change_det':'lambda^7',
  'quartic_scalar_coefficient':'lambda^(-12)',
  'ternary_discriminant_change':'lambda^(-72)=3^(-9)',
  'original_naive_frame_to_good_frame':'lambda^16=9',
  'old_residue_frame_to_good_frame':'1/3',
  'normalized_discriminant_section':'Sigma=-3^(-18)*Delta_t^2*Omega_naive^9',
  'at_3':'Sigma=-Delta_t^2*Omega_good^9, a unit for 3∤t',
  'at_tame_node':'ord(Sigma)=3*ord(s)=3*(1/6)*ord(Delta)',
  'archimedean_norm':'3^(-18)*(256-27*epsilon^4)^2*(det G_epsilon)^(9/2) under the XLF Hodge norm',
  'defect_identity':'E=12log(2pi)-(4/3)log||Sigma||-4 delta_F under established arithmetic Hodge/Noether premises',
  'global_upper_wall':'E <=12log(2pi)+24log3-(8/3)log229-6log(m)-4 L3, m=min_[0,1] det(G_epsilon)>0',
  'not_proved_here':['proper stable model and Hodge basis at tame primes','integral smooth wild model and Hodge basis','metric/global-section identification','genus-three analytic lower wall itself'],
  'sample':sample
}
p=Path('/mnt/data/picard_xlg/verification_xlg.json')
p.write_text(json.dumps(report,indent=2))
print(json.dumps({'status':'PASS','verification_file':str(p),'cases':len(sample),'findings':['primitive 3^(-18) discriminant normalization','cancellation at 3','exact modular-section-to-defect algebra','uniform conditional upper bound without torsion recomputation']},indent=2))
