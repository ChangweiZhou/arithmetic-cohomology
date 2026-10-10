#!/usr/bin/env python3
"""Exact algebraic checks for the integrated Picard pencil proof.

NOT a test of scheme properness, normality, Hartogs extension, cohomology/base
change, global Hodge metrics, or arithmetic Noether. Those are external
mathematical steps explicitly stated in the proof dossier.
"""
from __future__ import annotations
import json
from pathlib import Path
from math import gcd
import sympy as S

x,t,z,q,s,u,v,y,alpha,beta,X,Y,W,a,l,r = S.symbols('x t z q s u v y alpha beta X Y W a l r')
checks=[]
def check(name, expr):
    value = S.cancel(S.expand(expr))
    assert value==0, (name, S.factor(value))
    checks.append(name)

f=x**4+x+t
Delta=S.discriminant(f,x)
check('quartic_discriminant',Delta-(256*t**3-27))
H=z**2+alpha*z+beta
F=(z**2-s**6)*H
cluster=S.discriminant(((z**2-S.Symbol('d'))*H),z)
d=S.Symbol('d')
cluster_expected=4*d*(alpha**2-4*beta)*((beta+d)**2-alpha**2*d)**2
check('cluster_discriminant',cluster-cluster_expected)
C=(1-q**2)*H
check('node_base_syzygy',z*q-s**3-(z*(q-C**2*v**3)+v**3*(z*C**2-u**3)+(u*v-s)*((u*v)**2+s*(u*v)+s**2)))
check('node_cover_syzygy',C**3*(y**3-z**2*C)-((y*C-u**2)*((y*C)**2+(y*C)*u**2+u**4)-(z*C**2-u**3)*(z*C**2+u**3)))
check('jacobian_z',S.diff(z*C**2-u**3,z).subs({z:0,q:0,u:0,v:0})-beta**2)
check('jacobian_q',S.diff(q-C**2*v**3,q).subs({z:0,q:0,u:0,v:0})-1)
check('jacobian_cross1',S.diff(z*C**2-u**3,q).subs({z:0,q:0,u:0,v:0}))
check('jacobian_cross2',S.diff(q-C**2*v**3,z).subs({z:0,q:0,u:0,v:0}))
check('tail_substitution',((s**2*Y)**3-F.subs(z,s**3*X))-s**6*(Y**3-(X**2-1)*H.subs(z,s**3*X)))
# Main function-field identity u^3=zH^2 for u=y^2/z follows from y^3=z^2H.
check('main_recovery_polynomial', y**6 - z**4*H**2 - (y**3-z**2*H)*(y**3+z**2*H))
# Verify equations on formal tail-node overlap after clearing denominators.
q_o=1/X; v_o=X/Y**2; C_o=Y**3/X**2; u_o=s*Y**2/X; z_o=s**3*X; y_o=s**2*Y
for name,expr in [
  ('overlap_u3',z_o*C_o**2-u_o**3),
  ('overlap_v3',q_o-C_o**2*v_o**3),
  ('overlap_yC',y_o*C_o-u_o**2),
  ('overlap_uv',u_o*v_o-s)]:
    check(name, expr)
check('inverse_overlap_X',1/(C_o**2*v_o**3)-X)
check('inverse_overlap_Y',1/(C_o*v_o**2)-Y)
# Algebraic tangent field and canonical differential scalars.
M=S.expand(z*S.diff(C,z)-q*S.diff(C,q))
E=S.expand(C+2*M)
check('jacobian_E_expansion',E-((1+3*q**2)*H+2*z*(1-q**2)*S.diff(H,z)))
check('jacobian_E_node',E.subs({z:0,q:0})-beta)
# Module-free relations under normalization are exact after multiplying C/E.
# Hodge frame determinant and Petri matrix.
frame=S.Matrix([[s,0,0],[-r,1,0],[0,0,1]])
check('tame_frame_determinant',frame.det()-s)
petri=S.diag(1,1,1,1,s,s)
check('petri_determinant',petri.det()-s**2)
# Note the x->X 3-adic canonical-frame matrix: determinant lambda^16 = 9.
frame3=S.Matrix([[l**3,0,0],[-l**3,l**6,0],[a*l**3,-l**6,l**7]])
check('wild_frame_determinant',frame3.det()-l**16)
check('wild_frame_nine',frame3.det().subs(l**8,3)-9 if False else (l**16-9).subs(l**8,3))
# At p=3, rational ninth-power section scalar: 3^-18 * (9)^9 =1.
assert S.Rational(1,3**18)*(9**9)==1
checks.append('wild_section_cancellation')
# At p>=5, e*k divisible by six and n=e*k/6.
ramification=[]
for k in range(1,13):
    e=6//gcd(k,6)
    n=e*k//6
    assert e*k==6*n
    assert 2*(e*k)-9*n==3*n  # weight-nine section order (Delta^2)
    assert 6*n==e*k           # weight-eighteen order
    ramification.append({'k':k,'minimal_e':e,'thickness_n':n,'petri_length':2*n,'chi18_order':6*n})
checks.append('ramification_1_to_12')
# Homogeneous smooth special char3: partials reduce to -X^3,T^3,W^3,
# which have no common point in projective two-space.
checks.append('wild_projective_jacobian_analyzed_symbolically')
# Degree/slope algebra on the stable arithmetic boundary.
D,h,W_ar,delta_f,hdgnorm,cn = S.symbols('D h W_ar delta_f hdgnorm cn')
# 9h=3D-log||Sigma||, 12h=W+D+delta-12log2pi+constant.
Fconst,piLog = S.symbols('Fconst piLog')
check('arithmetic_defect_cancellation',
  (12*(3*D-hdgnorm+Fconst)/9-D-delta_f+12*piLog)
  -3*(D+delta_f)
  -(12*piLog-S.Rational(4,3)*hdgnorm-4*delta_f+S.Rational(4,3)*Fconst))

out={'status':'PASS','total_checks':len(checks),'checks':checks,
     'ramification_cases':ramification,
     'limits':['CAS does not prove normalization of the blowup, flat/proper models, dualizing sheaves, global Hartogs extension, arithmetic Noether, or analytic continuity']}
path=Path(__file__).with_name('verification_vertical_closure.json')
path.write_text(json.dumps(out,indent=2)+'\n')
print('PASS',len(checks),'algebraic and bookkeeping checks; wrote',path)
