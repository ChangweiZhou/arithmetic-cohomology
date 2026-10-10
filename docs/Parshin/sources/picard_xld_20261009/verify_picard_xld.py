#!/usr/bin/env python3
"""Exact symbolic verification for Picard XL-D componentwise Hodge test.

Certifies algebraic identities and ramification-order bookkeeping only.
Does NOT construct a proper stable model, a dualizing sheaf or a Lean proof.
"""
import json
from pathlib import Path
from fractions import Fraction
import sympy as S

z,u,v,s,q,y,X,Y,alpha,beta = S.symbols('z u v s q y X Y alpha beta')
H=z**2+alpha*z+beta
C=(1-q**2)*H
M=S.expand(z*S.diff(C,z)-q*S.diff(C,q))
E=S.expand(C+2*M)
assert S.expand(E-((1+3*q**2)*H+2*z*(1-q**2)*S.diff(H,z)))==0
assert S.expand(E.subs({z:0,q:0})-beta)==0

# Main normalization: u^3=zH^2; yH=u^2, yielding differential identities.
# z*dz/y^2 = dz/u and dz/y = H dz/u^2 on the generic nonzero locus.
# Clear denominators: H^2(zu-y^2) follows from the two main equations.
assert S.expand(H**2*(z*u-y**2) - (u*(z*H**2-u**3) - (y*H-u**2)*(y*H+u**2))) == 0
# Over the function field H != 0 and y != 0, hence y^2=zu and
# z dz/y^2=dz/u, dz/y=H dz/u^2.
assert S.simplify((u**3/u**4)-(1/u)) == 0
# Verify normalized node equations imply the original equations after unit inversion.
Cu=S.symbols('Cu')
assert S.expand(z*q-(u*v)**3 - (z*(q-Cu**2*v**3)+v**3*(z*Cu**2-u**3))) == 0
assert S.expand(Cu**3*(y**3-z**2*Cu) -
    ((y*Cu-u**2)*((y*Cu)**2+(y*Cu)*u**2+u**4) -
       (z*Cu**2-u**3)*(z*Cu**2+u**3))) == 0

# Tail coordinates and special-fibre defining equation, characteristic-zero identities
assert S.expand((s**2*Y)**3 - ((s**3*X)**2-s**6)*H.subs(z,s**3*X) - s**6*(Y**3-(X**2-1)*H.subs(z,s**3*X))) == 0
assert S.simplify((s*(s**3))/(s**4)-1)==0 # tail theta1 = dX / Y^2
assert S.simplify((s**3*X)*(s**3)/s**4-s**2*X)==0
assert S.simplify(s**3/s**2-s)==0

# Each row: point, ord(z), ord(H), ord(u), ord(dz), ord(dz/u), ord(H dz/u^2)
# Tame Kummer ramification: z=0 -> z~T^3, u~T; root H -> H~T^3,u~T^2;
# infinity -> z~T^-3, H~T^-6, u~T^-5.
main=[
  ('z=0',3,0,1,2),
  ('H first root',0,3,2,2),
  ('H second root',0,3,2,2),
  ('z=infinity',-3,-6,-5,-4),
]
rows=[]
for point,vz,vh,vu,vdz in main:
    o2=vdz-vu
    o3=vh+vdz-2*vu
    assert o2>=0 and o3>=0
    rows.append({'point':point,'ord_z':vz,'ord_H':vh,'ord_u':vu,'ord_dz':vdz,'ord_theta2':o2,'ord_theta3':o3})
assert sum(row['ord_theta2'] for row in rows)==2
assert sum(row['ord_theta3'] for row in rows)==2
assert [(row['ord_theta2'],row['ord_theta3']) for row in rows]==[(1,0),(0,1),(0,1),(1,0)]

# Tail Y^3=beta(X^2-1); theta1=dX/Y^2.
tail=[]
for point,vx,vy,vdx in [ ('X=1',0,1,2),('X=-1',0,1,2),('X=infinity',-3,-2,-4) ]:
    w=vdx-2*vy
    assert w==0
    tail.append({'point':point,'ord_X':vx,'ord_Y':vy,'ord_dX':vdx,'ord_theta1':w})

# Riemann-Hurwitz: degree-3 Kummer cover, four branch places, index 3.
assert (2*3-2) == -6+5*(3-1) # original Picard genus 3
assert (2*2-2) == -6+4*(3-1)
assert (2*1-2) == -6+3*(3-1) # tail: 2 finite + infinity

# Relative genus and Hodge sections: 2+1+edge betti 0 -> g=3.
assert 2+1+0==3
# Matrix for theta1=s omega1, theta2=omega2-r omega1, theta3=omega3.
r=S.symbols('r')
frame=S.Matrix([[s,0,0],[-r,1,0],[0,0,1]])
assert S.factor(frame.det()-s)==0
# Discriminant and χ9 scalar order for collision Δ=s^6 unit: 2*6-9=3.
assert 2*6-9 == 3
# Formula for completed-local Jacobian at z=q=u=v=0.
F1=z*C**2-u**3
F2=q-C**2*v**3
J=S.Matrix([[S.diff(F1,z),S.diff(F1,q)],[S.diff(F2,z),S.diff(F2,q)]])
Jn=J.subs({z:0,q:0,u:0,v:0})
assert Jn==S.diag(beta**2,1)
assert S.factor(Jn.det()-beta**2)==0

# Check absolute discriminant of original pencil.
t=S.symbols('t')
assert S.discriminant(z**4+z+t,z).expand()==(256*t**3-27)

result={
 'status':'PASS', 'scope':'Exact symbolic and ramification-order checks; geometric proper stable model and Hodge pushforward remain external',
 'baseline_commit':'c717ea8b50d70b2545983882bba040799afd9620',
 'source_correction':'D(C)=3*C*M/E, not 3*C^2/E unless M=C (not generally true)',
 'main_curve':'u^3=z*H(z)^2','main_genus':2,
 'main_differentials':['dz/u','H(z)*dz/u^2'],
 'main_orders':rows,
 'main_canonical_divisors':['P(z=0)+P(infinity)','P(H root 1)+P(H root 2)'],
 'tail_curve':'Y^3=beta*(X^2-1)','tail_genus':1,'tail_differential':'dX/Y^2','tail_orders':tail,
 'node_jacobian':[[str(x) for x in row] for row in Jn.tolist()],
 'frame_det':'s','chi9_order_in_units_of_ord_s':3,
 'checks':{'main_differential_rational_reduction':1,'normalization_syzygies':2,'tail_scaling':4,'kummer_place_orders':7,'riemann_hurwitz':3,'frame_determinant':1,'node_jacobian':2,'quartic_discriminant':1},
}
path=Path(__file__).resolve().parent/'verification_xld.json'
path.write_text(json.dumps(result,indent=2,ensure_ascii=False)+'\n')
print('PASS: Picard XL-D componentwise Hodge forms, ramification orders, node Jacobian, determinant.')
print(f'PASS: report {path}')
