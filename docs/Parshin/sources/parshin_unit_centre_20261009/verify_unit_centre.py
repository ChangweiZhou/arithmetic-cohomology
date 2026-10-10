#!/usr/bin/env python3
"""Exact algebra checks for the unit-centre global degree-four projection.
No stable-model, Hermitian, conductor or Lean claims are made.
"""
import json
import sympy as sp
r,a,b,z,w,u=sp.symbols('r a b z w u')
poly_rel=r**2-r+1

def red(expr):
    expr=sp.expand(expr)
    p=sp.Poly(expr,r,domain='EX')
    return sp.factor(sp.rem(p,sp.Poly(poly_rel,r,domain='EX')).as_expr())

def eq(a1,b1):
    t=red(a1-b1)
    assert t==0, f"identity failed: {t}"

def F(a,X,Y,Z):
    return (a+1)*(X*Z-Y**2)**2+a*(X**4+Y**4+Z**4)

# Eisenstein sixth root identities.
eq(r**2,r-1)
eq(r**3,-1)
eq(r**4,-r)
eq(r*(r-1),-1)
eq(F(a,r,0,1),r**2)
eq(F(a,r,0,1),r-1)
# Point P is smooth on C_infty.
dFX=sp.diff(F(a,sp.Symbol('X'),sp.Symbol('Y'),sp.Symbol('Z')),sp.Symbol('X'))
# Independently evaluate derivative of F_infty=(XZ-Y^2)^2 + G.
X,Y,Z=sp.symbols('X Y Z')
Finfty=(X*Z-Y**2)**2+X**4+Y**4+Z**4
eq(Finfty.subs({X:r,Y:0,Z:1}),0)
eq(sp.diff(Finfty,X).subs({X:r,Y:0,Z:1}),2*(r-2))

# For every b the fibre T=X-rZ=1, Y=b, Z=z has monic polynomial.
Fb=red(F(a,1+r*z,b,z))
coeffs={k:red(sp.Poly(Fb,z).coeff_monomial(z**k)) for k in range(5)}
eq(coeffs[4],r-1)
eq(coeffs[3],2*(r-2)*a+2*r)
# Other chart Y=1, T=c has the same unit leading coefficient, so finiteness covers P^1.
c=sp.symbols('c')
F_other=red(F(a,c+r*z,1,z))
eq(sp.Poly(F_other,z).coeff_monomial(z**4),r-1)

# Three base values have pairwise unit differences: 1, r, r-1 (all units).
bs=[0,1,r]
eq(bs[1]-bs[0],1)
eq(bs[2]-bs[0],r)
eq(bs[2]-bs[1],r**2)

# Evaluation of basis T,Y,Z and T²,TY,Y²,TZ,YZ,Z² on powers 1,z,z²,z³.
E1=sp.zeros(12,3)
E2=sp.zeros(12,6)
for j,bv in enumerate(bs):
    E1[4*j,0]=1
    E1[4*j,1]=bv
    E1[4*j+1,2]=1
    E2[4*j,0]=1
    E2[4*j,1]=bv
    E2[4*j,2]=bv**2
    E2[4*j+1,3]=1
    E2[4*j+1,4]=bv
    E2[4*j+2,5]=1
selected1=[0,4,1]
selected2=[0,4,8,1,5,2]
minor1=red(E1[selected1,:].det())
minor2=red(E2[selected2,:].det())
eq(minor1,1)
eq(minor2,-1)

# The external coordinate-change (T,Y,Z) -> (X,Y,Z) has determinant one.
change=sp.Matrix([[1,0,r],[0,1,0],[0,0,1]])
assert change.det()==1

# Verify the exact leading coefficient in a of each quartic fibre discriminant.
# The leading a^6 term detects the unavoidable archimedean Vandermonde growth.
expected_discriminant_leading={"0":144,"1":432*(42+29*r),"r":-8640}
disc_leading={}
for label, val in [("0",0),("1",1),("r",r)]:
    fibre_poly=sp.expand(Fb.subs(b,val))
    discr=sp.discriminant(fibre_poly,z)
    lead=red(sp.Poly(discr,a).coeff_monomial(a**6))
    eq(lead,expected_discriminant_leading[label])
    assert sp.Poly(discr,a).degree()==6
    disc_leading[label]=str(lead)

# Escaping fibre root as a -> infinity. Set z=a*w, then scale by a^4.
# Denominator-free polynomial in u=1/a: u^4 F_{1/u}(1+r*w/u,b,w/u).
F_scaled=red(sp.cancel(u**4*F(1/u,1+r*w/u,b,w/u)))
F_scaled=sp.expand(F_scaled)
leading=red(F_scaled.subs(u,0))
eq(leading,(r-1)*w**4+2*(r-2)*w**3)
# The simple nonzero root of this limit is w_*=-2(r-2)/(r-1), independent of b.
rootstar=-2*(r-2)/(r-1)
assert sp.simplify(sp.diff(leading,w).subs(w,rootstar))!=0
# Also no real rational P can satisfy F_infty(P)=0, because F_infty sums nonnegative forms.

receipt={
 "status":"PASS",
 "verified":"symbolic polynomial identities over Z[r]/(r^2-r+1); finite-fibre leading coefficient; selected 3x3 and 6x6 evaluation minors; infinity escape polynomial",
 "centre_value":"r^2=r-1 (unit)",
 "fibre_degree":4,
 "global_packet_rank":12,
 "base_values":["0","1","r"],
 "canonical_selected_minor":str(minor1),
 "bicanonical_selected_minor":str(minor2),
 "projection_fibre_z4":str(coeffs[4]),
 "projection_fibre_z3":str(coeffs[3]),
 "scaled_infinity_polynomial":str(leading),
 "discriminant_degree_in_a":6,
 "discriminant_leading_coefficients":disc_leading,
 "limitations":"No stable-model, actual stable Hodge/Petri lattice, arithmetic metric or reduced BMY inequality; no Lean kernel build."
}
print(json.dumps(receipt,indent=2))
with open('/mnt/data/parshin_unit_centre/verification_receipt.json','w') as fp:json.dump(receipt,fp,indent=2)
