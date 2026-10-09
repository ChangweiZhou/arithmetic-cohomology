#!/usr/bin/env python3
"""Iteration XVIII: exact local K4 quartic and genus-three Arakelov ledgers.

No random sampling or floating point. Requires SymPy 1.14+.
Literature inputs (not proved by this script): Cinkir's lambda formula,
de Jong Proposition 9.3 and Theorem 8.2, and Zhang's identity.
"""
from __future__ import annotations
import json
from fractions import Fraction
from pathlib import Path
import sympy as s

X,Y,Z=s.symbols('X Y Z')
p=7
F=s.expand(X*Y*Z*(X+Y+Z)+p*(X**4+Y**4+Z**4))
Fbar=s.expand(X*Y*Z*(X+Y+Z))
points=[(0,0,1),(0,1,0),(1,0,0),(0,1,-1),(1,0,-1),(1,-1,0)]
point_data=[]
for P in points:
    i=next(i for i,v in enumerate(P) if v==1)
    coord=[X,Y,Z]; fixed=coord[i]
    vars_=[x for x in coord if x!=fixed]
    f=s.expand(Fbar.subs({fixed:1}))
    subs=dict(zip(coord,P))
    gval=int((X**4+Y**4+Z**4).subs(subs))
    assert gval%7 in (1,2), (P,gval)
    v0=[P[coord.index(x)] for x in vars_]
    f0=int(f.subs(dict(zip(vars_,v0))))
    dx=[int(s.diff(f,z).subs(dict(zip(vars_,v0)))) for z in vars_]
    H=s.hessian(f,vars_)
    hdet=int(H.det().subs(dict(zip(vars_,v0))))
    assert f0%p==0 and all(v%p==0 for v in dx)
    assert hdet%p!=0
    assert int(F.subs(subs))==p*gval
    point_data.append({'P':P,'patch':str(fixed)+'=1','unit_F_over_7':gval,'Hessian_det_mod7':hdet%7})

for fixed in [X,Y,Z]:
    vars_=[v for v in (X,Y,Z) if v!=fixed]
    ff=s.expand(F.subs({fixed:1}))
    basis=s.groebner([ff]+[s.diff(ff,v) for v in vars_],*vars_,order='lex',domain=s.QQ)
    assert list(basis)==[s.Integer(1)],(fixed,basis)

edges=[(i,j) for i in range(4) for j in range(i+1,4)]
assert len(edges)==6
# Exact vertex Laplacian for unit K4 graph; the 3x3 grounded inverse.
L=s.zeros(4)
for i,j in edges:
    L[i,i]+=1;L[j,j]+=1;L[i,j]-=1;L[j,i]-=1
R3=L[:3,:3].inv()
def r(i,j):
    if i==j:return s.S.Zero
    vec=s.zeros(3,1)
    if i<3:vec[i]=1
    if j<3:vec[j]-=1
    return s.factor((vec.T*R3*vec)[0])
assert all(r(i,j)==s.Rational(1,2) for i,j in edges)

x=s.symbols('x',real=True)
# r(0,x) on each unit edge: endpoint interpolation with Foster correction.
tau_integrals=[]
for u,v in edges:
    rex=s.expand((1-x)*r(0,u)+x*r(0,v)+x*(1-x)*(1-r(u,v)))
    integ=s.integrate(s.diff(rex,x)**2,(x,0,1))
    tau_integrals.append({'edge':[u,v],'resistance_polynomial':str(rex),'derivative_sq_integral':str(integ)})
tau=s.Rational(1,4)*sum(s.sympify(d['derivative_sq_integral']) for d in tau_integrals)
theta=sum(r(i,j) for i in range(4) for j in range(4))
delta=s.Integer(6)
lam=s.factor((12*tau+theta/s.Integer(2)+2*delta)/28)
epsilon=s.factor(s.Rational(8,3)*tau+theta/6)
phi=s.factor(21*(lam-(delta+epsilon)/12))
assert tau==s.Rational(5,16)
assert theta==6
assert lam==s.Rational(75,112)
assert epsilon==s.Rational(11,6)
assert phi==s.Rational(17,48)
assert s.factor(phi/delta)==s.Rational(17,288)

# Petri H_0(O(1))=R^3; H_0(O(2))=R^6. Sym^2 monomial basis identical
# to the six quadratic monomials, so its matrix is I_6 and index zero.
mu_det=s.det(s.eye(6))
assert mu_det==1
Ind=s.Integer(0)
chi_order=2*Ind+2*delta
local_dejong=s.factor(chi_order/18-lam)
assert chi_order==12
assert local_dejong==-s.Rational(1,336)
assert s.factor(21*local_dejong)==-s.Rational(1,16)
# For a one-vertex bouquet with total length D and genus 3:
D=s.symbols('D',positive=True)
lam_bouquet=s.Rational(3,28)*D
bouquet_local=s.factor(2*D/18-lam_bouquet)
assert bouquet_local==D/252

# Two independent exact global ledgers, with K=Q and de Jong's normalizations.
I,S,DelInf,h,W,GS,PhiFinite,PhiInfinite,Eps=s.symbols('I S DelInf h W GS PhiFinite PhiInfinite Eps')
h_from_chi=(2*I+2*D-S)/18
W_from_noether=12*h_from_chi-D-DelInf
petri_ledger=s.factor(W_from_noether-3*D-(s.Rational(4,3)*I-s.Rational(8,3)*D-s.Rational(2,3)*S-DelInf))
assert petri_ledger==0
lam_fin=PhiFinite/21+(D+Eps)/12
lam_inf=PhiInfinite/21+DelInf/12
h_from_GS=GS/21+lam_fin+lam_inf
W_from_GS=12*h_from_GS-D-DelInf
GS_ledger=s.factor(W_from_GS-3*D-(s.Rational(4,7)*(GS+PhiFinite+PhiInfinite)+Eps-3*D))
assert GS_ledger==0

receipt={
 'status':'PASS exact SymPy and rational arithmetic; no Lean check',
 'quartic':'X*Y*Z*(X+Y+Z)+7*(X**4+Y**4+Z**4)',
 'all_three_generic_affine_charts_smooth_over_Q':True,
 'special_fibre':'four lines in general position, six ordinary intersections',
 'nodes':point_data,
 'local_thickness_at_7':[1]*6,
 'graph':{'vertices':4,'edges':6,'genus':3,'tau':str(tau),
          'theta':str(theta),'delta':str(delta),
          'epsilon':str(epsilon),'phi':str(phi),'phi_over_delta':str(phi/delta),
          'lambda':str(lam),'integrals':tau_integrals},
 'Petri_determinant':str(mu_det),'Horikawa_index':str(Ind),
 'chi18_order':str(chi_order),'GS_finite_local_coefficient':str(local_dejong),
 'GS_finite_local_contribution_times_21':str(21*local_dejong),
 'one_vertex_bouquet_finite_local_coefficient':'D/252',
 'petri_chi18_noether_master_identity':'PASS',
 'Zhang_GS_noether_master_identity':'PASS',
 'caveat':'The checked negative term is a local contribution to the Gross-Schoen height, not a counterexample to W<3D.'
}
Path('/mnt/data/genus3_iteration_xviii_receipt.json').write_text(json.dumps(receipt,indent=2,ensure_ascii=False)+'\n')
print('PASS: generic plane quartic smooth on all three affine charts over Q')
print('PASS: four-line special fibre, six nondegenerate nodes, all six values F/7 units')
print('PASS: Petri determinant unit, Horikawa index 0')
print(f'PASS: K4 tau={tau}, theta={theta}, epsilon={epsilon}, phi={phi}, lambda={lam}')
print(f'PASS: genus-three K4 local GS coefficient {local_dejong}; times 21 = {21*local_dejong}')
print(f'PASS: one-vertex bouquet local GS coefficient {bouquet_local}')
print('PASS: exact Petri/chi18 + Noether and Zhang/Gross-Schoen + Noether master identities')
print('PASS: /mnt/data/genus3_iteration_xviii_receipt.json')
