#!/usr/bin/env python3
"""Independent exact and numerical checks for compact-core Petri--Plucker iteration.
No Lean claims, no claim of an Arakelov metric comparison.
"""
import math, json
import numpy as np
import sympy as sp
from pathlib import Path

z,b,r,a=sp.symbols('z b r a')
poly_r=r**2-r+1

def reduce_r(v):
    return sp.rem(sp.expand(v),poly_r,r).expand()

def zero_r(v):
    return reduce_r(v)==0

Q=(1+r*z)*z-b**2
G=(1+r*z)**4+b**4+z**4
F=sp.expand(Q**2+G)
Ha=sp.Poly(F,z)
assert zero_r(Ha.nth(4))
H=sum(reduce_r(Ha.nth(i))*z**i for i in range(4))
expected_H=(2*r-4)*z**3+(6*r-5-2*r*b**2)*z**2+(4*r-2*b**2)*z+1+2*b**4
assert zero_r(H-expected_H)

expected_discs={'0':12*r,'1':36*(71*r-29),'rho':-720*r}
for key,B in [('0',0),('1',1),('rho',r)]:
    Hb=sum(reduce_r(sp.Poly(H.subs(b,B),z).nth(i))*z**i for i in range(4))
    disc=reduce_r(sp.discriminant(Hb,z))
    assert zero_r(disc-expected_discs[key]),(key,disc)

z0,z1,z2,w0,w1,v0=sp.symbols('z0 z1 z2 w0 w1 v0')
qrow=lambda bb,zz:[1,bb,bb**2,zz,bb*zz,zz**2]
Qmat=sp.Matrix([qrow(0,z0),qrow(0,z1),qrow(0,z2),qrow(1,w0),qrow(1,w1),qrow(r,v0)])
qdet=sp.factor(Qmat.det())
q_expected=r*(r-1)*(w0-w1)*(z0-z1)*(z0-z2)*(z1-z2)
assert sp.expand(qdet-q_expected)==0
assert zero_r(r*(r-1)+1)
Cmat=sp.Matrix([[1,0,z0],[1,0,z1],[1,1,w0]])
assert sp.factor(Cmat.det())==z0-z1

# Unnormalized polynomial in z has leading coefficient r^2; dividing gives a monic quartic.
Fa=sp.expand((a+1)*Q**2+a*G)
gpoly=sp.Poly(Fa,z)
assert zero_r(gpoly.nth(4)-r**2)

rho=complex(.5, math.sqrt(3)/2)

def polys_and_masses(A):
    rows1,rows2, rows1aff,rows2aff = [],[],[],[]
    root_magnitudes={}
    for name,B in [('0',0j),('1',1+0j),('rho',rho)]:
        # Polynomial F_A(1+rho*z,b,z)
        Qz=np.polynomial.polynomial.polysub(
            np.polynomial.polynomial.polymul([1,rho],[0,1]),[B*B])
        Fz=np.polynomial.polynomial.polyadd(
            (A+1)*np.polynomial.polynomial.polymul(Qz,Qz),
            A*np.polynomial.polynomial.polyadd(
                np.polynomial.polynomial.polypow([1,rho],4),[B**4]))
        Fz=np.polynomial.polynomial.polyadd(Fz,[0,0,0,0,A])
        roots=np.roots(Fz[::-1]); root_magnitudes[name]=sorted([float(abs(zz)) for zz in roots])
        for zz in roots:
            h=1+abs(B)**2+abs(zz)**2
            E1=np.asarray([1,B,zz],dtype=complex)
            E2=np.asarray([1,B,B*B,zz,B*zz,zz*zz],dtype=complex)
            rows1.append(E1/math.sqrt(h)); rows2.append(E2/h)
            rows1aff.append(E1);rows2aff.append(E2)
    def logpl(m):
        sing=np.linalg.svd(np.array(m),compute_uv=False)
        return float(np.log(sing).sum()),float(sing.min())
    n1,min1=logpl(rows1);n2,min2=logpl(rows2)
    af1,_=logpl(rows1aff);af2,_=logpl(rows2aff)
    return {'a':A,'log_Pl_FS_1':n1,'log_Pl_FS_2':n2,
       'log_quotient_FS':n2-4*n1,'min_singular_FS_1':min1,
       'min_singular_FS_2':min2,'log_Pl_aff_1':af1,'log_Pl_aff_2':af2,
       'log_quotient_aff':af2-4*af1,'root_abs':root_magnitudes}

numeric=[polys_and_masses(A) for A in [25,125,625,3125,15625]]
# Basic stable asymptotic behavior: ratios and singular values remain bounded on samples.
assert max(abs(v['log_quotient_FS']-numeric[-1]['log_quotient_FS']) for v in numeric[-3:])<.02
assert min(v['min_singular_FS_1'] for v in numeric)>0.01
assert min(v['min_singular_FS_2'] for v in numeric)>0.01
# A raw affine logarithmic slope is a frame artifact: ~ -log(a).
assert abs((numeric[-1]['log_quotient_aff']+math.log(numeric[-1]['a'])) -
           (numeric[-2]['log_quotient_aff']+math.log(numeric[-2]['a'])))<.02

# Exact weighted radical/excess decomposition on modest values.
S={2,3,5}
forms=[(2,lambda x:x-1),(6,lambda x:3*x+1),(1,lambda x:2*x+1),(4,lambda x:5*x+3)]
radical_rows=[]
for N in [3,6,9,12,15,18,20]:
    x=5**N;weighted_log_size=0.0;w_rad=0.0;smallcost=0.0;excess=0.0
    for weight,f in forms:
        n=f(x);fac=sp.factorint(n)
        weighted_log_size+=weight*math.log(n)
        for p,e in fac.items():
            if p in S:smallcost+=weight*e*math.log(p)
            else:
                w_rad+=weight*math.log(p)
                excess+=weight*(e-1)*math.log(p)
    assert abs(weighted_log_size-smallcost-excess-w_rad)<1e-6
    radical_rows.append(dict(N=N,log_rad=w_rad,ratio=w_rad/(N*math.log(5)),
                             squarefull_excess=excess,small_prime_cost=smallcost))

report={"exact_algebra":"PASS","quartic_discriminants":expected_discs,
   "det_quadratic_selected":str(qdet),"det_canonical_selected":str(Cmat.det()),
   "numeric_diagnostic":numeric,"radical_decomposition":radical_rows,
   "proof_boundary":"Numeric tests support, but do not prove, limiting analytic metric or global Arakelov comparison"}
path=Path(__file__).with_name('verification.json')
path.write_text(json.dumps(report,indent=2,default=str))
print('PASS: polynomial identities, discriminants, canonical/quadratic minors, normalized Plucker numerics, radical decompositions')
print('a\tlog Pl1 FS\tlog Pl2 FS\tlog quotient FS\tlog quotient affine\tmin sv2')
for v in numeric:
    print(f"{v['a']:5d}\t{v['log_Pl_FS_1']:.6f}\t{v['log_Pl_FS_2']:.6f}\t{v['log_quotient_FS']:.6f}\t{v['log_quotient_aff']:.6f}\t{v['min_singular_FS_2']:.6f}")
print('radical ratios:')
for v in radical_rows:print(v)
