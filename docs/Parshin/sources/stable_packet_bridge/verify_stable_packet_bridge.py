#!/usr/bin/env python3
"""Exact (Z[rho]) and numerical certificates for the 5-adic stable packet adapter.

No mathematical claim about the global Arakelov metric or Parshin inequality.
"""
import json, math, cmath
from pathlib import Path
import sympy as S
import numpy as np

out=Path(__file__).resolve().parent
r,b,z,s=S.symbols('r b z s')
rel=r*r-r+1
rho_c=cmath.exp(1j*math.pi/3)
checks=[]
def red(x):
    y=S.cancel(S.together(x))
    n,d=S.fraction(y)
    # polynomials in r that have unit denominators, and general symbolic rational expressions
    try:
        nn=S.rem(S.Poly(n,r),S.Poly(rel,r)).as_expr()
        dd=S.rem(S.Poly(d,r),S.Poly(rel,r)).as_expr()
        if dd==1: return S.expand(nn)
        return S.cancel(nn/dd)
    except Exception:
        return y

def yes(name,cond):
    t=bool(cond)
    checks.append({'check':name,'pass':t})
    if not t:raise AssertionError(name)

def equal_mod_r(a,c):
    expr=S.factor(a-c)
    numerator=S.together(expr).as_numer_denom()[0]
    return S.rem(S.Poly(numerator,r),S.Poly(rel,r)).is_zero

Q=r*z**2+z-b**2
G=(1+r*z)**4+b**4+z**4
# Rho is a unit inverse = 1-r in Z[r]. Therefore r^-1=1-r,
# r^-2=(1-r)^2 = -r (since r^3=-1).
invr=1-r
inv2=-r
z2=(b*b-z+s*S.Symbol('W'))*invr
z3=(-b*b*inv2)+(b*b*invr+inv2)*z-s*inv2*S.Symbol('W')+s*invr*z*S.Symbol('W')
J=S.Matrix([[1,0,b**2*invr,-b**2*inv2],
            [0,1,-invr,b**2*invr+inv2],
            [0,0,s*invr,-s*inv2],
            [0,0,0,s*invr]])
yes('rho_inverse',equal_mod_r(r*invr,1))
yes('rho_inverse_square',equal_mod_r(r*r*inv2,1))
W=S.Symbol('W')
yes('z_cubed_expansion_mod_relation', equal_mod_r(z*z2-z3, -(z**2-z2)*invr))
yes('matrix_det_one_fibre',equal_mod_r(J.det(), s*s*inv2))
# split injections and quotient presentation: upper-left identity, lower-right s times invertible U
U=S.Matrix([[invr,-inv2],[0,invr]])
yes('lower_block_det_unit',equal_mod_r(U.det(),inv2))

# choose base values 0, 1, 1-r. All differences units.
bs=[S.Integer(0),S.Integer(1),1-r]
yes('unit_differences',all(equal_mod_r((bs[i]-bs[j])*(bs[i]-bs[j]).subs(r,1-r),1) for i in range(3) for j in range(i+1,3)))
quad_minor=(bs[1]-bs[0])**2*(bs[2]-bs[0])*(bs[2]-bs[1])
yes('selected_e2_minor_minus_one',equal_mod_r(quad_minor,-1))

special=[]
for i,bi in enumerate(bs):
    Qi=Q.subs(b,bi)
    Gi=G.subs(b,bi)
    disc=S.rem(S.Poly(S.discriminant(Qi,z),r),S.Poly(rel,r)).as_expr()
    resultant=S.rem(S.Poly(S.resultant(Qi,Gi,z),r),S.Poly(rel,r)).as_expr()
    normdisc=S.rem(S.Poly(S.expand(disc*disc.subs(r,1-r)),r),S.Poly(rel,r)).as_expr()
    normres=S.rem(S.Poly(S.expand(resultant*resultant.subs(r,1-r)),r),S.Poly(rel,r)).as_expr()
    yes(f'disc_nonzero_at_five_{i}',int(normdisc)%5!=0)
    yes(f'resultant_nonzero_at_five_{i}',int(normres)%5!=0)
    special.append({'b':str(bi),'disc_Q':str(S.factor(disc)),'norm_disc':int(normdisc),'resultant_QG':str(S.factor(resultant)),'norm_res':int(normres)})
yes('total_change_det_s6',equal_mod_r((s*s*inv2)**3,s**6))
# Characteristic-five smoothness of central weighted hyperelliptic branch octic.
u=S.symbols('u')
fb=S.Poly(u**8+u**4+1,u,modulus=5)
yes('special_hyperelliptic_branch_squarefree_mod5',S.gcd(fb,fb.diff()).degree()==0)
# stable quad basis [T²,TU,U²,TV,UV,W]
# plane quad basis [T²,TU,U²,TV,UV,V²], V²=(U²-TV+sW)/rho
M=S.eye(6)
for i in range(6):M[i,5]=0
M[2,5]=invr;M[3,5]=-invr;M[5,5]=s*invr
yes('petri_adapter_det_s_over_rho',equal_mod_r(M.det(),s*invr))

# numerical limit: points on the smooth hyperelliptic stable fibre Q=0,W²=-G.
def calc_masses_stable_limit():
    rows1=[];rows2=[]
    for be in [0+0j,1+0j,1-rho_c]:
        roots=np.roots([rho_c,1,-be*be])
        for ze in roots:
            Ge=(1+rho_c*ze)**4+be**4+ze**4
            we=cmath.sqrt(-Ge)
            for sign in (1,-1):
                w=sign*we
                u=math.sqrt(1+abs(be)**2+abs(ze)**2)
                rows1.append([1/u,be/u,ze/u])
                rows2.append([1/u**2,be/u**2,be**2/u**2,ze/u**2,be*ze/u**2,w/u**2])
    e1=np.array(rows1,dtype=complex)
    e2=np.array(rows2,dtype=complex)
    return np.linalg.det(e1.conj().T@e1).real, np.linalg.det(e2.conj().T@e2).real

g1,g2=calc_masses_stable_limit()
yes('hyperelliptic_stable_canonical_full_rank',g1>1e-6)
yes('hyperelliptic_stable_quadratic_full_rank',g2>1e-6)
constant=math.sqrt(g2)/g1**2

# For s!=0 solve plane quartic Q² + s²G; define W=Q/s.
# Both evaluation metrics have the SAME row denominator to respect the exact linear relation.
numerical=[]
for se in (0.2,0.1,0.05,0.02):
    rows1=[]; rows2p=[]; rows2s=[]
    for be in [0+0j,1+0j,1-rho_c]:
        # polynomial by numpy polynomials ascending coefficient convention
        Z=np.polynomial.Polynomial([0,1]);
        q=rho_c*Z*Z+Z-be**2
        g=(1+rho_c*Z)**4+be**4+Z**4
        f=q*q+(se*se)*g
        roots=np.roots(f.coef[::-1])
        for ze in roots:
            we=(rho_c*ze**2+ze-be**2)/se
            u=math.sqrt(1+abs(be)**2+abs(ze)**2)
            rows1.append([1/u,be/u,ze/u])
            rows2p.append([1/u**2,be/u**2,be**2/u**2,ze/u**2,be*ze/u**2,ze**2/u**2])
            rows2s.append([1/u**2,be/u**2,be**2/u**2,ze/u**2,be*ze/u**2,we/u**2])
    E1=np.array(rows1,dtype=complex);Ep=np.array(rows2p,dtype=complex);Es=np.array(rows2s,dtype=complex)
    P1=np.sqrt(np.linalg.det(E1.conj().T@E1).real)
    Pp=np.sqrt(np.linalg.det(Ep.conj().T@Ep).real)
    Ps=np.sqrt(np.linalg.det(Es.conj().T@Es).real)
    measured=Pp/(abs(se)*P1**4)
    numerical.append({'s':se,'stable_G1_det':P1**2,'stable_G2_det':Ps**2,
                      'plane_ratio_over_s':measured,'plane_stable_e2_wedge_ratio':Pp/Ps,
                      'expected_abs_s':abs(se)})
    yes(f'numeric_exact_wedge_relation_s{se}',abs(Pp/Ps-se)<2e-6)

receipt={'status':'PASS','exact_checks':len(checks),'entries':checks,'local_hyperelliptic_fibres':special,
         'hyperelliptic_limit':{'canonical_gram_det':g1,'stable_quadratic_gram_det':g2,'C':constant},
         'numerical_regression':numerical,
         'scope':'Formal polynomial/matrix identities + exact residue characteristic 5 etaleness certificates + complex numerical wedge regression. Scheme-level model, canonical sheaf and Arakelov height are not formalized.'}
(out/'verification_receipt.json').write_text(json.dumps(receipt,indent=2,ensure_ascii=False))
print(json.dumps({k:v for k,v in receipt.items() if k not in ('entries',)},indent=2))
