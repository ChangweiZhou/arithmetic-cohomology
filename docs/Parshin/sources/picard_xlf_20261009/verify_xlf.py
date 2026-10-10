#!/usr/bin/env python3
"""Picard XL-F: exact symbolic/symmetry and independent Hodge integral checks.

This is NOT a Lean certification, proof of arithmetic stable models, or
numerical evaluation of Faltings' delta at the limiting curve.
"""
import json
from pathlib import Path

import sympy as sp
import mpmath as mp

X, eps, t, a = sp.symbols('X eps t a')
f = X**4 + 1 + eps*X
assert sp.factor(sp.discriminant(f,X)) == 256 - 27*eps**4
assert sp.expand(f.subs(X, -X) - (X**4 + 1 - eps*X)) == 0
assert sp.expand(f.subs(X, sp.I*X) - (X**4 + 1 + sp.I*eps*X)) == 0

# Each form X^k dX / Y^j has character (i^(k+1), zeta_3^(-j)).
forms = [('dX/Y^2', 0, 2), ('X dX/Y^2', 1, 2), ('dX/Y', 0, 1)]
characters = [((k+1)%4,(-j)%3) for _,k,j in forms]
assert len(set(characters)) == 3
# Under X -> iX the determinant of the differential frame is multiplied by i^4 = 1.
assert sum(k+1 for _,k,j in forms)%4 == 0

# A generic canonical differential X^k dX / Y^j scales by
# t^((k+1)/4-j/3) in the chart x=t^(1/4)X, y=t^(1/3)Y.
exponents = [sp.Rational(k+1,4)-sp.Rational(j,3) for _,k,j in forms]
assert exponents == [-sp.Rational(5,12), -sp.Rational(1,6), -sp.Rational(1,12)]
assert sum(exponents) == -sp.Rational(2,3)

# Arithmetic Noether identity (given proper stable-model/Hodge inputs):
# E = 12 hF - 4 D - 4 delta_F + 12 log(2pi).
# hF = 2/3 log(t) - 1/6 log(Delta) + 2 log 3 - 1/2 log det G.
# D = 1/6 log(Delta), and Delta=t^3(256-27eps^4).
coeff_log_t = 12*sp.Rational(2,3)+3*(12*(-sp.Rational(1,6))-4*sp.Rational(1,6))
coeff_log_256minus = 12*(-sp.Rational(1,6))-4*sp.Rational(1,6)
assert coeff_log_t == 0
assert coeff_log_256minus == -sp.Rational(8,3)

mp.mp.dps=35

def gamma_integral(k,j):
    A=mp.mpf(k+1)/4
    B=1-mp.mpf(j)/3
    C=1-A-B
    assert A>0 and B>0 and C>0
    return (3*mp.pi/4)*mp.gamma(A)*mp.gamma(B)*mp.gamma(C)/(mp.gamma(1-A)*mp.gamma(1-B)*mp.gamma(1-C))

def angular_quadrature(k,j):
    # Independent evaluation from the polar-angle identity
    # int_0^(2pi) |1+r^4 exp(4i theta)|^(-2j/3) dtheta
    # = 2pi 2F1(j/3,j/3;1;r^8), r<1, with reciprocal formula for r>1.
    A=mp.mpf(k+1)/4
    C=mp.mpf(j)/3-A
    q=mp.mpf(j)/3
    def weighted(zeta):
        return mp.quad(lambda v: 12*v**(12*zeta-1)*mp.hyp2f1(q,q,1,v**12),
                       [0,mp.mpf('.25'),mp.mpf('.5'),mp.mpf('.8'),mp.mpf('.95'),mp.mpf('.99'),1])
    return 3*mp.pi/4*(weighted(A)+weighted(C))

norms=[]
entries=[]
for name,k,j in forms:
    exact=gamma_integral(k,j)
    quad=angular_quadrature(k,j)
    rel=abs(exact/quad-1)
    assert rel < mp.mpf('1e-20'), (name,rel)
    entries.append({'form':name,'k':k,'j':j,'gamma_value':mp.nstr(exact,28),
                    'independent_polar_quadrature':mp.nstr(quad,28),
                    'relative_error':mp.nstr(rel,5),
                    'character':[int((k+1)%4),int((-j)%3)]})
    norms.append(exact)
P0=mp.fprod(norms)

# Independent check against the simplified gamma product formula.
simple=(3*mp.pi/4)**3*(mp.gamma(mp.mpf(1)/4)/mp.gamma(mp.mpf(3)/4))**2* \
    (mp.gamma(mp.mpf(1)/3)/mp.gamma(mp.mpf(2)/3))* \
    (mp.gamma(mp.mpf(1)/12)*mp.gamma(mp.mpf(1)/6)*mp.gamma(mp.mpf(5)/12)/
     (mp.gamma(mp.mpf(7)/12)*mp.gamma(mp.mpf(5)/6)*mp.gamma(mp.mpf(11)/12)))
assert abs(simple/P0-1) < mp.mpf('1e-30')

# For the paper's convention 12hF=W+D+delta_F-12log(2pi),
# defect E = W - 3(D+delta_F); its limiting constant is
# 24log3+12log2pi-(8/3)log256-6logP0 -4 delta_F(C0).
fixed_contribution = 24*mp.log(3)+12*mp.log(2*mp.pi)-mp.mpf(8)/3*mp.log(256)-6*mp.log(P0)
# c_3 from the latest uploaded audit, cross-checkable with Wentworth Addendum.
c3=-8*mp.log(2*mp.pi)+2*(24*mp.diff(mp.zeta,-1)-1-2*mp.log(mp.pi))
spectral_const = fixed_contribution-4*c3

output={
  'name':'Picard XL-F analytic period and BMY-defect variation audit',
  'status':'PASS',
  'scope':'Gamma evaluation and polar quadrature; symbolic family symmetry, Hodge-frame scaling, algebraic finite-place cancellation. Arithmetic formula conditional on genuine stable-model/Hodge/Noether conventions.',
  'discriminant_scaled':'256-27*eps**4',
  'weights':[str(e) for e in exponents],
  'characters':characters,
  'hodge_diagonal':entries,
  'hodge_gram_determinant':mp.nstr(P0,30),
  'hodge_det_log':mp.nstr(mp.log(P0),30),
  'coefficient_log_t':str(coeff_log_t),
  'coefficient_log_256_minus_27eps4':str(coeff_log_256minus),
  'defect_fixed_part_without_delta_F_C0':mp.nstr(fixed_contribution,28),
  'wentworth_c3':mp.nstr(c3,28),
  'defect_fixed_part_in_terms_of_D_Ar_C0':mp.nstr(spectral_const,28),
  'predicted_remainder':'O(eps^2) = O(t^(-3/2)) by isomorphism eps <-> -eps and smooth variation',
  'no_claims':['full stable model in Lean','global metric comparison in Lean','value of delta_F(C0) or spectral determinant', 'unconditional arithmetic BMY inequality']
}
p=Path(__file__).resolve().with_name('verification_xlf.json')
p.write_text(json.dumps(output,indent=2,ensure_ascii=False)+'\n')
print('PASS - exact Hodge norm and variation algebra')
for row in entries:print(row['form'],row['gamma_value'],'rel error:',row['relative_error'])
print('Hodge Gram determinant:',output['hodge_gram_determinant'])
print('E_infinity =',output['defect_fixed_part_without_delta_F_C0'],'- 4 delta_F(C0)')
print('Alternate =',output['defect_fixed_part_in_terms_of_D_Ar_C0'],'+ 24 log(detprime_Ar(C0)/Area_Ar(C0))')
