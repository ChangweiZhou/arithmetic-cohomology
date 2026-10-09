#!/usr/bin/env python3
"""Iteration XIX: independent exact integer / rational audit.

Not a substitute for the cited P^2 sheaf-cohomology theorem, flat
stable-geometry theorem, Faltings arithmetic Noether or an independent
bound for delta_F. It demonstrates that no special Horikawa index is
introduced by the *actual* integral plane quartic and verifies the
weak delta threshold with rational arithmetic.
"""
from fractions import Fraction as Q
import json
import itertools
from pathlib import Path
import sympy as sp

T = 10031
x,y,z = sp.symbols('x y z')
F = x**4+y**4+z**4-x*y*z*(x+y+z)+T*x**2*y**2
# The monomial bases of H^0(O_C(1)), H^0(O_C(2)) are integral by
# 0->O_P2(-3)->O_P2(1)->O_C(1)->0 and
# 0->O_P2(-2)->O_P2(2)->O_C(2)->0, because H^1(P2,O(n))=0.
linear=[x,y,z]
quadratic=[x*x,x*y,x*z,y*y,y*z,z*z]
products=[linear[i]*linear[j] for i in range(3) for j in range(i,3)]
M=sp.Matrix([[sp.Poly(p,x,y,z).coeff_monomial(q) for p in products] for q in quadratic])
assert M==sp.eye(6), M
assert M.det()==1
print('PASS integral Petri monomial matrix is the 6x6 identity, determinant 1')
# The projective hypersurface has one degree-four equation, so in degrees
# 1 and 2 its homogeneous ideal has no components; hence no hidden index.
assert sp.total_degree(F)==4

A=2048*T**4-9728*T**3+2880*T**2+30456*T-30375
QQ=16*T**2+88*T+125
N=4*T*(T+2)*QQ*A*A
pvals=[2,7,79,127,1297,1433,2029,1241957,77878579,131159911]
node_counts={2:2,7:1,79:1,127:1,1297:1,1433:1,2029:2,1241957:1,77878579:2,131159911:2}
assert sum(node_counts.values())==14 and len(node_counts)==10
assert sp.prod(p**n for p,n in node_counts.items())==N
assert N==278537663119442642741297307285782794475636820681644954668
assert sp.factorint(N)==node_counts
print('PASS candidate factorization and complete fourteen-node logarithmic ledger')

# Rational algebra in the arithmetic Noether estimate.
# det G >= c/t^3, h <= (3/2)log(t)-(1/2)log(c),
# D >= 26log(2)+12log(t).  W-3D = 12h-4D-delta+12log(2pi).
# Coefficient vector in basis (log t, log 10, log 2, log 3, log pi)
# after substituting c=3/(2^10 * 10^12):
coef={'log_t':-30,'log_10':72,'log_2':-32,'log_3':-6,'log_pi':12}
# t>=10^4, pi<4 gives
reduced={'log_10':coef['log_10']+4*coef['log_t'],
         'log_2':coef['log_2']+2*coef['log_pi'],
         'log_3':coef['log_3']}
assert reduced=={'log_10':-48,'log_2':-8,'log_3':-6}
# Show log 10 > 9/4 without floating point:
# e < 11/4 and exp(1/4)<13/10, so exp(9/4)<(11/4)^2*(13/10)<10.
assert Q(87,32)<Q(11,4)
assert Q(31,24)<Q(13,10)
assert Q(11,4)**2*Q(13,10)==Q(1573,160)<10
# log 3 > 1 follows from e < 11/4 < 3.
# log 2 > 1/2 follows by integrating 1/x > 1/2 on [1,2).
assert Q(11,4)<3
assert 48*Q(9,4)+6*1+8*Q(1,2)==Q(118,1)
print('PASS exact rational inequalities imply W-3D < -118-delta_F under concrete Gram, geometry and Noether')

# Numerical illustrations only, never used as an exact-proof input.
import mpmath as mp
mp.mp.dps=85
c=mp.mpf(3)/(1024*10**12)
lnN=mp.log(N)
B=18*mp.log(T)-6*mp.log(c)-4*lnN+12*mp.log(2*mp.pi)
wilms_floor=-6*mp.log(2*mp.pi**4)
illustration={
 'log_boundary':mp.nstr(lnN,55),
 'delta_sufficient_exact_formula': '18log(10031)-6log(3/(1024*10^12))-4log(N)+12log(2pi)',
 'delta_sufficient_threshold_approx':mp.nstr(B,55),
 'coarse_rigorous_delta_threshold': '-118',
 'wilms_standard_lower_bound_approx':mp.nstr(wilms_floor,40),
 'conditional_W_minus_3D_bound_if_Wilms':mp.nstr(B-wilms_floor,50),
 'Horikawa_integral_Petri_matrix':[[int(M[i,j]) for j in range(6)] for i in range(6)],
 'Petri_determinant':1,
 'node_counts':{str(p):n for p,n in node_counts.items()},
 'boundary_integer':str(N),
 'status':'Mathematical cohomology/geometric bridges and Noether/delta cited separately; this script checks finite algebra and exact rational threshold only'
}
Path(__file__).with_name('receipt_xix.json').write_text(json.dumps(illustration,indent=2,ensure_ascii=False)+'\n')
print('delta threshold approx',illustration['delta_sufficient_threshold_approx'])
print('conditional bound with general Wilms',illustration['conditional_W_minus_3D_bound_if_Wilms'])
print('ALL_XIX_CHECKS_PASS')
