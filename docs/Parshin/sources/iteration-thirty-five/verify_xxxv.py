#!/usr/bin/env python3
"""Exact algebra and screening checks for Parshin genus-three iteration XXXV.
No theorem about arithmetic BMY is assumed or inferred from these checks.
"""
import sympy as S
from fractions import Fraction
z,t=S.symbols('z t'); n,b=S.symbols('n b')
H=n-1
P=S.expand((b-1)*n-b+2)
M=S.expand((b+3)*n-b-2)
assert S.expand(P-(1+(b-1)*H))==0
assert S.expand(M-(1+(b+3)*H))==0
assert S.expand(M-P-4*H)==0

# Equality classification
Vsmall=z
D=(z**2-4)/2
U=S.expand((D-Vsmall)/2)
V=S.expand((D+Vsmall)/2)
n_star=S.expand(1+Vsmall*D/4)
b_star=S.cancel(1+(U**2-1)/(n_star-1))
assert S.simplify(b_star-(z/2-1))==0
P_star=S.expand(P.subs({n:n_star,b:b_star}))
M_star=S.expand(M.subs({n:n_star,b:b_star}))
assert S.expand(P_star-U**2)==0
assert S.expand(M_star-V**2)==0
A=S.expand(n_star-b_star-2)
B=S.expand(n_star-b_star+2)
assert S.factor(A)==z*(z**2-8)/8
assert S.factor(B)==(z+4)*(z**2-4*z+8)/8

for f in [t, t**2+1, t**3-2*t+4, t**4+t+1]:
    ns=S.expand(n_star.subs(z,2*f))
    bs=S.expand(b_star.subs(z,2*f))
    ps=S.expand(P_star.subs(z,2*f))
    ms=S.expand(M_star.subs(z,2*f))
    ee=S.degree(f,t)
    dd=S.degree(ns,t)
    assert dd==3*ee and S.degree(bs,t)==ee
    assert S.expand(ps - (f*f-f-1)**2)==0
    assert S.expand(ms - (f*f+f-1)**2)==0
    assert S.expand(ns-(f**3-f+1))==0
    assert S.expand(bs-(f-1))==0
    assert (13*dd+8*ee,9*dd+4*ee)==(47*ee,31*ee)

# Degree rigidity and monotonic rational ratios
x=S.symbols('x',real=True)
q=(9+4*x)/(13+8*x)
assert S.simplify(S.diff(q,x)+20/(13+8*x)**2)==0
assert S.simplify(q.subs(x,S.Rational(1,3))-S.Rational(31,47))==0

# Moduli identities and surface Chern algebra
lam,d0,d1,h=S.symbols('lam d0 d1 h')
delta=d0+d1
kappa=12*lam-delta
assert S.expand(kappa-(S.Rational(4,3)*(9*lam-d0-3*d1)+d0/S.Integer(3)+3*d1))==0
assert S.expand((kappa-3*delta)-4*(3*lam-delta))==0
assert S.expand((kappa-3*delta)-S.Rational(4,3)*((9*lam-d0-3*d1)-2*d0))==0

# Chern classes over P1, for genus g=3
k2,c2,kap,del_geom=S.symbols('k2 c2 kap del_geom')
assert S.expand((k2+16)-3*(c2+8) - (k2-3*c2-8))==0
# If S is ruled over genus h and is blown up q times
qbl,hbase=S.symbols('qbl hbase')
ruled_k2=8*(1-hbase)-qbl
ruled_c2=4*(1-hbase)+qbl
assert S.expand((ruled_k2-3*ruled_c2-8) - (4*(hbase-3)-4*qbl))==0

# Conditional archimedean floor for Ciani XXXIV
w=S.Rational(157,9)
alpha=S.Rational(14,9)
assert w/alpha==S.Rational(157,14)
assert S.simplify((w-3*alpha)/3-S.Rational(115,27))==0
# Geometric *candidate* degrees XXXIV and the old pencil
assert 12*S.Rational(11,2)-48==18
assert 12*3-26==10
assert S.Rational(18,48)<S.Rational(10,26)

# Generic Ciani polynomial degree budget: d>e>0, two exact squares
for ee,dd in [(1,3),(2,6),(1,5),(2,8),(3,9),(2,10)]:
    Dd=13*dd+8*ee
    reduced=9*dd+4*ee
    assert 47*reduced>=31*Dd

print('ALL CHECKS PASSED: Ciani divisor identities, equality normal form,')
print('family base changes, degree/savings rigidity, moduli, ruled surface,')
print('archimedean screening, numerical comparison.')
print('Exact arch-only coefficient cutoff:', w/alpha)
print('Coefficient-3 conductor threshold:', (w-3*alpha)/3)
print('Old/new geometric slopes:', S.Rational(10,26), S.Rational(18,48))
print('Optimal two-square degree ratio:', S.Rational(31,47))
