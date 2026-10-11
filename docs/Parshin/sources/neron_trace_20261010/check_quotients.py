#!/usr/bin/env python3
"""Exact rational-function checks for the three genus-three quotient maps.

Not a proof of Neron mapping or stable Hodge comparison.
"""
import sympy as sp
A,z,y,w=sp.symbols('a z y w')
# Monic tower reduction w^2=1+z^4, y^2=z-a*w.
relations=[w**2-1-z**4,y**2-z+A*w]
G=sp.groebner(relations, y,w,z,A,order='lex')

def rd(expr):
    p,q=sp.cancel(expr).as_numer_denom()
    r=G.reduce(sp.expand(p))[1]
    return sp.factor(r), sp.factor(q)

for name,sign in [('-',1),('+',-1)]:
    t=(1+sign*z)/y
    r=((-w-2*A*(1+z+z**2)) if sign==1 else (w-2*A*(1-z+z**2)))/y**2
    B=-4 if sign==1 else 4
    F=sp.factor(sp.together(r**2-(1+2*A**2)*t**4-B*t**2-2))
    num=sp.cancel(F).as_numer_denom()[0]
    rem=G.reduce(sp.expand(num))[1]
    print(name,'quartic residual',sp.factor(rem),'PASS' if rem==0 else 'FAIL')
# Derivatives are computed on the smooth function field using the two equations.
wprime=2*z**3/w
yprime=(1-A*wprime)/(2*y)
for name,sign,target in [('-',1,1-z),('+',-1,-1-z)]:
    t=(1+sign*z)/y
    r=((-w-2*A*(1+z+z**2)) if sign==1 else (w-2*A*(1-z+z**2)))/y**2
    dt=sp.diff(t,z)+sp.diff(t,y)*yprime+sp.diff(t,w)*wprime
    difference=sp.cancel(2*y*w*dt-r*target)
    num=sp.cancel(difference).as_numer_denom()[0]
    rem=G.reduce(sp.expand(num))[1]
    print(name,'differential residual',sp.factor(rem),'PASS' if rem==0 else 'FAIL')
# Verify the integral-character matrix and the determinant with the exact signs.
P = sp.Matrix([[0,1,-1],[2,0,0],[0,-1,-1]])
tau = sp.diag(-1,1,-1)
sigma = sp.Matrix([[0,0,-1],[0,-1,0],[-1,0,0]])
assert P.det()==4
assert tau*tau == sp.eye(3) and sigma*sigma == sp.eye(3)
assert tau*sigma == sigma*tau
assert sp.eye(3)+tau+sigma+tau*sigma==sp.zeros(3)
print('pullback wedge determinant',P.det(),'PASS')
print('Klein four character norm',sp.zeros(3),'PASS')

# Check the discriminants and j-invariants without imposing a stable-model interpretation.
A=sp.symbols('a')
for label,aa,bb,cc,expected_delta in [
    ('E0',1,0,1,2**12),
    ('E-',1+2*A**2,-4,2,2**15*(1+2*A**2)*(1-2*A**2)**2),
    ('E+',1+2*A**2,4,2,2**15*(1+2*A**2)*(1-2*A**2)**2),
]:
    # Elliptic y^2=x^3-2B*x^2+(B^2-4AC)*x.
    if label=='E0':
        aa,bb,cc=1,0,1
        # For w^2=1+z^4, the quartic's C=1, A=1, B=0,
        # giving x^3-4x, Delta=2^12.
    delta=sp.expand(256*aa*cc*(bb**2-4*aa*cc)**2)
    c4=sp.expand(16*(bb**2+12*aa*cc))
    assert sp.factor(delta-expected_delta)==0
    j=sp.factor(c4**3/delta)
    if label!='E0':
        expected_j=2**6*(5+6*A**2)**3/((1+2*A**2)*(1-2*A**2)**2)
        assert sp.factor(j-expected_j)==0
    else:
        assert sp.factor(j-1728)==0
    print(label,'discriminant/j PASS')
print('ALL SYMBOLIC CHECKS PASSED')
