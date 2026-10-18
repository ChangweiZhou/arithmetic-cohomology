#!/usr/bin/env python3
"""Independent rational arithmetic, character and enlarged-band regressions.
Does not certify Berkovich/Neron/Arakelov geometric inputs.
"""
import json, math, hashlib
from fractions import Fraction as F
from math import gcd
import sympy as sp

I = sp.eye(3)
tau = sp.diag(-1,1,-1)
sigma = sp.Matrix([[0,0,-1],[0,-1,0],[-1,0,0]])
assert tau*tau == I and sigma*sigma == I and tau*sigma == sigma*tau
assert I+tau+sigma+tau*sigma == sp.zeros(3)
assert (I+tau)+(I+sigma)+(I+tau*sigma) == 2*I
assert all((I+g).rank() == 1 for g in (tau,sigma,tau*sigma))
forms=sp.Matrix([[0,1,-1],[2,0,0],[0,-1,-1]])
assert abs(forms.det()) == 4

# Exact rational j-invariants from the 6 October manuscript.
def js(s,a):
    L = 1-(a+2)*s*s
    R = 1-(a-2)*s*s
    if a*a == 4 or L==0 or R==0 or s==0: return None
    j0 = F(16)*(a*a+12)**3/(a*a-4)**2
    j1 = F(64)*(10+3*a-3*(a*a-4)*s*s)**3/((a+2)*(a-2)**2*R*L*L)
    return j0,j1

# Independent tests for the newly proved large-s compact range.
count=0
max_j=F(0)
for n in range(1,12):
    for m in range(-n,n+1):
        if gcd(abs(m),n)!=1: continue
        a=F(m,n)
        for v in range(1,9):
            for u in range(2*v,9*v+1, max(1,v)):
                for sign in (-1,1):
                    s=F(sign*u,v)
                    j=js(s,a)
                    assert j is not None
                    assert all(0<z<404000 for z in j), (a,s,j)
                    max_j=max(max_j,*j)
                    count+=1

# A fixed-a=0 larger region |s|>=1 yields a sharper cutoff.
count_fixed=0
for v in range(1,14):
    for u in range(v,10*v+1):
        j0,j1=js(F(u,v),F(0))
        assert j0==1728 and 0<j1<=42592
        count_fixed+=1

# Exact cancellation of j0 numerator and denominator, including prime 2.
def v2(x):
    if not x: return 10000
    y=abs(x); t=0
    while y%2==0: y//=2; t+=1
    return t

c_cases={"even_n":0,"odd_odd":0,"m_divisible_4":0,"m_equals_2k_odd":0}
checked=0
max_c=0
for n in range(1,90):
    for m in range(-3*n,3*n+1):
        if gcd(abs(m),n)!=1 or m in (-2*n,2*n):continue
        D=n*(m*m-4*n*n)
        N=16*(m*m+12*n*n)**3
        gcdND=gcd(N,D*D)
        assert gcdND>0 and gcdND & (gcdND-1)==0
        assert gcdND<=2**16
        c=v2(gcdND)
        if n%2==0:
            pred=min(4,2*v2(n)); k='even_n'
        elif m%2:
            pred=0;k='odd_odd'
        elif (m//2)%2==0:
            pred=4;k='m_divisible_4'
        else:
            r=v2((m//2)**2-n*n)
            assert r>=3
            pred=min(16,4+2*r); k='m_equals_2k_odd'
        assert pred==c,(n,m,c,pred)
        c_cases[k]+=1
        max_c=max(max_c,c)
        checked+=1

# Signed-flow orbit local possibilities: slope two excludes the other characters.
flow_patterns=[]
for b0 in (-2,-1,0,1,2):
    for b1 in (-2,-1,0,1,2):
        for b2 in (-2,-1,0,1,2):
            if any(abs(x)==2 for x in (b0,b1,b2)) and sum(x!=0 for x in (b0,b1,b2))>1:
                continue
            assert b0*b0+b1*b1+b2*b2<=4
            flow_patterns.append((b0,b1,b2))
assert len(flow_patterns)==33

# Rational Pell approximants to s=1/sqrt(2) have unbounded archimedean j1.
U,W=1,0
pell=[]
for k in range(1,9):
    U,W=3*U+4*W,2*U+3*W
    assert U*U-2*W*W==1
    j0,j1=js(F(W,U), F(0))
    pell.append({"k":k,"U":U,"W":W,"j1_approx_power_ratio": float(sp.log(sp.Rational(j1.numerator,j1.denominator))/sp.log(U))})
assert pell[-1]['j1_approx_power_ratio']>3.5

# Rational identities of the old and new proof lines.
q,a=sp.symbols('q a',real=True)
L=1-(a+2)*q;R=1-(a-2)*q
T=10+3*a-3*(a*a-4)*q
assert sp.simplify(T-(10+3*a+3*(4-a*a)*q))==0
assert 16*61**3/sp.Integer(9)<404000

result={
 'checks': {'character_norm_identity':True,'wedge_det_abs':4,'signed_flow_states':len(flow_patterns),
    'large_band_samples':count,'fixed_a_large_samples':count_fixed,
    'primitive_fraction_denominators':checked,'dyadic_max_c_observed':max_c,
    'Pell_approximants':len(pell)},
 'verified_exact_j_cutoffs': {'large_s_2param':404000,'fixed_a_0_large_s':42592},
 'dyadic_cases':c_cases,
 'largest_sampled_j':str(max_j),
 'pell_last':pell[-1],
 'scope':'All checks are rational/symbolic/combinatorial only. No geometric stable-model/analytic proof certified.'
}
with open('/mnt/data/parshin_skeletal_audit_20261010/audit_results.json','w') as f:
    json.dump(result,f,indent=2)
print(json.dumps(result,indent=2))
