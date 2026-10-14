#!/usr/bin/env python3
"""Exact algebra/valuation checks for the fixed E9 Kummer height bridge.

This does not build a stable curve, a Ceresa specialization, or an Arakelov
metric in Lean. The general valuation case split is proved in RESEARCH_NOTE.md.
"""
from fractions import Fraction as F
from pathlib import Path
import json, math
import sympy as s

OUT = Path(__file__).resolve().parent
z = s.symbols('z')
labels = []
def check(label, predicate):
    if not bool(predicate): raise AssertionError(label)
    labels.append(label)
def clean(e): return s.cancel(e)
def v_int(n, p):
    n=abs(int(n))
    if n == 0: raise ValueError('valuation of zero requested')
    r=0
    while n % p == 0: n//=p; r+=1
    return r
def vp(a,p):
    a=F(a); return v_int(a.numerator,p)-v_int(a.denominator,p)
def only23(n):
    n=abs(int(n)); ex={}
    for p in (2,3):
        a=0
        while n and n%p==0: n//=p; a+=1
        ex[str(p)]=a
    if n != 1: raise AssertionError(('unexpected support',n))
    return ex

eta=3*(z*z-48)
w=-z*(z*z+144)/(z*z+16)
x=-48*z/(z*z-48)
y_squared=clean((108*(z*z+16))**2*w/eta**3)
check('actual R1 untwists to E9',clean(y_squared-x**3-9*x)==0)
num=-3*(z*z-16*z-48)**2*(z*z+16*z-48)**2
den=64*z*(z*z-48)*(z*z+16)*(z*z+144)
f=num/den
check('actual duplication formula',clean(f-(x*x-9)**2/(4*x*(x*x+9)))==0)
check('source cusp equation',clean(w*w-432-(z*z-48)**3/(z*z+16)**2)==0)
check('degree-eight Kummer map',s.degree(num,z)==8 and s.degree(den,z)==7)
check('coprime Kummer coordinates',s.gcd(num,den)==1)
pole=z*(z*z-48)*(z*z+16)*(z*z+144)
check('simple finite pole divisor',s.gcd(pole,s.diff(pole,z))==1)
res=s.resultant(num,den,z)
res_support=only23(res)
check('no cancellation away from 2 and 3',True)
disc_support=only23(s.discriminant(pole,z))
check('pole divisors disjoint away from 2 and 3',True)
check('pole at infinity is simple',s.degree(num,z)-s.degree(den,z)==1)
check('infinity leading term',s.limit(f/z,z,s.oo)==-s.Rational(3,64))
check('origin leading term',s.limit(f*z,z,0)==s.Rational(9,4))

# Exactly sample rational z. k and kappa can lie in a finite extension;
# normalized valuations of k are one half those of w(z).
def wval(a): return -a*(a*a+144)/(a*a+16)
def fval(a):
    return -3*(a*a-16*a-48)**2*(a*a+16*a-48)**2/(64*a*(a*a-48)*(a*a+16)*(a*a+144))
primes=(5,7,11,13,17,19,23,29,43)
vals=set(F(a,b) for a in range(-32,33) if a for b in range(1,13))
# Add explicit arbitrarily extendable high-depth examples at the zero/pole of k.
for p in primes:
    for n in range(1,9):
        vals.add(F(p**n)); vals.add(F(1,p**n))
counts={str(p):0 for p in primes}
max_depth={str(p):F(0) for p in primes}
for a in sorted(vals):
    fz,wz=fval(a),wval(a)
    if not fz or not wz or wz*wz==432: continue
    for p in primes:
        actual=F(max(-vp(fz,p),0),2)
        predicted=F(abs(vp(wz,p)),2)+F(max(vp(wz*wz-432,p),0),6)
        if actual!=predicted: raise AssertionError((a,p,actual,predicted))
        counts[str(p)]+=1
        max_depth[str(p)]=max(max_depth[str(p)],actual)
check('all exact rational-specialization valuation tests',True)

# Source arithmetic row: no factorization of the very large number is assumed.
u,v=451080529,9184114578
A=229*1091*11471254229291
Delta=v**4-432*u**4
check('actual primitive source row',math.gcd(u,v)==1)
check('actual cusp numerator',Delta==864*A*A)
check('source numerator factorization',u==29*15554501)
check('source denominator factorization',v==6*17*90040339)
finite_height=math.log(u)+math.log(v//6)+math.log(A)/3

# The denominator/cusp coefficients are input geometric certificates, not
# inferred from a desired final estimate. Here their all-depth algebra is checked.
n=s.symbols('n')
check('tricuspidal weighted denominator length',s.Rational(1,6)*3*n/2==n/4)
check('two single-cusp weighted denominator length',s.Rational(2,6)*n==n/3)
check('full denominator lower coefficient',n/4+n/3==s.Rational(7,12)*n)
check('unmixed cusp normalized quarter',s.Rational(1,4)*n/6==n/24)
check('cusp saving coefficient',4*(n/6-n/24)==n/2)
check('denominator loss coefficient',4*s.Rational(7,12)*n==s.Rational(7,3)*n)
check('strict leading margin',s.Rational(1,2)*4-s.Rational(7,3)==-s.Rational(1,3))

# Exact product-formula algebra, not a numerical inferred inequality.
U,V=s.symbols('U V',nonzero=True)
check('untruncated cusp identity',s.cancel((V**4-432*U**4)/V**4-(1-432/(V/U)**4))==0)
check('exponentiated boundary identity',s.cancel((V**4-432*U**4)**3/V**14-(1-432/(V/U)**4)**3/V**2)==0)
instances=0
for uu in range(1,65):
    for vv in range(5*uu+1,8*uu+1,7):
        if math.gcd(uu,vv)>1: continue
        delta=vv**4-432*uu**4
        assert 0<delta<vv**4
        assert delta**3<vv**12
        instances+=1
check('exact samples in positive source chamber',instances>0)
check('old selected boundary subtotal negative',A**3<(17*90040339)**7)

result={
 'status':'exact identities and valuation checks passed; new geometry is paper-level',
 'named_check_groups':len(labels),'checks':labels,
 'valuation_tests':sum(counts.values()),'valuation_tests_per_prime':counts,
 'maximum_sample_local_height_coefficients':{p:str(n) for p,n in max_depth.items()},
 'kummer_numerator':str(num),'kummer_denominator':str(den),
 'resultant_23_exponents':res_support,'pole_discriminant_23_exponents':disc_support,
 'chamber_integer_samples':instances,
 'actual_row_good_finite_height':finite_height,
 'actual_row_selected_boundary_change':math.log(A)-7*(math.log(17)+math.log(90040339))/3,
 'symbolic_strict_loss_coefficient':'-1/3',
 'coefficient_c_computed':False,'new_lean_build':False,
 'complete_BMY_row':False,
 'scope':'The stable-chart multiplicities are retained geometric inputs from the audited family, with all-depth applicability proved in the accompanying note. No cycle-point identity or full score is inferred from the tests.'
}
(OUT/'RESULTS.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:result[k] for k in ('named_check_groups','valuation_tests','chamber_integer_samples','actual_row_good_finite_height','actual_row_selected_boundary_change')},indent=2))
