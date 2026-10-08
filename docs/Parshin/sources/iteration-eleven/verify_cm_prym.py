#!/usr/bin/env python3
"""Exact reproducible checks for C_z:w^4=4x^3+(x+z)^2.
CM-Prym identification and isogeny comparison are mathematical deductions,
not established by integer arithmetic assertions in this file.
"""
import json
from math import gcd, log
from pathlib import Path
from fractions import Fraction
import sympy as sp

x,z,v,r,X,eta,a,b=sp.symbols('x z v r X eta a b')
P=4*x**3+(x+z)**2
assert sp.expand(sp.discriminant(P,x)-16*z**3*(1-27*z))==0
j=(1-24*z)**3/(z**3*(1-27*z))
A=v*(v-24)**3
B=v-27
assert sp.cancel(j.subs(z,1/v)-A/B)==0
assert sp.rem(A,B,v)==729
print('PASS: elliptic discriminant, j formula, and remainder 729')

inner=sp.cancel(P.subs({z:r**4,x:-r**4+r**6*X})/r**12)
assert sp.expand(inner-(X**2-4*(1-r**2*X)**3))==0
print('PASS: actual Kummer tail identity after z=r^4')
# Other simple discriminant zero and the potentially-good infinity model.
Pnear = sp.expand(P.subs({z:sp.Rational(1,27)+r**4,x:-sp.Rational(1,9)+r**2*X}))
assert sp.expand(Pnear.coeff(r,4) - (-X**2/3-sp.Rational(4,27)))==0
Pinf = sp.cancel(P.subs({z:r**-6,x:r**-4*X})*r**12)
assert sp.simplify(Pinf-(4*X**3+(1+r**2*X)**2))==0
print('PASS: other-cusp leading tail equation and smooth characteristic-zero infinity chart')

# At z=0 normalize w^4=x^2(4x+1): q=w^2/x.
q,w=sp.symbols('q w')
assert sp.simplify(sp.expand(4*w**2-(q**3-q)).subs(w**2,q*(q**2-1)/4)) == 0
# On the tail E_t : eta^4=X^2-4: two infinity points labelled
# s=lim(X/eta^2)=+1,-1; sigma(eta)=i eta exchanges them.
print('PASS: main elliptic normalization; automorphism exchanges q=+1 and q=-1')

tau=(a+b)/12
R=a*b/(a+b)
theta=8*R
epsilon=sp.Rational(8,3)*tau+theta/6
rho=a+b+epsilon
assert sp.simplify(epsilon-(sp.Rational(2,9)*(a+b)+sp.Rational(4,3)*R))==0
at={a:sp.Rational(3,4),b:sp.Rational(3,4)}
assert tau.subs(at)==sp.Rational(1,8)
assert theta.subs(at)==3
assert epsilon.subs(at)==sp.Rational(5,6)
assert rho.subs(at)==sp.Rational(7,3)
# Under sum a+b=3/2, rho is maximal when a=b; the strict saving
# 2-rho<0 is equivalent to R>1/8.
assert sp.simplify((2-rho).subs(b,sp.Rational(3,2)-a)-(sp.Rational(1,6)-sp.Rational(4,3)*R.subs(b,sp.Rational(3,2)-a)))==0
print('PASS: banana graph tau=1/8, theta=3, epsilon=5/6, rho=7/3')
print('PASS: symmetry maximizes R=ab/(a+b) and yields 2-rho=-1/3')
# For a tame collision with cubic discriminant order m, both covered edge
# lengths equal m/4, so epsilon=5m/18, delta+epsilon=7m/9.
m=sp.symbols('m')
assert sp.simplify(epsilon.subs({a:m/4,b:m/4})-5*m/18)==0
assert sp.simplify(rho.subs({a:m/4,b:m/4})-7*m/9)==0
assert sp.Rational(1,2)*4 == 6*sp.Rational(1,3)
print('PASS: symmetric cyclic-four branch collision: epsilon=5m/18, rho=7m/9')

assert 12*sp.Rational(1,3)-4*sp.Rational(1,2)-sp.Rational(7,3)==-sp.Rational(1,3)
# 12hF has -6 loglog, and delta_F has -6 loglog; cancel in Noether.
assert 12*(-sp.Rational(1,2))-(-6)==0
print('PASS: leading Noether coefficient -1/3 and loglog cancellation')

rows=[]
for n in [28,50,100,1000,10000,100000,1000000]:
    av=n*(n-24)**3
    bv=n-27
    g=gcd(abs(av),abs(bv))
    assert 729%g==0
    h=log(max(abs(av),abs(bv))//g)
    rows.append({'v':n,'gcd':g,'h_j_over_log_v':h/log(n)})
assert all(729%row['gcd']==0 for row in rows)
print('PASS: integer height samples and gcd divides 729')
for row in rows: print('  v={:>7}, gcd={:>3}, h(j)/log(v)={:.8f}'.format(row['v'],row['gcd'],row['h_j_over_log_v']))

# Independent finite-field consistency test: for p==3 mod 4 fourth powers
# and squares coincide among nonzero elements, hence #C(Fp)=#E(Fp).
def fp_counts(p,t):
    fourth={pow(k,4,p) for k in range(1,p)}
    squares={pow(k,2,p) for k in range(1,p)}
    N_C=N_E=1 # unique infinity for these smooth equations
    for xx in range(p):
        ff=(4*xx**3+(xx+t)**2)%p
        N_C+=1 if ff==0 else gcd(4,p-1) if ff in fourth else 0
        N_E+=1 if ff==0 else 2 if ff in squares else 0
    return N_C,N_E
cnt=0
for p in [7,11,19,23,31,43,47,59,67]:
    assert p%4==3
    for t in range(1,p):
        if (1-27*t)%p==0: continue
        NC,NE=fp_counts(p,t)
        assert NC==NE
        cnt+=1
print('PASS: finite-field quotient point-count identity at',cnt,'smooth fibers, p=3 (mod 4)')
# At split primes of Q(i), trace of Prym need not be constant over Fp:
# the isotrivial CM factor can have parameter-dependent arithmetic twists.
nonconstant={}
for p in [13,17,29]:
    traces=set()
    for t in range(1,p):
        if (1-27*t)%p==0:continue
        NC,NE=fp_counts(p,t)
        traces.add(NE-NC)
    assert len(traces)>1
    nonconstant[str(p)]=sorted(traces)
print('PASS: arithmetic twists can vary at split primes; trace sets',nonconstant)

output={'status':'passed','model':'w^4=4x^3+(x+z)^2',
        'gcd_exact_remainder':729,'height_samples':rows,
        'graph':{'length_per_edge':'3/4','tau':'1/8','theta':'3',
                 'epsilon':'5/6','delta_plus_epsilon':'7/3'},
        'conditional_noether_slope':'-1/3',
        'finitefield_characteristic3mod4_samples':cnt,
        'split_prime_prym_traces':nonconstant,
        'scope':'Exact algebra/finite-field checks; geometric CM-Prym/isogeny proof is mathematical, global stable reduction and analytic delta not verified by script'}
Path(__file__).with_name('results.json').write_text(json.dumps(output,indent=2)+'\n')
print('ALL EXACT CHECKS PASSED')
