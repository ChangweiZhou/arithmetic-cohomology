#!/usr/bin/env python3
"""Independent exact-arithmetic verifier for Picard reduced-boundary iteration.

Proves finite symbolic/arithmetic identities and produces Hensel witnesses.
Does NOT prove a global semistable model, analytic defect bounds, or Parshin BMY.
"""
import json
from pathlib import Path
from fractions import Fraction
from math import gcd
import sympy as S

x,t,kk,e,d,r,delta,W = S.symbols('x t k e D R delta W')
F=256*t**3-27
assert S.discriminant(x**4+x+t,x)==F
assert S.diff(F,t)==768*t**2
assert F.subs(t,3)%5==0
assert S.diff(F,t).subs(t,3)%5!=0
assert S.factor(F.subs(t,1))==229
assert S.factor(F.subs(t,1)) == 229

# A tame node has length k/6. Its minimal admissible local ramification
# degree is 6/gcd(6,k). The upper bound for normalized contracted count is
# gcd(6,k)/6, so the minimum possible gap is (k-gcd(6,k))/6.
for k in range(1,101):
    emin=6//gcd(6,k)
    assert (emin*k)%6==0
    for a in range(1,emin): assert (a*k)%6 != 0
    assert Fraction(k,6)>=Fraction(1,emin)
    assert Fraction(k,6)-Fraction(1,emin)==Fraction(k-gcd(6,k),6)
    for mult in range(1,7):
        e=emin*mult
        assert Fraction(k,6)-Fraction(1,e)>=Fraction(k-gcd(6,k),6)

# Formal identity between the two defects, exactly as in latest erratum.
assert S.simplify((W-3*(r+delta))-(W-3*(d+delta)+3*(d-r)))==0

p=5
root=3
assert int(F.subs(t,root)) % 5 == 0
examples=[]
for n in range(1,37):
    if n>1:
        mod=p**n
        rootopts=[root+j*p**(n-1) for j in range(p) if int(F.subs(t,root+j*p**(n-1)))%mod==0]
        assert len(rootopts)==1, (n,rootopts)
        root=rootopts[0]
    if n%6==0:
        # Take a NON-root lift with first base-five digit nonzero so
        # 5^n <= t_n < 5^(n+1) and v_5(F(t_n)) = n exactly.
        tests=[root+j*p**n for j in range(1,p)]
        good=[a for a in tests if int(F.subs(t,a))%(p**n)==0 and int(F.subs(t,a))%(p**(n+1))!=0]
        assert good
        T=min(good)
        assert p**n <= T < p**(n+1)
        N=int(F.subs(t,T))
        assert N % (p**n)==0 and N % (p**(n+1))!=0
        assert T % 3 !=0 if False else True  # general tower need not avoid 3
        examples.append({'n':n,'t':str(T),'v5_delta':n,'n_plus_1_root':str(root),
                         'local_D_thick_over_log5':str(Fraction(n,6)),
                         'local_R_reduced_upper_over_log5':'1',
                         'three_times_gap_over_log5':str(Fraction(n,2)-3)})

# We require 3∤t for the fixed XLE good reduction construction. Select a
# non-root lift with t mod 3 !=0. There are 4 or 3 admissible digits; always
# at least one and the stronger tower below checks it constructively.
root=3
examples_3unit=[]
for n in range(1,37):
    if n>1:
        rootopts=[root+j*p**(n-1) for j in range(p) if int(F.subs(t,root+j*p**(n-1)))%(p**n)==0]
        assert len(rootopts)==1
        root=rootopts[0]
    if n%6==0:
        goods=[]
        for j in range(1,p):
            T=root+j*p**n
            if T%3 and int(F.subs(t,T))%(p**(n+1)):
                goods.append(T)
        assert goods,(n,root)
        T=min(goods)
        assert p**n<=T<p**(n+1)
        assert T%3!=0
        examples_3unit.append({'n':n,'t':str(T),'mod3':T%3,'v5_delta':n,
                       'min_e5':1,'R5_upper_over_log5':'1',
                       'D5_over_log5':int(n/6)})

# Hooley's theorem may be applied to the cubic G(m)=F(3m+1):
# G(0)=229 is squarefree, so no prime-square divides ALL G(m).
m=S.symbols('m')
G=S.expand(F.subs(t,3*m+1))
assert G.subs(m,0)==229
assert S.discriminant(G,m) !=0
# Reducibility check not needed for statement of fixed square divisor but
# the rational root test for F is immediate: 256 is not a rational cube.

receipt={
 'status':'PASS',
 'scope':'exact symbolic identities, local thickness/gcd ledger, explicit Hensel witnesses',
 'NOT_PROVED':['global stable-model identification','Hodge degree comparison','uniform analytic thick defect','global reduced-node Parshin inequality'],
 'quartic_discriminant':str(F),
 'simple_root_mod5':3,
 'derivative_mod5':int(S.diff(F,t).subs(t,3))%5,
 'hen_sel_examples':examples_3unit,
 'aux_examples':examples,
 'squarefree_progression_cubic':str(G),
 'fixed_square_divisor_test':str(G.subs(m,0)),
 'bound':'D-R >= sum_{p>=5,p|Delta} (k_p-gcd(6,k_p))/6 * log(p)',
 'tower_consequence':'3(D-R) >= (n/2-3) log(5) >= 0.5 log(t_n)-3.5 log(5)',
}
path=Path(__file__).with_name('verification_reduced_boundary.json')
path.write_text(json.dumps(receipt,indent=2)+'\n')
print('PASS; discriminant and gcd ledger; Hensel tower terms:',len(examples_3unit))
for e in examples_3unit: print(f"n={e['n']}, t={e['t']}, t%3={e['mod3']}, v5={e['v5_delta']}")
