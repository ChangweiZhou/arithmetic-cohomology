#!/usr/bin/env python3
"""Exact arithmetic regression for primitive-order strata and Wieferich splitting.
Published inputs in the report: Bang--Zsigmondy theorem and odd-prime LTE.
This script checks instances only; it is NOT a Lean or universal proof oracle.
"""
import json,math,os
from sympy import factorint,divisors,divisor_count, n_order,isprime

S={2,3,5}
weights=(2,6,1,4)
selected=(1,2,3,4,6,7,8,12,15,20,24,30,36,42,48,60)

def val(n,p):
    k=0
    while n%p==0:
        n//=p;k+=1
    return k

def inspect(n):
    assert n>=1
    integer=5**n-1
    fac=factorint(integer)
    assert all(bool(isprime(p)) for p in fac)
    qlist=[]; log_r=0.; wieferich=0.; lifting=0.; repeated=0.
    product_via_strata=1
    for q,e in fac.items():
        q=int(q);e=int(e)
        if q in S: continue
        d=int(n_order(5,q))
        assert d>=3 and n%d==0 and (q-1)%d==0
        v0=val(5**d-1,q)
        vindex=val(n,q)
        assert e==v0+vindex,(n,q,e,d,v0,vindex)
        assert (v0>1)==(pow(5,q-1,q*q)==1),(n,q,d,v0)
        assert (e>1)==((q!=5 and n%q==0) or pow(5,q-1,q*q)==1)
        qlist.append({'q':q,'order':d,'exponent':e,'intrinsic':v0-1,'index':vindex})
        product_via_strata*=q**(v0+vindex)
        log_r+=math.log(q)
        wieferich+=(v0-1)*math.log(q)
        lifting+=vindex*math.log(q)
        repeated+=(e-1)*math.log(q)
    core=integer//(2**int(fac.get(2,0))*3**int(fac.get(3,0)))
    assert product_via_strata==core,(n,product_via_strata,core)
    assert abs(wieferich+lifting-repeated)<1e-8*max(1,repeated)
    assert lifting<=math.log(n)+1e-12
    tau=int(divisor_count(n));lower=tau*math.log(n)-(2*math.log(2) if n%2==0 else 0)
    nodd=n
    while nodd%2==0:nodd//=2
    refined=tau*math.log(n)+2*(int(divisor_count(nodd))-1-int(n%2==0))*math.log(2)
    assert 2*log_r>=lower-1e-8
    assert 2*log_r>=refined-1e-8
    for d in divisors(n):
        if d<3: continue
        row=[x for x in qlist if x['order']==d]
        assert row,(n,d)
        assert all(x['q']>=d+1 for x in row)
    return {'N':n,'tau':tau,'log_lower':round(lower,6),'refined_lower':round(refined,6),
            'twice_log_rad_5N_minus_1':round(2*log_r,6),
            'wieferich_excess':round(wieferich,6),
            'index_lift_excess':round(lifting,6),
            'prime_count_outside_S':len(qlist),'primes':qlist}

table=[inspect(n) for n in selected]
# Pure order lifting at 7 for N=42, independent of base-5 Wieferich defects.
r42=next(r for r in table if r['N']==42)
seven=next(r for r in r42['primes'] if r['q']==7)
assert seven=={'q':7,'order':6,'exponent':2,'intrinsic':0,'index':1},seven
# Pure base-5 Wieferich square at 20771 and its primitive order 10385.
q=20771;d=int(n_order(5,q))
assert bool(isprime(q)) and d==10385 and 10385%q!=0
assert pow(5,d,q*q)==1 and pow(5,q-1,q*q)==1
assert val(5**d-1,q)>=2
# Four-form weighted radical exact factorization for a few moderate exponents.
checks=[]
for n in (3,6,7,12,14,20,30):
 x=5**n
 forms=(x-1,3*x+1,2*x+1,5*x+3)
 total=0.;s_ex=0.;moving=0.
 for w,z in zip(weights,forms):
  ff=factorint(z);assert all(bool(isprime(p)) for p in ff)
  total+=w*sum(math.log(p) for p in ff if p not in S)
  s_ex+=w*sum(e*math.log(p) for p,e in ff.items() if p in S)
  moving+=w*sum((e-1)*math.log(p) for p,e in ff.items() if p not in S)
 assert abs(total+s_ex+moving-sum(w*math.log(z) for w,z in zip(weights,forms)))<1e-7
 checks.append({'N':n,'weighted_radical':round(total,8),'S_cost':round(s_ex,8),'moving_excess':round(moving,8)})
print(json.dumps({'status':'PASS','theorem_inputs':['Bang-Zsigmondy (external)','LTE (external)'],
    'checked_N':len(table),'unit_tests':['42 index-lifting','20771 base-5 Wieferich'],
    'summary':[{k:v for k,v in r.items() if k!='primes'} for r in table],
    'original_four_factor_checks':checks},indent=2))
out=os.path.join(os.path.dirname(__file__),'verification_receipt.json')
with open(out,'w') as f:json.dump({'status':'PASS','table':table,'four_factor_checks':checks,'wieferich_example':{'prime':q,'order':d}},f,indent=2)
