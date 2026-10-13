#!/usr/bin/env python3
"""Independent exact check of raw HSS conjugacy and actual lifted places.
Never infer a complete BMY score or Chow geometry from these identities.
"""
from pathlib import Path
import hashlib, json, sys, importlib.util
import sympy as s
from sympy.polys.domains import QQ_I
ROOT=Path(__file__).resolve().parents[1]
SRC=ROOT/'docs/Parshin/sources/global_conjugacy_cycle_20261012'
ATT=SRC/'attachment'
checks=[]
def check(name, ok):
    assert bool(ok), name
    checks.append(name)
for name, digest in json.loads((ATT/'SHA256.json').read_text()).items():
    check('archive hash '+name, hashlib.sha256((ATT/name).read_bytes()).hexdigest()==digest)
spec=importlib.util.spec_from_file_location('repo_hss',ROOT/'scripts/genus3_gluing_formula.py')
hss=importlib.util.module_from_spec(spec);spec.loader.exec_module(hss)
q=s.Symbol('q'); K=QQ_I.frac_field('q'); Q=K.gens[0]; I=K.convert(s.I)
def cv(x): return K.from_sympy(s.sympify(x))
def subst(f, x):
    def ev(p):
        ans=K.zero
        for c in s.Poly(p,q,extension=s.I).all_coeffs(): ans=ans*x+cv(c)
        return ans
    n,d=s.fraction(K.to_sympy(f));return ev(n)/ev(d)
def T(x): return ((-1-I)*x+2)/(x+1-I)
def z(x): return -16*(x-2)**2*(x+1)**2/((x*x+2)*(x*x+8*x-2))
def w(x): return -z(x)*(z(x)**2+144)/(z(x)**2+16)
def N(x):return 4*(x-2)*(x+1)*(x*x+2*x+10)*(5*x*x-2*x+2)
def D(x):return (x*x+2)*(x*x+8*x-2)*(x**4-4*x**3+8*x*x+8*x+4)*(17*x**4+20*x**3-24*x*x-40*x+68)
check('T cubed identity',T(T(T(Q)))==Q)
check('T nonidentity',T(Q)!=Q)
check('source invariance',w(T(Q))==w(Q))
check('source N D identification',w(Q)==N(Q)**2/D(Q))
check('z conjugacy',z(T(Q))==4*(I*z(Q)+12)/(z(Q)+4*I))
rows=list(json.loads((ATT/'inputs/gluing_variants.json').read_text()).values())
beta,a,b=[cv(rows[0][key]) for key in ('beta','a','b')]
old=27*I*hss.reconstruction_scalar(K(-1),beta,a,b)
alt=27*I*hss.reconstruction_scalar(K(2),beta,a,b)
for label,row,raw in [('old',rows[0],old),('alternative',rows[1],alt)]:
    def inventory(key):
        constant,factors=s.sympify(row[key])
        result=cv(constant)
        for pol,exponent in factors: result*=cv(pol)**int(exponent)
        return result
    check(label+' factored inventory equals actual raw HSS scalar',
        inventory('numerator_factors')/inventory('denominator_factors')==raw)
hminus=Q**2+(-4-6*I)*Q/13+(10-24*I)/13
W=(122+597*I)/1024*(Q+1-3*I)**10*hminus**5/((Q+1)**10*(Q*Q-10*Q-2)**5)
check('actual raw scalar square witness',subst(old,T(Q))==alt*W**2)
R=(Q-2)*(Q*Q-10*Q-2)*(7*Q*Q+8*Q-8)*(Q**3+8*Q*Q+10*Q+12)*(Q**4+2*Q*Q-4*Q+2)*(13*Q**4-8*Q**3+24*Q*Q+16*Q+52)
C=K(s.Rational(2568,65))+I*K(s.Rational(13352,195))
check('primitive scalar square witness',subst(R,T(Q))==cv(rows[1]['representative'])*(C/(Q+1-I)**8)**2)
P=s.Poly(451080529**2*K.to_sympy(N(Q))**2-9184114578**2*K.to_sympy(D(Q)),q).primitive()[1]
check('actual source degree twelve',P.degree()==12)
factorization=s.factor_list(P.as_expr(),q,extension=s.I)[1]
check('actual source irreducible over Q(i)',len(factorization)==1 and factorization[0][1]==1 and s.degree(factorization[0][0],q)==12)
oldDinv=K.one;newDinv=K.one
for row,tag in [(rows[0],'old'),(rows[1],'new')]:
    constant,factors=s.sympify(row['denominator_factors'])
    product=cv(constant)
    for pol,exponent in factors:product*=cv(pol)**int(exponent)
    if tag=='old':oldDinv=product
    else:newDinv=product
for label,f in [('T chart',Q+1-I),('T squared chart',(-1-I)*Q+2+(1-I)*(Q+1-I)),
        ('transformed old denominator',subst(oldDinv,T(Q))),
        ('alternative denominator',newDinv),('retained witness',W)]:
    nn,dd=s.fraction(K.to_sympy(f))
    for side,poly in [('numerator',nn),('denominator',dd)]:
        check(label+' '+side+' nonzero at actual root',s.Poly(poly,q,extension=s.I).gcd(s.Poly(P.as_expr(),q,extension=s.I)).degree()==0)
p=89;mod=p*p

def evmod(f, qr, ir):
    def ev(poly):
        ans=0
        for c in s.Poly(poly,q,extension=s.I).all_coeffs():
            ar,ai=s.expand(c).as_real_imag()
            val=int(s.numer(ar))*pow(int(s.denom(ar)),-1,mod)+ir*int(s.numer(ai))*pow(int(s.denom(ai)),-1,mod)
            ans=(ans*qr+val)%mod
        return ans
    num,den=s.fraction(K.to_sympy(f));dv=ev(den)
    check(f'unit denominator q={qr} i={ir}',dv%p!=0)
    return ev(num)*pow(dv,-1,mod)%mod
local=[]
for qr0,ir0,qr_expected,ir_expected,sig_expected in [(23,34,6431,3861,1691),(30,55,6438,4060,5874)]:
    qr=(qr0-int(P.eval(qr0))*pow(int(P.diff().eval(qr0)),-1,mod))%mod
    ir=(ir0-(ir0*ir0+1)*pow(2*ir0,-1,mod))%mod
    check(f'unramified simple source place {qr0}',int(P.diff().eval(qr0))%p!=0)
    check(f'Hensel q {qr0}',int(P.eval(qr))%mod==0 and qr==qr_expected)
    check(f'Hensel i {ir0}',(ir*ir+1)%mod==0 and ir==ir_expected)
    sig=evmod(alt,qr,ir)
    check(f'alternative exact order one {qr0}',sig==sig_expected and sig%p==0 and sig!=0)
    check(f'inverse maps back to old witness {qr0}',evmod(T(Q),qr,ir)%p==18)
    local.append(dict(q=qr0,i=ir0,q_lift=qr,i_lift=ir,sigma2=sig,valuation=1))
x=s.Symbol('x');ann=s.prod(x-2**j for j in range(5));pm=(x-1)*(x-2)*(x-8)*(x-16)/288
for j in range(5):check(f'spectral interpolation {j}',pm.subs(x,2**j)==int(j==2))
check('spectral idempotence',s.rem(pm**2-pm,ann,x)==0)
check('spectral explicit certificate',s.expand(pm**2-pm-ann*(x**3-23*x**2+110*x+8)/82944)==0)
check('canonical degree3 normalization',4**3==64)
check('canonical degree4 normalization',4**2==16)
check('polarized pushforward coefficient',s.Rational(8,2**2*2)==1)
check('discriminant coefficient',s.Rational(4,96)==s.Rational(1,24))
check('score coefficient',3*s.Rational(1,24)==s.Rational(1,8))
result=dict(status='passed',count=len(checks),checks=checks,local_witnesses=local,
    geometric_cycle_realization=False,full_BMY_score=False,new_maximal_order=False)
(SRC/'exact_checks.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
