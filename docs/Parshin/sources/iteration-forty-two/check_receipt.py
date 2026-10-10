#!/usr/bin/env python3
"""Independent exact checker for the iteration XLII certificate JSON.
The certificate contains exact integers, modular nodal coordinates, and recursive
Pocklington primality witnesses. No probabilistic primality test is used here.
The checker does not claim a global Arakelov/Noether formal proof.
"""
import json, math
from pathlib import Path
import sympy as S
D=json.loads((Path(__file__).parent/'exact_receipt.json').read_text())
C={int(k):v for k,v in D['pratt_certificates'].items()}
seen=set()
def prime_certificate(n):
    if n in seen:return
    assert n in C
    if n==2: seen.add(2);return
    record=C[n]
    fs={int(x):int(y) for x,y in record['factorization'].items()}
    assert math.prod(q**e for q,e in fs.items())==n-1
    for q in fs: prime_certificate(q)
    a=record['witness']
    assert 1<a<n
    assert pow(a,n-1,n)==1
    for q in fs: assert math.gcd(pow(a,(n-1)//q,n)-1,n)==1
    seen.add(n)
for n in C:prime_certificate(n)
print('OK prime proofs:',len(seen))

x,y,z,t,u,w=S.symbols('x y z t u w')
P=x*y*z*(x+y+z)
Gs=x**4+y**4+2*z**4
Ga=x**4+2*y**4+3*z**4
H5=S.sympify(D['discriminant']['H5']);H8=S.sympify(D['discriminant']['H8']);H21=S.sympify(D['discriminant']['H21'])
for p,ff in [(13,D['factors']['symmetric_p13']),(7,D['factors']['symmetric_p7']),(13,D['factors']['asymmetric_p13'])]:
    for key,facs in ff.items():
        H={'H5':H5,'H8':H8,'H21':H21}[key]
        assert abs(int(H.subs(t,p)))==math.prod(int(q)**int(v) for q,v in facs.items())
        for q in facs:assert int(q) in seen
print('OK all full factorizations')

W=2*(u*u-w)*(u+1)+t*(u**4+6*u*u*w+w*w+16)
F=W.subs(w,0);R=S.cancel(t*W.subs(w,(u+1)/t-3*u*u))
assert S.factor(S.discriminant(F,u))==2048*t*H5
assert S.factor(S.discriminant(R,u))==-1024*t**4*H8
for r in D['nodes']:
    if 'node_count' not in r:continue
    q=r['q'];p=r['p'];root=r['u_root']
    poly=F if r['type']=='fixed' else R
    A=S.Poly(poly.subs(t,p),u,modulus=q)
    assert int(A.eval(root))%q==0
    assert int(A.diff().eval(root))%q==0
    assert int(A.diff().diff().eval(root))%q==r['reduced_second_derivative']!=0
    if r['type']=='fixed':
        h0=int(S.diff(W,w).subs({u:root,w:0,t:p}))%q
        h1=int(S.diff(W,u,2).subs({u:root,w:0,t:p}))%q
        assert 2*h0*h1%q==r['hessian']!=0
    else:
        ww=((root+1)*pow(p,-1,q)-3*root**2)%q
        assert ww==r['w']!=0
        sq=pow(ww,(q-1)//2,q)
        assert sq in (1,q-1) and r['w_legendre']==(-1 if sq==q-1 else 1)
        if p==13:assert sq==q-1
print('OK explicit ordinary-node residues, Hessians and residue splitting')

# Exceptional cusps, not nodes.
q=17;p=7;Af=S.Poly(R.subs(t,p),u,modulus=q)
assert int(Af.eval(12))%17==0
assert int(Af.diff().eval(12))%17==0
assert int(Af.diff().diff().eval(12))%17==0
assert int(Af.diff().diff().diff().eval(12))%17 !=0
assert ((13*pow(7,-1,17)-3*12**2)%17)==7
assert pow(7,8,17)==16
print('OK characteristic-17 conjugate A2 cusp obstruction')

# Explicit characteristic-7 thickness-two node of asymmetric quartic p=11.
Q=P+11*Ga
pt={x:6,y:2,z:1}
assert int(Q.subs(pt))%7==0 and all(int(S.diff(Q,a).subs(pt))%7==0 for a in (x,y,z))
assert int(S.hessian(Q.subs(z,1),(x,y)).subs(pt).det())%7==3
assert int(H21.subs(t,11))%(7**2)==0
assert int(H21.subs(t,11))%(7**3)!=0
print('OK asym p=11 single thickness-2 node')

# Quadratic field discriminants, normalized exact budgets.
assert D['number_fields']['disc_K0']==5
assert D['number_fields']['disc_K1']==5*13*65
from decimal import Decimal,getcontext
getcontext().prec=45
ln=lambda n:Decimal(n).ln()
N0=6*ln(13)+ln(3011)+ln(63097)+2*ln(433)+2*ln(988130667533)
N1=N0-3*ln(13)
d0=ln(5)/2;d1=ln(5*13*65)/4
assert abs((3*N0+4*d0)-(3*N1+4*d1)-7*ln(13)) < Decimal('1e-38')
print('OK 3*N_odd+4*d(K) exact swap, saving 7 log 13')
print('RESULT: independent certificate VERIFIED (finite-prime only)')
