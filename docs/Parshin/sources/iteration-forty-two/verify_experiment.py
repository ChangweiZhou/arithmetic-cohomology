#!/usr/bin/env python3
"""Iteration XLII: exact finite-prime Parshin stress tests.

All curve/prime assertions below are exact algebraic/integer certificates.
The script does NOT compute stable models at 2, Arakelov pairings, Faltings
metrics, or the full Parshin defect. Primality is checked by recursive
Pocklington certificates, not a probable-prime test.
"""
from __future__ import annotations
import json, math, hashlib
from pathlib import Path
import sympy as sp
from sympy.polys.multivariate_resultants import MacaulayResultant
from sympy.polys.matrices import DomainMatrix

OUT=Path(__file__).parent
x,y,z,t,u,w=sp.symbols('x y z t u w')
P=x*y*z*(x+y+z)
G_asym=x**4+2*y**4+3*z**4
G_sym=x**4+y**4+2*z**4
H5=512*t**5-64*t**3+144*t**2-52*t-1
H8=524288*t**8+32768*t**6+65536*t**5+9216*t**4-4608*t**3-1408*t**2-128*t-3
H21=(461689330549653504*t**21+81757485618167808*t**18
-8816983743135744*t**17+3343941277581312*t**15
-436257008123904*t**14-221194305404928*t**13
+38681280774144*t**12-3393309376512*t**11
-6722974384128*t**10-314914111488*t**9
+341090500608*t**8+60618571776*t**7
-388104192*t**6-1144192256*t**5-141769728*t**4
-8045632*t**3-228984*t**2-3058*t-15)

# The exact gradient resultants of the two pencils, normalized as the quotient
# of the 36-by-36 Macaulay determinant by its 9-by-9 denominator.
Ds=2**16*t**6*H5*H8**2
Da=2**17*3*t**6*H21

def resultant_engine(F):
    m=MacaulayResultant([sp.diff(F,v) for v in (x,y,z)],(x,y,z))
    M=m.get_matrix(); B=m.get_submatrix(M)
    assert M.shape==(36,36) and B.shape==(9,9)
    def calc(k):
        numerator=DomainMatrix.from_Matrix(M.subs(t,k)).convert_to(sp.ZZ).det()
        denominator=DomainMatrix.from_Matrix(B.subs(t,k)).convert_to(sp.ZZ).det()
        assert denominator != 0 and numerator%denominator == 0
        return int(numerator//denominator)
    return calc

# Exact interpolation + independent points. Degree <=27 follows from
# multihomogeneity of a resultant of three ternary cubics (9+9+9).
for label,G,D in [('symmetric',G_sym,Ds),('asymmetric',G_asym,Da)]:
    fun=resultant_engine(P+t*G)
    pts=[(j,fun(j)) for j in range(1,29)]
    interp=sp.Poly(sp.interpolate(pts,t),t)
    assert interp==sp.Poly(D,t),label
    for k in (29,31,37): assert fun(k)==int(D.subs(t,k))
    assert interp.degree()==27
    print(f'PASS {label}: 28 point certificate, 3 independent holdouts, degree 27')

# The six special-fibre nodes at p>=7. Verify transverse smoothing and
# that the ordinary double points are distinct and F_p rational.
Pnodes=[(1,0,0),(0,1,0),(0,0,1),(0,1,-1),(1,0,-1),(1,-1,0)]
assert [int(G_asym.subs({x:a,y:b,z:c})) for a,b,c in Pnodes]==[1,2,3,5,4,3]
assert [int(G_sym.subs({x:a,y:b,z:c})) for a,b,c in Pnodes]==[1,1,2,3,3,2]
for q in (7,11,13):
    for a,b,c in Pnodes:
        s0={x:a,y:b,z:c}
        assert P.subs(s0)==0
        assert all(sp.diff(P,v).subs(s0)==0 for v in (x,y,z))
        assert int(G_sym.subs(s0))%q and int(G_asym.subs(s0))%q
print('PASS six F_p-rational transverse nodes at p=7,11,13 for both families')

# A positivity certificate: H21(t)>0 for every real t>=1.
Hp=sp.Poly(H21,t)
assert Hp.LC()>sum(-int(c) for c in Hp.all_coeffs() if c<0)

# A higher-order discriminant audit identifies the only odd characteristics
# in which the two critical-value divisors can self-collide or intersect.
disc5=sp.discriminant(H5,t)
disc8=sp.discriminant(H8,t)
cross=sp.resultant(H5,H8,t)
expected_d5=-(2**36)*(7**3)*17*(37**3)
expected_d8=-(2**147)*(17**3)*(97**3)
expected_cross=-(2**72)*487*2789*(16433**2)
assert disc5==expected_d5 and disc8==expected_d8 and cross==expected_cross
print('PASS critical divisor exception loci: q in {7,17,37,97,487,2789,16433}')
# Fifty prime parameters; this list is independent of factoring H5(p),H8(p).
flagged=[]
for pp in sp.primerange(7,250):
    a,b=abs(int(H5.subs(t,pp))),abs(int(H8.subs(t,pp)))
    hits={}
    for label,c in [('H5_repeat',math.gcd(a,abs(int(sp.diff(H5,t).subs(t,pp))))),
                    ('H8_repeat',math.gcd(b,abs(int(sp.diff(H8,t).subs(t,pp))))),
                    ('H5_H8_collision',math.gcd(a,b))]:
        if c>1:hits[label]=str(c)
    if hits:flagged.append({'p':int(pp),'hits':hits})
assert len(flagged)==13
print('PASS systematic scan: 50 prime parameters p=7..249, 13 exceptional contacts')

# Full factorization proofs, by explicit factor multiplication plus
# recursively certified Pocklington primality (including 36-digit prime).
prime_certs={2:{'factorization':{},'witness':1}}
def prove_prime(n):
    n=int(n)
    if n in prime_certs:return
    factors={int(q):int(k) for q,k in sp.factorint(n-1).items()}
    assert math.prod(q**e for q,e in factors.items())==n-1
    for q in factors: prove_prime(q)
    for a in range(2,500):
        if pow(a,n-1,n)==1 and all(math.gcd(pow(a,(n-1)//q,n)-1,n)==1 for q in factors):
            prime_certs[n]={'factorization':{str(q):e for q,e in sorted(factors.items())},'witness':a}
            return
    raise AssertionError(f'no prime witness for {n}')

def verify_pratt(n, seen=None):
    n=int(n)
    if seen is None:seen=set()
    if n in seen:return
    assert n in prime_certs
    if n==2:seen.add(2);return
    a=prime_certs[n]['witness']
    fs={int(q):e for q,e in prime_certs[n]['factorization'].items()}
    assert math.prod(q**e for q,e in fs.items())==n-1
    for q in fs:verify_pratt(q,seen)
    assert pow(a,n-1,n)==1
    assert all(math.gcd(pow(a,(n-1)//q,n)-1,n)==1 for q in fs)
    seen.add(n)

fsym13={'H5':{3011:1,63097:1},'H8':{433:1,988130667533:1}}
fsym7={'H5':{8589923:1},'H8':{17:2,10475408477:1}}
fasym13={'H21':{599087:1,190416709093346302639824391725607681:1}}
for p,facs in [(13,fsym13),(7,fsym7),(13,fasym13)]:
    for label,v in facs.items():
        formula={'H5':H5,'H8':H8,'H21':H21}[label]
        n=abs(int(formula.subs(t,p)))
        assert n==math.prod(q**k for q,k in v.items())
        for q in v:prove_prime(q)
for n in list(prime_certs):verify_pratt(n)
print(f'PASS integer factorization and recursive Pocklington: {len(prime_certs)} prime proofs')

# Symmetric quotient by X <-> Y; with u=x+y, v=x-y, w=v^2.
# 8F=2(u^2-w)z(u+z)+t(u^4+6u^2w+w^2+16z^4).
H=2*(u*u-w)*(u+1)+t*(u**4+6*u*u*w+w*w+16)
S=H.subs(w,0)
wstar=(u+1)/t-3*u*u
R=sp.cancel(t*H.subs(w,wstar))
assert sp.expand(S)==sp.expand(2*u*u*(u+1)+t*(u**4+16))
assert sp.expand(R)==sp.expand(-8*t*t*u**4+16*t*t+8*t*u**3+8*t*u*u-u*u-2*u-1)
assert sp.factor(sp.discriminant(S,u))==2048*t*H5
assert sp.factor(sp.discriminant(R,u))==-1024*t**4*H8
assert sp.expand(t*H-t*t*(w-wstar)**2-R)==0
print('PASS fixed-node quartic and exchanged-node quartic; complete-square identity')

node_recs=[]
def root_of_linear(g,q):
    assert g.degree()==1
    a,b=map(int,g.all_coeffs())
    return (-b*pow(a,-1,q))%q

def node_test(p,q,typ,power=1):
    q=int(q);p=int(p)
    pol=S if typ=='fixed' else R
    fp=sp.Poly(pol.subs(t,p),u,modulus=q)
    gd=sp.gcd(fp,fp.diff())
    assert gd.degree()==1, f'unexpected gcd degree {gd.degree()} at {p},{q}'
    root=root_of_linear(gd,q)
    assert int(fp.eval(root))%q==0 and int(fp.diff().eval(root))%q==0
    d2=int(fp.diff().diff().eval(root))%q
    assert d2 != 0
    fac=H5 if typ=='fixed' else H8
    n=int(fac.subs(t,p))
    assert n%q**power==0 and n%q**(power+1)!=0
    deriv=int(sp.diff(fac,t).subs(t,p))%q
    assert deriv != 0
    rec={'p':p,'q':q,'type':typ,'valuation_of_factor':power,'u_root':root,'reduced_second_derivative':d2,'parameter_derivative':deriv}
    if typ=='fixed':
        H_w=int(sp.diff(H,w).subs({u:root,w:0,t:p}))%q
        H_uu=int(sp.diff(H,u,2).subs({u:root,w:0,t:p}))%q
        Hess=2*H_w*H_uu%q
        assert H_w and H_uu and Hess
        rec.update({'hessian':Hess,'node_count':1,'residue_rational':True})
    else:
        w0=((root+1)*pow(p,-1,q)-3*root**2)%q
        assert w0!=0
        LS=pow(w0,(q-1)//2,q)
        assert LS in (1,q-1)
        rec.update({'w':w0,'w_legendre':-1 if LS==q-1 else 1,'node_count':2,'residue_rational':LS==1})
        # Two exchanged ordinary nodes; R'' !=0 and w !=0 gives Hessian nonzero.
    node_recs.append(rec)

for q in fsym13['H5']:node_test(13,q,'fixed')
for q in fsym13['H8']:node_test(13,q,'moving')
node_test(7,8589923,'fixed');node_test(7,10475408477,'moving')

# q=17 at p=7 is NOT an ordinary node. A triple root of R,
# with nonzero w, yields two A2 cusps over F_17^2.
q=17;p=7;Rf=sp.Poly(R.subs(t,p),u,modulus=q)
assert sp.factor_list(Rf.as_expr(),modulus=q)[1]==[(u-3,1),(u+5,3)]
assert sp.gcd(Rf,Rf.diff()).degree()==2
u0=12
w0=((u0+1)*pow(p,-1,q)-3*u0*u0)%q
assert w0==7 and pow(w0,8,17)==16
assert int(Rf.diff().diff().eval(u0))%q==0
assert int(Rf.diff().diff().diff().eval(u0))%q!=0
assert int(sp.diff(H,w,2).subs({u:u0,w:w0,t:p}))%q !=0
node_recs.append({'p':7,'q':17,'type':'two conjugate A2 cusps', 'u':u0,'w':w0,'squareclass':-1,'discriminant_valuation':4})
print('PASS q=17, p=7: two conjugate cusps, not falsely recorded as 4 nodes')

# Asymmetric family at p=11, q=7: precisely one ordinary node,
# discriminant exponent 2, and hence thickness two.
Fa=(P+11*G_asym)
pmod=7
pt={x:6,y:2,z:1}
assert int(Fa.subs(pt))%7==0
assert all(int(sp.diff(Fa,a).subs(pt))%7==0 for a in (x,y,z))
hess=int(sp.hessian(Fa.subs(z,1),(x,y)).subs(pt).det())%7
assert hess==3
assert int(H21.subs(t,11))%49==0 and int(H21.subs(t,11))%343!=0
assert int(sp.diff(H21,t).subs(t,11))%7 !=0
print('PASS asymmetric p=11, q=7: one rational node, smoothing thickness 2')

# At all q >= 7 the 13-specialized symmetric resultant has no other
# prime support; at q=3,5 it is a unit. p=13 contributes six nodes.
assert int(H5.subs(t,13))==3011*63097
assert int(H8.subs(t,13))==433*988130667533
for q in (3,5):assert int(Ds.subs(t,13))%q!=0

# Inert quadratic residue extensions split the moving node pairs.
assert 5%4==1
for q in fsym13['H8']:
    assert pow(5,(q-1)//2,q)==q-1
# K0 = Q(sqrt 5) has disc 5; K1 = Q(sqrt 5,sqrt 13)
# has fundamental quadratic subfield discriminants 5,13,65,
# hence absolute discriminant 5*13*65 = 4225, degree 4.
D_K0=5; D_K1=5*13*65
assert D_K1==4225
node_other=sp.log(3011)+sp.log(63097)+2*sp.log(433)+2*sp.log(988130667533)
N0=6*sp.log(13)+node_other
N1=3*sp.log(13)+node_other
d0=sp.log(5)/2;d1=sp.log(4225)/4
assert sp.simplify(N0-N1-3*sp.log(13))==0
assert sp.simplify(d1-d0-sp.log(13)/2)==0
assert sp.simplify(3*(N0-N1)-4*(d1-d0)-7*sp.log(13))==0
print('PASS global fields K0/K1 discriminants, odd-prime node cost, exact 7 log 13 gain')

# Genuine external random quartics -- an independently generated cohort.
# Sources: https://github.com/swewers/quartic_reduction_data
forms=[
'6*x**4 - 5*x**3*y + 4*x**2*y**2 - 7*x*y**3 - 3*y**2*z**2 + 2*x*z**3 + 6*y*z**3',
'-6*x**3*y + 9*x**3*z + 2*x*y**2*z + 8*y**3*z + 10*x**2*z**2 - 9*y**2*z**2 + x*z**3 - y*z**3',
'-4*x**4 + 6*x**3*y - 2*y**4 - 7*y**3*z + 5*x**2*z**2 - 4*y**2*z**2 - 3*y*z**3',
'6*x**3*y - 3*x**2*y**2 - 7*y**4 + 9*x**2*y*z - 3*x*y**2*z - 7*y**2*z**2 - 3*y*z**3 - 4*z**4',
'-5*x**4 + 10*x*y**3 - 6*y**4 + 10*x*y**2*z + 3*y**3*z + 7*x**2*z**2 + 2*x*y*z**2 - 3*z**4',
'8*y**4 - 9*x**3*z - 10*x**2*y*z - 3*y**3*z - 10*x**2*z**2 - 2*x*z**3 - y*z**3 - 6*z**4']
mat0=sp.Matrix([[1,0,1],[0,1,1],[1,1,1]])
mat5=sp.Matrix([[1,-2,0],[7,-9,1],[20,-16,5]])
assert abs(int(mat0.det()))==1 and abs(int(mat5.det()))==1
random_cohort=[]
for i,expr in enumerate(forms):
    mat=mat5 if i==4 else mat0
    coords=mat*sp.Matrix([x,y,z])
    f=sp.expand(sp.sympify(expr).xreplace({x:coords[0],y:coords[1],z:coords[2]}))
    m=MacaulayResultant([sp.diff(f,v) for v in (x,y,z)],(x,y,z))
    aa=DomainMatrix.from_Matrix(m.get_matrix()).convert_to(sp.ZZ).det()
    bb=DomainMatrix.from_Matrix(m.get_submatrix(m.get_matrix())).convert_to(sp.ZZ).det()
    assert bb and aa%bb==0 and aa!=0
    n=abs(int(aa//bb))
    vs={str(q):next(k for k in range(150) if n%q**(k+1)) for q in (2,3,5)}
    random_cohort.append({'id':i+1,'quartic':expr,'raw_resultant':str(n),'v_2_3_5':vs})
print('PASS six independent random quartic exact gradient resultants, plus v2/v3/v5 diagnostics')

report={
 'title':'Parshin Experiment XLII -- finite-place certificate',
 'scope':'exact odd-prime stable nodes and global field discrimination, NOT full Arakelov BMY',
 'discriminant':{'symmetric':'2^16*t^6*H5(t)*H8(t)^2','asymmetric':'2^17*3*t^6*H21(t)',
  'H5':str(H5),'H8':str(H8),'H21':str(H21)},
 'factors':{'symmetric_p13':{k:{str(q):v for q,v in fac.items()} for k,fac in fsym13.items()},
            'symmetric_p7':{k:{str(q):v for q,v in fac.items()} for k,fac in fsym7.items()},
            'asymmetric_p13':{k:{str(q):v for q,v in fac.items()} for k,fac in fasym13.items()}},
 'nodes':node_recs,
 'exceptional_polynomial_contacts':flagged,
 'higher_discriminants':{'disc_H5':str(disc5),'disc_H8':str(disc8),'resultant_H5_H8':str(cross)},
 'number_fields':{'K0':'Q(sqrt(5))','K1':'Q(sqrt(5),sqrt(13))',
    'disc_K0':D_K0,'disc_K1':D_K1,
    'odd_node_N0_approx':float(N0.evalf(16)),'odd_node_N1_approx':float(N1.evalf(16)),
    'field_d0_approx':float(d0.evalf(16)),'field_d1_approx':float(d1.evalf(16)),
    'weighted_cost0_approx':float((3*N0+4*d0).evalf(16)),
    'weighted_cost1_approx':float((3*N1+4*d1).evalf(16)),
    'weighted_saving_exact':'7*log(13)',
    'weighted_saving_approx':float((7*sp.log(13)).evalf(16))},
 'random_cohort':random_cohort,
 'pratt_certificates':{str(q):cert for q,cert in sorted(prime_certs.items())},
 'limitations':['wild dyadic stable model is not computed',
  'archimedean Faltings delta and Arakelov canonical self-intersection are not computed',
  'full original Parshin deficit is not certified',
  'externally sourced random quartic reduction labels are discovery data only']}
(OUT/'exact_receipt.json').write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n')
print('RESULT symmetric-p13 odd finite N(K0)=',float(N0.evalf(13)))
print('RESULT symmetric-p13 odd finite N(K1)=',float(N1.evalf(13)))
print('RESULT diagnostic difference 3N+4d =',float((7*sp.log(13)).evalf(13)))
print('SUCCESS -- all exact arithmetic and primality certificates verified')
