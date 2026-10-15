"""Exact construction of full-orbit rational cusp approximants.
The logarithms in the JSON are diagnostics, not certified BMY scores.
"""
from pathlib import Path
from fractions import Fraction as F
from math import gcd,log
import json
import sympy as s
import mpmath as mp
root=Path(__file__).resolve().parent
checks=[]
def ck(name,value):
    if not value: raise AssertionError(name)
    checks.append(name)
q=s.symbols('q');x=s.symbols('x')
N=4*(q-2)*(q+1)*(q*q+2*q+10)*(5*q*q-2*q+2)
D=(q*q+2)*(q*q+8*q-2)*(q**4-4*q**3+8*q*q+8*q+4)*(17*q**4+20*q**3-24*q*q-40*q+68)
p=q*q-10*q-2;r=q*q+2*q-2;h=13*q**4-8*q**3+24*q*q+16*q+52
V2=7*q*q+8*q-8;V3=q**3+8*q*q+10*q+12;V4=q**4+2*q*q-4*q+2
ck('exact cusp pullback identity',s.expand(N**4-432*D**2-16*(p*r*h)**3)==0)
ck('q parameter map degree twelve',s.degree(N,q)==6 and s.degree(D,q)==12 and s.gcd(N,D)==1)
ck('source degree-twelve double cover is smooth',s.gcd(D,s.diff(D,q))==1)
ck('nine primitive contact roots distinct',s.gcd(V2*V3*V4,s.diff(V2*V3*V4,q))==1)
ck('contact disjoint from all source singular/zero/pole parameters',s.gcd(V2*V3*V4,N*D*p*r*h)==1)

zq=-16*(q-2)**2*(q+1)**2/((q*q+2)*(q*q+8*q-2))
r1=-8/(zq-4);r2=-(zq+4)/4
n1=(q-2)*r*(5*q*q-2*q+2);d1=5*q**4-12*q*q+32*q+12
n2=(q+1)*r*(q*q+2*q+10);d2=(q*q+2)*(q*q+8*q-2)
ck('actual q-r1 collision formula',s.cancel(q-r1-n1/d1)==0)
ck('actual q-r2 collision formula',s.cancel(q-r2-n2/d2)==0)
ck('unmixed cusp exactly r(q)=0',s.Poly(s.gcd(n1,n2),q).monic().as_expr()==r and s.gcd(r,d1*d2)==1)

lam=F(4);ds=F(8);hs=F(12)
dt=F(2)+F(3)+F(4);ht=F(9)
ck('source Petri degree equality',9*lam==hs+3*ds)
ck('target lower terms exhaust Petri degree',9*lam==ht+3*dt)
ck('normalized target boundary degree three quarters',dt/12==F(3,4))
ck('pushforward target coefficients',4*F(1,24)+F(7,12)==F(3,4))
ck('relative boundary degree minus one third',4*(ds-dt)/12==F(-1,3))
ck('archimedean gain coefficient',-4*(F(1,9)-F(4,9))==F(4,3))
ck('combined cusp coefficient',F(-1,2)+F(4,3)==F(5,6))
ck('exponent-two leading gain',F(-1,3)+2*F(5,6)==F(4,3))
ck('positive approximation threshold',F(1,3)/F(5,6)==F(2,5))
# Fixed congruence witnesses for the complete q orbit.
P5=s.Poly(x**3+4*x*x+144*x+64,x,modulus=5)
ck('cubic irreducible at k=2 mod5',P5.is_irreducible)
P19=s.Poly(x**3+x*x+144*x+16,x,modulus=19)
ck('simple cubic root z=15 at k=1 mod19',int(P19.eval(15))%19==0 and int(P19.diff().eval(15))%19!=0)
R19=s.Poly(31*x**4+88*x**3-48*x*x+304*x+4,x,modulus=19)
ck('Prym quartic irreducible at z=15 mod19',R19.is_irreducible)
# Certified continued fractions using a rational enclosing interval for alpha.
decimals=260
base=10**decimals
rad=s.integer_nthroot(432*base**4,4)[0]
lo=F(int(rad),base);hi=F(int(rad)+1,base)
ck('initial quartic root isolation',lo**4<432<hi**4)
alpha_lo,alpha_hi=lo,hi
pprev,pcur=0,1;uprev,ucur=1,0
M=95;target_v=77;target_u=1
mp.mp.dps=100
alpha=mp.root(432,4)
rows=[]
for j in range(85):
    a=lo.numerator//lo.denominator;b=hi.numerator//hi.denominator
    ck(f'CF digit {j} isolated exactly',a==b)
    pn=a*pcur+pprev;un=a*ucur+uprev
    lo,hi=1/(hi-a),1/(lo-a)
    if ucur>0:
        det=pn*ucur-pcur*un
        ck(f'convergent determinant {j}',abs(det)==1)
        aa=((target_v*ucur-pcur*target_u)*det)%M
        bb=((pn*target_u-target_v*un)*det)%M
        aa=aa or M;bb=bb or M
        vn=aa*pn+bb*pcur;ud=aa*un+bb*ucur
        g=gcd(vn,ud);vn//=g;ud//=g
        ck(f'primitive positive approximant {j}',gcd(vn,ud)==1 and ud>0 and vn>ud)
        ck(f'full orbit residue 5 at {j}',ud%5!=0 and vn*pow(ud,-1,5)%5==2)
        ck(f'full orbit residue 19 at {j}',ud%19!=0 and vn*pow(ud,-1,19)%19==1)
        kn=F(vn,ud)
        errupper=max(abs(kn-alpha_lo),abs(kn-alpha_hi))
        ck(f'exponent-two exact error control {j}',errupper*ud**2<=4*M*M)
        Delta=vn**4-432*ud**4
        ck(f'nonsingular source parameter {j}',Delta!=0)
        H=mp.log(vn);L=4*mp.log(ud)-mp.log(abs(Delta))
        gate=-H/3+5*L/6
        gatepositive=abs(Delta)**5*vn**2<ud**20
        rows.append({'index':j,'v':str(vn),'u':str(ud),'Delta':str(Delta),'coefficient_a':aa,'coefficient_b':bb,'cancelled_gcd':g,'height':float(H),'L_over_H':float(L/H),'main_expression_over_H':float(gate/H),'main_expression_positive_exact':gatepositive,'complete_BMY_score':None})
    pprev,pcur=pcur,pn;uprev,ucur=ucur,un
# A stronger approximation coefficient would imply a fixed arithmetic class cannot contain this tail.
selected=[row for row in rows if row['index'] in [5,10,20,40,60,80]]
output={'check_count':len(checks),'checks':checks,'modulus':M,'primitive_target':[target_v,target_u],
        'rows':rows,'selected_rows':selected,
        'interpretation':'M=95 certifies the full orbit. A modulus controlling the finite spreading-out exceptional set must be chosen for the unconditional asymptotic comparison; no finite BMY score is computed here.'}
(root/'escape_checks.json').write_text(json.dumps(output,indent=2))
print(json.dumps({'checks':len(checks),'rows':len(rows),'selected':[{k:r[k] for k in ['index','height','L_over_H','main_expression_over_H']} for r in selected]},indent=2))
