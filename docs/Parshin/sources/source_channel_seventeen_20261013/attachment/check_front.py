"""Exact covariance and finite-field shadow certificates.

The actual Prym/Richelot functoriality, Tate endomorphism theorem, symmetric
Poincare-line interpretation, and specialization argument are proved/cited
in RESEARCH_NOTE.md, not certified merely by these algebra tests.
"""
from pathlib import Path
import json
import sympy as s
from finite_shadow import F,add,mul,pointstr,count_shadow
checks=[]
def check(name,condition):
 if not bool(condition):raise AssertionError(name)
 checks.append(name)
def zero(x):return s.cancel(x)==0
x,y,z,k,t,kap=s.symbols('x y z k t kap');ii=s.I
w=-z*(z*z+144)/(z*z+16)
et=3*(z*z-48);Lt=16*(z-4)**2/(z*z+16)
f0=lambda x:x**4-8*x**3-16*x-4
As=lambda x,z:((z-4)*x+8)*(4*x+z+4)
Rs=lambda x,z:(z+16)*x**4+8*(z-4)*x**3-48*x*x+16*(z+4)*x-4*z+64
C=lambda k,x,y:(k*x-y*y)**2-f0(x)
check('quarter-turn source equation',zero(x**4*C(-ii*k,-2/x,(1+ii)*y/x)+4*C(k,x,y)))
check('quarter-turn parameter equation',zero(w.subs(z,-z)+w))
check('eta unchanged under quarter-turn',zero(et.subs(z,-z)-et))
check('Prym branch sextic covariance',zero(x**6*As(-2/x,-z)*Rs(-2/x,-z)+8*As(x,z)*Rs(x,z)))
check('Prym actual ordinate scalar',zero((2*(1+ii))**2-8*ii))
N=lambda z:s.Matrix([[-2*z,z-12],[2*z+24,2*z]])
J=s.Matrix([[0,1],[-2,0]])
check('actual RM intertwining matrix',N(-z)*J==J*N(z))
check('elliptic quotient differential multiplier',zero(s.diff(-2/x,x)/(2*ii/x**2)+ii))
# The inverse-matrix RR construction: t sign just permutes the singular
# coordinates; determinant -1 induces only the hyperelliptic sign on B.
Dswap=s.Matrix([[0,0,-1],[0,1,0],[-1,0,0]])
v1,v2,v3=s.symbols('v1 v2 v3');vs=s.Matrix([v1,v2,v3]);vv=Dswap*vs
mon=lambda vs:s.Matrix([vs[0]*vs[1],vs[1]**2+vs[0]*vs[2],vs[1]*vs[2]])
check('t-sign allowable cover coordinate map',mon(vv)==Dswap*mon(vs))
check('t-sign determinant is minus one',Dswap.det()==-1)
Fq=lambda z,t:x*x-(4+t)*x+z/2+2*(z-4)/t
Gq=lambda z,t:Fq(z,-t)
Fzero=z/2+2*(z-4)/t;Gzero=z/2-2*(z-4)/t
def modt(expr):
 num=s.fraction(s.cancel(expr))[0]
 return s.cancel(s.rem(num,t*t-Lt,t))==0
check('quadratic constant product',modt(Fzero*Gzero+4))
tprime=-t*(z+4)/(z-4)
check('source factor covariance F',modt(x*x*Fq(-z,tprime).subs(x,-2/x)-4*Fq(z,t)/Fzero))
check('source factor covariance G',modt(x*x*Gq(-z,tprime).subs(x,-2/x)-4*Gq(z,t)/Gzero))
c1=4/((1+ii)*Fzero);c3=4/((1+ii)*Gzero)
check('allowable-cover products scale compatibly',modt(c1*c3-2*ii))
check('allowable-cover determinant',modt(c1*c3*(1+ii)-2*ii*(1+ii)))
q1,q2,q3,X=s.symbols('q1 q2 q3 X')
check('RR quadratic-net parameter covariance',s.expand(4*q3-4*X*q2+X*X*q1-X*X*(q1+2*(-2/X)*q2+(-2/X)**2*q3))==0)
# The two previous honest sections transform in opposite i eigenspaces.
r1x=-144*z;r1y=108*k*(z*z+16)
r2x=-9216*z**3/(z*z+48)**2
r2y=-864*k*z*(z*z+16)*(z**4-32*z*z+2304)/(z*z+48)**3
for j,xx,yy,sgn in [(1,r1x,r1y,-1),(2,r2x,r2y,1)]:
 check(f'R{j} quarter-turn x',zero(xx.subs(z,-z)+xx))
 check(f'R{j} quarter-turn y',zero(yy.subs({z:-z,k:-ii*k},simultaneous=True)-sgn*ii*yy))
# Explicit birational elliptic quotient used for independent point summation.
vE=s.symbols('vE');XX=(vE+x*x-4*x)/2
YY=(vE+x*x-4*x-8)*(1-x/2)+10
check('fixed quartic-to-Weierstrass identity',zero(s.rem(s.together(YY*YY-XX**3-9*XX),vE*vE-f0(x),vE)))
# Finite specialization. No chosen point is identified with Q_e in these tests.
p=43;zz=2;kk=21
check('finite source parameter',(kk*kk*(zz*zz+16)+zz*(zz*zz+144))%p==0)
check('finite source smooth branch polynomial',(kk**4-432)%p!=0)
check('finite RM square root',(13**2-3*(zz*zz-48))%p==0)
cc,ec,bc,S1=count_shadow(p,kk,1,zz)
c2,e2,b2,S2=count_shadow(p,kk,2,zz)
check('source point counts', (cc,c2)==(44,2104))
check('elliptic point counts',(ec,e2)==(44,1936))
check('Prym point counts',(bc,b2)==(44,2018))
P=s.Symbol('P');fb=P**4+84*P**2+p*p
check('Prym Frobenius polynomial irreducible',s.Poly(fb,P).is_irreducible)
check('Prym Frobenius polynomial ordinary',84%p!=0)
check('Frobenius plus Verschiebung squares to two',zero(P*P*((P+p/P)**2-2)-fb))
# Independent direct plane point enumeration and group sum over F43.
F.p=43;Sdirect=None;points=[]
for xx in range(p):
 for yy in range(p):
  ee=(kk*xx-yy*yy)%p
  if (ee*ee-int(f0(xx)))%p:continue
  xa=(F(ee)+F(xx)**2-4*F(xx))/2
  ya=(F(ee)+F(xx)**2-4*F(xx)-8)*(1-F(xx)/2)+10
  check('direct image on E '+str((xx,yy)),ya*ya==xa**3+9*xa)
  Sdirect=add(Sdirect,(xa,ya));points.append([xx,yy,1])
for yy in range(p):
 if (yy**4-1)%p==0:
  # e/x²=-y²: the e=-x² branch has image (4,-10); the other is O.
  im=(F(4),F(-10)) if yy*yy%p==1 else None
  Sdirect=add(Sdirect,im);points.append([1,yy,0])
check('direct plane count agrees',len(points)==44)
check('independent projected point sums agree',Sdirect==S1)
check('actual point sum',(S1[0],S1[1])==(F(10),F(31)))
T=(F(4),F(-10))
check('infinity-difference point has order eleven',mul(11,T) is None and T is not None)
check('shadow point has order twenty-two',mul(22,S1) is None and mul(11,S1) is not None and mul(2,S1) is not None)
check('odd shadow survives powers-of-two normalization',mul(11,mul(4,S1)) is None and mul(4,S1) is not None)
check('canonical pushforward basepoint term killed',mul(22,T) is None)
# Hasse-Witt / Cartier agrees with explicit RM differential (up to the
# previously retained quadratic twist of the actual source Prym).
xf=s.Symbol('x');ff=s.Poly(kk*As(xf,zz)*Rs(xf,zz),xf,modulus=p)
hh=ff**((p-1)//2)
cart=s.Matrix([[int(hh.nth((r+1)*p-1-j))%p for r in range(2)] for j in range(2)])
emat=(-N(zz)*pow(13,-1,p)).applyfunc(lambda x:int(x)%p)
check('explicit Cartier equals RM differential',cart==emat)
check('Cartier square',(cart*cart).applyfunc(lambda x:int(x)%p)==2*s.eye(2))
eta=3*(zz*zz-48)%p
r1=(F(-144*zz)/eta,F(108*kk*(zz*zz+16))/(eta*13))
check('R1 comparison, not used to infer cycle equality',r1==S1)
res=dict(status='PASS',checks=checks,check_count=len(checks),
  point43=dict(z=zz,k=kk,kappa=13,source_counts=[cc,c2],elliptic_counts=[ec,e2],prym_counts=[bc,b2],
     FrobeniusP=str(fb),sum=pointstr(S1),sum_order=22,four_sum=pointstr(mul(4,S1)),four_sum_order=11,
     infinity_difference=pointstr(T),infinity_difference_order=11,cartier=[list(map(int,cart.row(j))) for j in range(2)],
     direct_source_points=points),
  geometric_scope='The note supplies descent, RR/Prym equivariance, Tate/Frobenius identification, the symmetric Poincare line formula and nonzero specialization proof. Tests alone do not identify Q_e or determine its rational coefficient.')
Path(__file__).with_name('front_results.json').write_text(json.dumps(res,indent=2)+'\n')
print(json.dumps(dict(status='PASS',checks=len(checks),shadow=pointstr(mul(4,S1)),odd_order=11)))
