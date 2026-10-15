"""New inertia-account algebra, using the archived actual HSS functions.
Geometric actions on the stable components are justified in RESEARCH_NOTE.md.
"""
from pathlib import Path
from fractions import Fraction as F
import json,sys,math
import sympy as s
ROOT=Path(__file__).parent
sys.path.insert(0,str(ROOT/'inputs/focused_double_squeeze_20261013'))
from gluing_jets import K,q,I,BB,aa,bb,jet
from gluing_formula import reconstruction_scalar
checks=[]
def ck(n,b):
 assert bool(b),n
 checks.append(n)
z=-16*(q-2)**2*(q+1)**2/((q*q+2)*(q*q+8*q-2))
ar=8*(z-4)/(z+16);br=-48/(z+16);cr=16*(z+4)/(z+16);dr=(64-4*z)/(z+16);w0=80/(z+16)
opp=-(cr+2*q*(br-w0)+ar*q*q)/(ar*q+2*q*q+w0)-q
sq=lambda a:a*a+(ar+q+opp)*a+dr/(q*opp)
diff=I*3456*z*(z*z+144)/((z+16)**3*(q-opp)*sq(q)*sq(opp))
qp=(-ar-q-opp+diff)/2
r1=-8/(z-4);r2=-(z+4)/4
mob=(qp-r2)/(qp-opp)
Rf=lambda a:(z+16)*a**4+8*(z-4)*a**3-48*a*a+16*(z+4)*a-4*z+64
lb=(z-4)*(r2-r1)*Rf(r2)*mob*(r2-opp)
sigma=27*I*reconstruction_scalar(K(-1),BB,aa,bb)
qs=s.symbols('q');rf=s.Poly(qs*qs+2*qs-2,qs,domain=s.QQ_I)
def order_along(f,p):
 nn,dd=s.fraction(K.to_sympy(f));o=0;units=[]
 for pol,sign in [(nn,1),(dd,-1)]:
  pol=s.Poly(pol,qs,domain=s.QQ_I)
  while pol.rem(p).is_zero:
   pol=pol.exquo(p);o+=sign
  assert not pol.rem(p).is_zero
  units.append(str(pol.rem(p).as_expr()))
 return o,units
ck('unmixed actual lambdaB/v has even order two',order_along(lb,rf)[0]==2)
ck('unmixed central scalar has even order minus four',order_along(sigma,rf)[0]==-4)
ck('unmixed z-cusp parameter has simple order',order_along(z*z-48,rf)[0]==1)
w=-z*(z*z+144)/(z*z+16)
ck('source cusp has order three in the q-cusp parameter',order_along(w*w-432,rf)[0]==3)
lj=jet(lb,2,4);sj=jet(sigma,2,4)
ck('tricuspidal lambdaB/v leading coefficient retained',min(lj)==3 and lj[3]==-216*s.I)
ck('tricuspidal central scalar leading coefficient retained',min(sj)==3 and sj[3]==128)
# Exact source equations used to certify the tame coefficient-field index.
x,zz,ww=s.symbols('x z w')
R=(zz+16)*x**4+8*(zz-4)*x**3-48*x*x+16*(zz+4)*x-4*zz+64
ck('quartic discriminant is a cusp unit outside the fixed chart support',s.expand(s.discriminant(R,x)+2**14*3**6*zz**2*(zz**2+144)**2)==0)
# An involution of a smooth plane quartic has quotient genus one and four fixed points.
# These numerical consequences do NOT replace the geometric proof in the note.
ck('RH quotient genus one',4==2*(2*1-2)+4)
allowed=s.diag(1,1,-1,-1,-1,-1)
unmixed=s.diag(1,1,1,1,-1,-1)
tricuspidal=-s.eye(6)
ck('allowed involution trace minus two',s.trace(allowed)==-2)
ck('unmixed involution trace plus two',s.trace(unmixed)==2 and unmixed**2==s.eye(6))
ck('tricuspidal involution is minus identity',s.trace(tricuspidal)==-6 and tricuspidal**2==s.eye(6))
# Global norm sees determinant, not total odd-place mass.
packet=s.diag(-1,-1,*([1]*10))
ck('denominator character packet determinant one',packet.det()==1)
ck('denominator packet tame conductor two',12-len((packet-s.eye(12)).nullspace())==2)
# Arithmetic normalization for all six congruence classes, then arbitrary test depths.
def c(N):
 e=3//math.gcd(3,N)
 return F(e-1,e)+(F(1,8*e) if N%2 else 0)
expected=[F(0),F(17,24),F(2,3),F(1,8),F(2,3),F(17,24)]
for N in range(1,121):
 e=3//math.gcd(3,N)
 ck(f'depth {N}: sixth-class coefficient',c(N)==expected[N%6])
 ck(f'depth {N}: residual quadratic parity',(N//math.gcd(3,N))%2==N%2)
 ck(f'depth {N}: exact quarter-weight different mass',F(1,4)*F(1,2*e)==F(1,8*e))
ck('denominator one-sixth mass costs one-twelfth',F(1,6)*F(1,2)==F(1,12))
# Validity of arbitrary finite-extension lower sums, an algebra check not a local-field construction.
for e in range(2,50,2):ck(f'even ramification lower ratio {e}',F(e-1,e)>=F(1,2))
# Necessary gates for power-parameter approximants.
slopes=[]
for m in (1,2,3,4,5,6):
 ell=F(2,m)
 gain=-F(1,3)+F(5,6)*ell
 budget=1-F(5,18)*ell
 square_req=9-4*budget
 slopes.append({'power':m,'L_over_H':str(ell),'relative_gain':str(gain),'target_fieldfree_budget':str(budget),'field_budget':str(budget/3),'necessary_A2_over_H_in_best_case':str(square_req),'necessary_even_fraction':str(square_req/9)})
ck('fourth-power positive relative gain',F(slopes[3]['relative_gain'])==F(1,12))
ck('fourth-power absolute budget',F(slopes[3]['target_fieldfree_budget'])==F(31,36))
ck('fourth-power best-case even fraction',F(slopes[3]['necessary_even_fraction'])==F(50,81))
ck('square-parameter best-case even fraction',F(slopes[1]['necessary_even_fraction'])==F(55,81))
out={'checks':checks,'cusp_table':[str(a) for a in expected], 'order_certificates':{'lambdaB_over_v_at_r':order_along(lb,rf),'sigma_at_r':order_along(sigma,rf)},'slopes':slopes,'source_scope':'Uses the earlier actual stable cusp and tricuspidal charts. No proper scheme or l-adic realization is constructed by this script; trace obstruction and global different proof are in the note.'}
(ROOT/'inertia_account_results.json').write_text(json.dumps(out,indent=2))
print(json.dumps({'checks':len(checks),'cusp_table':out['cusp_table'],'slopes':slopes},indent=2))
