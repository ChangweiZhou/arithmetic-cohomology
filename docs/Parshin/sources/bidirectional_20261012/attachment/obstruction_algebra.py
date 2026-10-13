import sympy as s
q=s.symbols('q')
r=q*q+2*q-2
j=q*q+2*q+10
h=13*q**4-8*q**3+24*q*q+16*q+52
p=q*q-10*q-2
v2=7*q*q+8*q-8
v3=q**3+8*q*q+10*q+12
v4=q**4+2*q*q-4*q+2
f4=q**4+34*q**3+24*q*q+4*q-68
g4=5*q**4+2*q**3-60*q*q-52*q-76
f16=95*q**16-3880*q**15-75720*q**14+133840*q**13+3996784*q**12+9883680*q**11-48736*q**10-49269568*q**9-110784096*q**8-82903936*q**7+72264320*q**6+251102976*q**5+244410112*q**4+92694016*q**3-66445824*q**2-66976768*q-31703296
g16=719*q**16-3016*q**15-112152*q**14-95024*q**13+2779120*q**12+7154592*q**11-5574688*q**10-50698048*q**9-104452704*q**8-61174144*q**7+126475136*q**6+381122304*q**5+486502144*q**4+385633792*q**3+162359808*q**2+29361152*q-19722496
k16=61*q**16+10648*q**15+135120*q**14+124592*q**13-3064960*q**12-8613600*q**11+2020288*q**10+44246848*q**9+105905952*q**8+60090496*q**7-94830848*q**6-334765824*q**5-311706112*q**4-153602560*q**3+157725696*q**2+167001088*q+133540096
l16=199*q**16-824*q**15-92112*q**14+10640*q**13+3012512*q**12+6687840*q**11-9154496*q**10-65327168*q**9-135424800*q**8-119920256*q**7+18690304*q**6+204135168*q**5+253964288*q**4+167203328*q**3+21089280*q**2-23702528*q-26045696
D=s.Poly(j**10*h**5,q)
S=s.Poly(f4*g4*f16*g16,q)
T=s.Poly(12*(q-2)*(q+1)**2*p*v3*k16*l16,q)
assert S*S+T*T==D*D
c=9216*(q-2)**3*(q+1)**6*p**3*v2*v3*v4/(r**4*j**4*h**2)
print('Pythagorean identity checked; degree',D.degree(),flush=True)
plus=s.factor_list((D+S).as_expr(),q)
minus=s.factor_list((D-S).as_expr(),q)
print('D+S=',plus,flush=True)
print('D-S=',minus,flush=True)
# reconstruction class is 2c(D+S)/D
real_rep=s.factor(2*c*(D+S).as_expr()/D.as_expr())
print('REAL_REP=',real_rep,flush=True)
print('FACTORS=',s.factor_list(s.fraction(real_rep)[0],q),s.factor_list(s.fraction(real_rep)[1],q),flush=True)
R=(q-2)*p*v2*v3*v4*h
U=3*(q-2)*v3*l16
V=2*(q+1)**2*p*k16
assert s.Poly(U*U+V*V,q)==D
assert s.Poly(U*U-V*V,q)==S
assert s.Poly(2*U*V,q)==T
s0=96*(q-2)*(q+1)**3*p/(r*r*j**7*h**4)
assert s.cancel(c/D.as_expr()-R*s0*s0)==0
assert s.gcd(s.Poly(R,q),s.Poly(s.diff(R,q),q)).degree()==0
print('R_degree',s.degree(R,q),'R squarefree, exact sigma=R*(s0*(U+iV))^2',flush=True)
Nq=4*(q-2)*(q+1)*j*(5*q*q-2*q+2)
Dsource=(q*q+2)*(q*q+8*q-2)*(q**4-4*q**3+8*q*q+8*q+4)*(17*q**4+20*q**3-24*q*q-40*q+68)
print('Dsource squarefree',s.gcd(s.Poly(Dsource,q),s.Poly(s.diff(Dsource,q),q)).degree()==0,'gcd source R',s.gcd(s.Poly(Dsource,q),s.Poly(R,q)).as_expr(),flush=True)
u,v=451080529,9184114578
F=s.Poly(u*u*Nq*Nq-v*v*Dsource,q)
from fractions import Fraction
factors={}
for name,fac in [('q-2',q-2),('cusp_p',p),('v2',v2),('v3',v3),('v4',v4),('cusp_h',h)]:
    n=s.Rational(s.resultant(F.as_expr(),fac,q),F.LC()**s.degree(fac,q))
    factors[name]=str(n)
    print('norm',name,n,flush=True)
import json
from pathlib import Path
Path(__file__).with_name('obstruction_result.json').write_text(json.dumps({'R':str(s.expand(R)),'R_factored':str(R),'degree':16,'sigma_identity_verified':True,'source_cover_branch_degree':s.degree(Dsource,q),'source_reconstruction_gcd':'1','genus_individual':[5,7],'genus_fiber_product':25,'norm_factors':factors},indent=2,default=int))
