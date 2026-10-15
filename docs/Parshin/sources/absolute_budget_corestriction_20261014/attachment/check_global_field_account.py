"""Exact algebra, Pocklington certificates and necessary field-cost tests.
No full number-field discriminant or numerical Arakelov score is computed.
"""
from pathlib import Path
import json,math
from fractions import Fraction
import sympy as s
import mpmath as mp
ROOT=Path(__file__).resolve().parent
mp.mp.dps=70
checks=[]
def ck(name,ok):
    if not bool(ok):raise AssertionError(name)
    checks.append(name)
q,k,w,X=s.symbols('q k w X')
N=4*(q-2)*(q+1)*(q*q+2*q+10)*(5*q*q-2*q+2)
D=(q*q+2)*(q*q+8*q-2)*(q**4-4*q**3+8*q*q+8*q+4)*(17*q**4+20*q**3-24*q*q-40*q+68)
p=q*q-10*q-2;hh=13*q**4-8*q**3+24*q*q+16*q+52;A=5*q*q-2*q+2
V2=7*q*q+8*q-8; V3=q**3+8*q*q+10*q+12;V4=q**4+2*q*q-4*q+2
V=V2*V3*V4
R0=(q-2)*p*V*hh
F=V*(q-2)**9*A**6/(D*p**3*hh**3)
U=(q-2)**4*A**3*k/(N*p**2*hh**2)
ck('F=R0*U^2 on the actual k-parameter cover',s.factor(F-R0*U**2)==s.factor(F*(N**2-k**2*D)/N**2))
B2=13783175*w*w-79509600*w-4368681216
B3=1649*w**3+73024*w*w-5136048*w+60466176
B4=5035825*w**4-314015840*w**3+7264941568*w*w-73569669120*w+279595597824
B=B2*B3*B4
P=N*N-w*D
r={a:s.factor(s.resultant(f,P,q)) for a,f in [('V',V),('q2',q-2),('A',A),('D',D),('p',p),('h',hh)]}
normF=s.cancel(r['V']*r['q2']**9*r['A']**6/(r['D']*r['p']**3*r['h']**3))
expected=-w**21*B/(2**104*3**54*(w*w-432)**9)
ck('independent exact resultant norm F',s.cancel(normF-expected)==0)
S=k**21/(2**52*3**27*(k**4-432)**5)
ck('norm square class -Delta*B(k^2)',s.cancel(expected.subs(w,k*k)+(k**4-432)*B.subs(w,k*k)*S**2)==0)
ck('contact polynomial degree nine in w',s.degree(B,w)==9)
ck('contact polynomial degree eighteen in k',s.degree(B.subs(w,k*k),k)==18)
ck('contact polynomial squarefree in k',s.gcd(B.subs(w,k*k),s.diff(B.subs(w,k*k),k))==1)
ck('contact support is disjoint from cusps and zero over Q',s.gcd(B,w*(w*w-432))==1)
ck('contact value at real cusp is nonzero',s.rem(B,w*w-432,w)!=0 and s.gcd(B,w*w-432)==1)
shift=s.expand((X-w/3)**3+w*(X-w/3)**2+144*(X-w/3)+16*w)
ck('depressed cubic controls tame inertia',s.expand(shift-(X**3-(w*w-432)*X/3+(2*w/27)*(w*w-432)))==0)
# Coefficient algebra for ordinary, not admissible, self-intersection.
H,L,h=s.symbols('H L h')
Ds=s.Rational(2,3)*H-L/6;Dt=s.Rational(3,4)*H-L/24
Ts=4*H-4*(Ds+4*L/9);Tt=4*H-4*(Dt+L/9)
ck('source absolute field-free leading expression',s.expand(Ts-(4*H/3-10*L/9))==0)
ck('target absolute field-free leading expression',s.expand(Tt-(H-5*L/18))==0)
ck('relative gain agrees with prior coefficient',s.expand(Tt-Ts+H/3-5*L/6)==0)
ck('source exponent-two slope -8/9',s.expand(Ts.subs(L,2*H))==-8*H/9)
ck('target exponent-two slope 4/9',s.expand(Tt.subs(L,2*H))==4*H/9)
ck('maximum field-budget slope 4/27',s.Rational(4,9)/3==s.Rational(4,27))
C3,BB,SS=s.symbols('C3 BB SS')
expr=Tt-2*C3-BB/8
ck('field norm lower bound score coefficient',s.expand(expr.subs({L:2*H,BB:18*H-2*SS})-(-65*H/36+SS/4-2*C3))==0)
ck('squarepart necessary slope 65/9 plus 8 cusp support',4*s.Rational(65,36)==s.Rational(65,9))
ck('compressed cusp necessary slope 2/9',s.Rational(4,9)/2==s.Rational(2,9))
# Universal finite parity checks: weighted norm parity is no larger than
# the weighted sum of the odd orders. This is a combinatorial control,
# not a construction of number fields or a substitute for the written proof.
import itertools
for vals in itertools.product(range(5),repeat=3):
 for fs in itertools.product(range(1,4),repeat=3):
  assert sum(f*(a%2) for f,a in zip(fs,vals)) >= sum(f*a for f,a in zip(fs,vals))%2
ck('3375 weighted norm-parity controls',True)
# Verify primality using only trial division and recursive Pocklington.
certs=json.loads((ROOT/'prime_certificates.json').read_text())['certificates']
seen=set()
def prime(n):
 n=int(n)
 if n in seen:return True
 c=certs.get(str(n))
 if not c:return False
 if c['kind']=='trial':
  ok=n>=2 and all(n%d for d in range(2,math.isqrt(n)+1))
 else:
  fs={int(q):int(e) for q,e in c['factors'].items()}
  prod=math.prod(q**e for q,e in fs.items())
  ok=(prod*int(c['remainder'])==n-1 and prod*prod>n)
  for pp,e in fs.items():
   a=int(c['witnesses'][str(pp)])
   ok=ok and e>0 and prime(pp) and pow(a,n-1,n)==1 and math.gcd(pow(a,(n-1)//pp,n)-1,n)==1
 if ok:seen.add(n)
 return ok
for n in certs:ck('primality certificate '+n,prime(n))

rows=[]
for idx,u,v in [(7,11686,53277),(9,57571,262467),(10,16352,74549),(11,878561,4005372),(13,7299991,33280762), (20,12819628558,58444867531), (40,1205617652931049708492673,5496427895691167343614226), (60,287520438581460736395299915235881461,1310809737530344931547608744418055992), (80,872415692980827848797656719357816860908993732,3977355457495779504475949705452454128557238189)]:
 x=v*v;y=u*u
 bvals=[13783175*x*x-79509600*x*y-4368681216*y*y,
 1649*x**3+73024*x*x*y-5136048*x*y*y+60466176*y**3,
 5035825*x**4-314015840*x**3*y+7264941568*x*x*y*y-73569669120*x*y**3+279595597824*y**4]
 delta=v**4-432*u**4;btotal=math.prod(bvals)
 ck(f'primitive/full-orbit congruences row {idx}',math.gcd(u,v)==1 and (v-2*u)%5==0 and (v-u)%19==0 and u%5 and u%19)
 known=set();complete=[]
 for t,val in zip([0,2,3,4],[delta]+bvals):
  path=ROOT/f'factor_{u}_{v}_{t}.json'
  if not path.exists():
   complete.append(False);continue
  data=json.loads(path.read_text())
  ff={int(p):int(e) for p,e in data['factors'].items()}
  ck(f'exact factor product row {idx} factor {t}',math.prod(p**e for p,e in ff.items())==abs(val))
  complete.append(all(prime(p) for p in ff))
  if t==0:
   cusp=math.prod(p for p,e in ff.items() if p>=5 and e%3 and prime(p))
   ck(f'nontrivial certified cusp inertia witness row {idx}',cusp>1)
  else:known.update(p for p in ff if prime(p))
 bprimes={}
 for p0 in sorted(known):
  if p0<5 or delta%p0==0:continue
  m=0;n=abs(btotal)
  while n%p0==0:m+=1;n//=p0
  if m%2:bprimes[p0]=m
 prodB=math.prod(bprimes)
 lh=mp.log(v);ell=4*mp.log(u)-mp.log(abs(delta))
 costC=mp.mpf(2)/3*mp.log(cusp);costB=mp.log(prodB)/24;cost=costC+costB
 target=lh-mp.mpf(5)/18*ell;relative=-lh/3+mp.mpf(5)/6*ell
 # Entirely integral sign certificate for the COSTED MAIN EXPRESSION ONLY.
 cert_sign=(v**72*abs(delta)**20 < u**80*cusp**144*prodB**9)
 ck(f'negative costed main expression row {idx}',cert_sign)
 rows.append({'index':idx,'u':str(u),'v':str(v),'Delta':str(delta),
 'B_factors':[str(b) for b in bvals], 'cusp_factorization_complete':complete[0], 'B_factorizations_complete':complete[1:],
 'cusp_support_product':str(cusp),'certified_odd_contact_primes':{str(p):m for p,m in bprimes.items()},
 'certified_odd_contact_product':str(prodB),
 'height':str(lh),'cusp_proximity':str(ell),'relative_gain_main':str(relative),
 'target_fieldfree_main':str(target),'coefficient_field_cost_lower':str(costC),
 'reconstruction_increment_lower':str(costB),'specified_field_cost_lower':str(cost),
 'target_main_minus_certified_field_cost':str(target-3*cost),
 'exact_negative_main_certificate':cert_sign,'full_BMY_score':None})
print(json.dumps({'check_groups':len(checks),'rows':[{k:r[k] for k in ['index','height','relative_gain_main','target_fieldfree_main','specified_field_cost_lower','target_main_minus_certified_field_cost']} for r in rows]},indent=2))
out={'check_groups':len(checks),'checks':checks,'prime_certificates_verified':len(seen),
 'rows':rows,'scope':'Mandatory field-cost lower bounds for the specified full-orbit L-based reconstruction. Incomplete factorization cofactors are omitted, never assumed squarefree or prime. The negative sign concerns only the displayed main expression; no finite Arakelov error constant or complete BMY score is certified.'}
(ROOT/'field_account_results.json').write_text(json.dumps(out,indent=2))
