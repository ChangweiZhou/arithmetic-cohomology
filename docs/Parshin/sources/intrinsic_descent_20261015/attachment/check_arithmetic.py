"""Certified lower-support and main-term tests, not complete Arakelov scores."""
from pathlib import Path
from decimal import Decimal as D, getcontext
import json, math
ROOT=Path(__file__).resolve().parent
getcontext().prec=60
inputs=ROOT/'inputs'
certs=json.loads((inputs/'prime_certificates.json').read_text())['certificates']
seen=set();labels=[]
def ck(name,ok):
 assert bool(ok),name
 labels.append(name)
def prime(n):
 n=int(n)
 if n in seen:return True
 if n<10000:
  ok=n>=2 and all(n%d for d in range(2,math.isqrt(n)+1))
 else:
  c=certs.get(str(n))
  if not c:return False
  if c['kind']=='trial':ok=n>=2 and all(n%d for d in range(2,math.isqrt(n)+1))
  else:
   fs={int(q):int(e) for q,e in c['factors'].items()};F=math.prod(q**e for q,e in fs.items())
   ok=F*int(c['remainder'])==n-1 and F*F>n
   for q,e in fs.items():
    a=int(c['witnesses'][str(q)])
    ok=ok and e>0 and prime(q) and pow(a,n-1,n)==1 and math.gcd(pow(a,(n-1)//q,n)-1,n)==1
 if ok:seen.add(n)
 return ok

def order(n,p):
 n=abs(n);m=0
 assert n
 while n%p==0:m+=1;n//=p
 return m
rows=json.loads((inputs/'field_account_results.json').read_text())['rows']
probes={x['row']:x for x in json.loads((ROOT/'local_moduli_results.json').read_text())}
out=[]
for r in rows:
 idx=r['index'];u,v=int(r['u']),int(r['v']);delta=v**4-432*u**4
 ck(f'row {idx}: primitive parameter and full-orbit residues',math.gcd(u,v)==1 and u%5 and u%19 and (v-2*u)%5==0 and (v-u)%19==0)
 x,y=v*v,u*u
 vals=[13783175*x*x-79509600*x*y-4368681216*y*y,
       1649*x**3+73024*x*x*y-5136048*x*y*y+60466176*y**3,
       5035825*x**4-314015840*x**3*y+7264941568*x*x*y*y-73569669120*x*y**3+279595597824*y**4]
 ck(f'row {idx}: actual homogeneous contact factors',vals==[int(t) for t in r['B_factors']])
 Bval=math.prod(vals)
 factors=json.loads((inputs/f'factor_{u}_{v}_0.json').read_text())['factors']
 ck(f'row {idx}: cusp factor-cofactor product',math.prod(int(p)**int(e) for p,e in factors.items())==abs(delta))
 cp=[]
 for p,e in factors.items():
  p,e=int(p),int(e)
  if p>=5 and e%3 and prime(p):
   ck(f'row {idx}: exact noncube valuation {p}',order(delta,p)==e);cp.append(p)
 C=math.prod(cp)
 ck(f'row {idx}: prior certified cusp support retained',C==int(r['cusp_support_product']))
 bps={int(p):int(e) for p,e in r['certified_odd_contact_primes'].items() if u%int(p) and v%int(p) and delta%int(p)}
 newp=int(probes[idx]['p']);bps[newp]=order(Bval,newp)
 for p,e in bps.items():
  ck(f'row {idx}: certified unit-locus odd contact {p}',prime(p) and p>=5 and e%2 and order(Bval,p)==e and (u*v*delta)%p!=0)
 BP=math.prod(bps)
 ck(f'row {idx}: exact negative costed main expression',v**72*abs(delta)**20<u**80*C**144*BP**9)
 H=D(v).ln();L=4*D(u).ln()-D(abs(delta)).ln()
 lower=D(2)/3*D(C).ln()+D(BP).ln()/24
 main=H-D(5)/18*L-3*lower
 out.append({'row':idx,'u':str(u),'v':str(v),'moduli_witness_prime':newp,
  'cusp_support_product':str(C),'unit_contact_support_product':str(BP),
  'certified_unit_contact_primes':{str(p):e for p,e in sorted(bps.items())},
  'stable_field_discriminant_lower_diagnostic':str(lower),
  'target_main_minus_three_lower_diagnostic':str(main),
  'exact_main_sign':'negative','full_Arakelov_score':None})
# Small arithmetic used in the universal different proof; these are controls,
# not substitutes for the written completion/tower argument.
for e in range(2,100,2):ck(f'even ramification {e}',2*(e-1)>=e)
for e in range(3,100,3):ck(f'cubic ramification {e}',3*(e-1)>=2*e)
(ROOT/'arithmetic_results.json').write_text(json.dumps({'checks':labels,'primes_proved':len(seen),'rows':out},indent=2))
print(json.dumps({'arithmetic_checks':len(labels),'parameters':len(out),'verified_recursive_primes':len(seen),'rows':[(r['row'],r['stable_field_discriminant_lower_diagnostic'],r['target_main_minus_three_lower_diagnostic']) for r in out]},indent=2))
