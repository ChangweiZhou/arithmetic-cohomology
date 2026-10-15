from pathlib import Path
import json,sys,math
from decimal import Decimal as D,getcontext
import sympy as s
R=Path(__file__).parent
old=R/'inputs/intrinsic_evaluator'
sys.path.insert(0,str(old))
# Load the prior exact evaluator functions without executing its old nine-row loop.
text=(old/'check_moduli.py').read_text().split('\nj=json.loads')[0]
ns={'__file__':str(old/'check_moduli.py')};exec(compile(text,str(old/'check_moduli.py'),'exec'),ns)
check_one=ns['check_one'];getcontext().prec=70
rows=json.loads((R/'small_candidates.json').read_text())
ans=[];checks=[]
def ck(label,b):
 assert bool(b),label
 checks.append(label)
def ordp(n,p):
 n=abs(n);e=0
 while n%p==0:e+=1;n//=p
 return e
control31=check_one({'index':'fixed-31-control','u':11686,'v':53277},31)
ck('fixed 31 moduli control: one hyperelliptic and eleven plane quartics',control31 is not None)
for pr in json.loads((R/'power_stream_results.json').read_text())['rows']:
 ku=int(pr['v'])*pow(int(pr['u']),-1,31)%31
 ck(f"power {pr['power']} index {pr['index']}: same geometric 31 control",ku*ku%31==(53277*pow(11686,-1,31))**2%31)
for idx in [7,9,10]:
 row=next(x for x in rows if x['index']==idx)
 u,v=int(row['u']),int(row['v']);delta=int(row['Delta'])
 ck(f'row{idx}: primitive source identity',math.gcd(u,v)==1 and delta==v**4-432*u**4)
 ck(f'row{idx}: full-orbit residues',v*pow(u,-1,5)%5==1 and v*pow(u,-1,19)%19==1)
 ck(f'row{idx}: actual square parameter',u==int(row['T'])**2 and v==int(row['S'])**2)
 x,y=v*v,u*u
 BF=[13783175*x*x-79509600*x*y-4368681216*y*y,
 1649*x**3+73024*x*x*y-5136048*x*y*y+60466176*y**3,
 5035825*x**4-314015840*x**3*y+7264941568*x*x*y*y-73569669120*x*y**3+279595597824*y**4]
 B=math.prod(BF)
 witness=None
 for p in s.primerange(5,1500):
  if u%p and v%p and delta%p and B%p==0:
   probe=check_one(row,p)
   if probe is not None and ordp(B,p)==1:witness=probe;break
 ck(f'row{idx}: direct moduli witness found',witness is not None)
 factors=json.loads((R/f'partial_small_{idx}.json').read_text())['factors']
 ck(f'row{idx}: exact cusp factor-cofactor product',math.prod(int(p)**n for p,n in factors.items())==abs(delta))
 ps=[];oddps=[]
 excluded={2,3,5,7,13,17,23,97,457}
 for pp,e in factors.items():
  p=int(pp)
  if p<=100000 and p>=5:
   ck(f'row{idx}: prime{p}',all(p%d for d in range(2,math.isqrt(p)+1)))
   ck(f'row{idx}: exact exponent {p}',ordp(delta,p)==e)
   if e%3:ps.append(p)
   if e%2 and p not in excluded:oddps.append((p,math.gcd(e,3)))
 C=math.prod(ps);O=math.prod(p**e for p,e in oddps);bp=int(witness['p'])
 ck(f'row{idx}: contact witness prime {bp}',bp>=2 and all(bp%d for d in range(2,math.isqrt(bp)+1)))
 ck(f'row{idx}: contact witness unit and order one',(u*v*delta)%bp and ordp(B,bp)==1)
 ck(f'row{idx}: positive relative main',abs(delta)**5*v*v<u**20)
 ck(f'row{idx}: zero denominator odd part',math.isqrt(v)**2==v)
 ck(f'row{idx}: negative costed main exact',v**72*abs(delta)**20 < u**80*C**144*O**9*bp**9)
 H=D(v).ln();L=4*D(u).ln()-D(abs(delta)).ln();cost=D(2)/3*D(C).ln()+D(O).ln()/24+D(bp).ln()/24
 ans.append({'row':row,'moduli_witness':witness,'cusp_certified_primes':ps,'new_odd_cusp_support':oddps,'O2_witness':bp,
 'mandatory_partial_discriminant':str(cost),'relative_main':str(-H/3+5*L/6),'target_costed_main':str(H-D(5)/18*L-3*cost),
 'full_BMY_score':None,'factorizations_complete':False})
 print(idx,bp,witness['root'],str(cost),str(H-D(5)/18*L-3*cost),flush=True)
(R/'small_stress_results.json').write_text(json.dumps({'checks':checks,'fixed_moduli_control31':control31,'rows':ans},indent=2))
