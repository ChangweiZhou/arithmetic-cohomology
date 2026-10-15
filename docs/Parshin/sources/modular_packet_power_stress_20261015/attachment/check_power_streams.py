"""Power-constrained global cusp approximants and conservative field-cost tests.
No complete Arakelov score is assigned. Full-orbit/moduli witnesses are retained.
"""
from pathlib import Path
from fractions import Fraction as F
from math import gcd,isqrt,prod
from decimal import Decimal as DD,getcontext
import json,sys
import sympy as s
from sympy.ntheory.modular import crt
ROOT=Path(__file__).parent
sys.set_int_max_str_digits(0);getcontext().prec=70
checks=[]
def ck(n,b):
 assert bool(b),n
 checks.append(n)
def ordp(n,p):
 n=abs(n);e=0
 assert n
 while n%p==0:e+=1;n//=p
 return e
x=s.symbols('x')
ck('square/fourth-power orbit cubic at 5',s.Poly(x**3+x*x+144*x+16,x,modulus=5).is_irreducible)
ck('orbit cubic simple root 15 at 19',(15**3+15**2+144*15+16)%19==0 and (3*15**2+2*15+144)%19!=0)
ck('orbit Prym quartic at 19',s.Poly(31*x**4+88*x**3-48*x*x+304*x+4,x,modulus=19).is_irreducible)
# Use the previous row-7 geometric moduli witness at p31, but k -> -k.
p31=31**2
oldk=53277*pow(11686,-1,p31)%p31
want=(-oldk)%p31

def target_residue(power,force_cube=False):
 roots=[a for a in range(1,p31) if pow(a,power,p31)==want]
 ck(f'power {power} contact residue has a root mod31^2',bool(roots))
 mods=[5,19,p31];vals=[1,1,roots[0]]
 if force_cube:
  p=229
  rt=next(a for a in range(1,p) if pow(a,4*power,p)==432%p)
  mod=p
  for j in range(1,4):
   rt+= ((-(pow(rt,4*power)-432)//mod)*pow((4*power)*pow(rt,4*power-1,p),-1,p)%p)*mod
   mod*=p
   ck(f'power {power} cusp root lift {j}',(pow(rt,4*power)-432)%mod==0)
  rt=(rt+p**3)%p**4
  ck(f'power {power} forced cusp order three',ordp(pow(rt,4*power)-432,p)==3)
  mods.append(p**4);vals.append(rt)
 r,M=crt(mods,vals);return int(r),int(M)

# Deterministic small-prime sieve; all used primes are independently trial verified.
limit=50000
mask=bytearray(b'\x01')*(limit+1);mask[:2]=b'\x00\x00'
for p in range(2,isqrt(limit)+1):
 if mask[p]:mask[p*p:limit+1:p]=b'\x00'*(((limit-p*p)//p)+1)
primes=[p for p in range(5,limit+1) if mask[p]]
chartS={2,3,5,7,13,17,23,97,457}
proof_primes=set()

def account(u,v,delta,B):
 cs=[];new=[];bs=[]
 for p in primes:
  if delta%p==0:
   n=ordp(delta,p)
   if n%3:cs.append((p,n));proof_primes.add(p)
   if n%2 and p not in chartS:new.append((p,n));proof_primes.add(p)
  elif u%p and v%p and B%p==0:
   n=ordp(B,p)
   if n%2:bs.append((p,n));proof_primes.add(p)
 C=prod(p for p,n in cs);A=prod(p**gcd(3,n) for p,n in new);BP=prod(p for p,n in bs)
 lower=DD(2)/3*DD(C).ln()+DD(A).ln()/24+DD(BP).ln()/24
 # For these power parameters Vodd=0 at every prime.
 return C,A,BP,lower,cs,new,bs

def run(power,indices,force_cube=False):
 residue,M=target_residue(power,force_cube)
 base=10**700
 root=int(s.integer_nthroot(432*base**(4*power),4*power)[0])
 alo=F(root,base);ahi=F(root+1,base)
 ck(f'power {power} exact cusp-root enclosure {force_cube}',alo**(4*power)<432<ahi**(4*power))
 lo,hi=alo,ahi
 pm,pc=0,1;qm,qc=1,0;out=[]
 for j in range(max(indices)+1):
  a=lo.numerator//lo.denominator;b=hi.numerator//hi.denominator
  ck(f'power {power} CF digit {j}, force={force_cube}',a==b)
  pn=a*pc+pm;qn=a*qc+qm
  lo,hi=1/(hi-a),1/(lo-a)
  if j in indices:
   det=pn*qc-pc*qn
   ck(f'power {power} determinant {j}',abs(det)==1)
   A=((residue*qc-pc)*det)%M or M
   B=((pn-residue*qn)*det)%M or M
   S=A*pn+B*pc;T=A*qn+B*qc
   g=gcd(S,T);S//=g;T//=g
   u=T**power;v=S**power;delta=v**4-432*u**4
   wv=v*v;wu=u*u
   BF=[13783175*wv**2-79509600*wv*wu-4368681216*wu**2,
       1649*wv**3+73024*wv**2*wu-5136048*wv*wu**2+60466176*wu**3,
       5035825*wv**4-314015840*wv**3*wu+7264941568*wv**2*wu**2-73569669120*wv*wu**3+279595597824*wu**4]
   contact=prod(BF)
   ck(f'power {power} row {j} primitive exact parameter',gcd(S,T)==gcd(u,v)==1 and S>T>0 and delta and contact)
   ck(f'power {power} row {j} prescribed rational residue',gcd(T,M)==1 and S*pow(T,-1,M)%M==residue)
   ck(f'power {power} row {j} full orbit',v*pow(u,-1,5)%5==1 and v*pow(u,-1,19)%19==1)
   ck(f'power {power} row {j} prior moduli witness persists',v*pow(u,-1,p31)%p31==want and ordp(contact,31)==1)
   err=max(abs(F(S,T)-alo),abs(F(S,T)-ahi))
   ck(f'power {power} row {j} rational approximation bound',err*T*T<=4*M*M)
   ck(f'power {power} row {j} v is globally an even power',isqrt(v)**2==v)
   if force_cube:
    ck(f'power {power} row {j} cusp exponent three at229',ordp(delta,229)==3)
    ck(f'power {power} row {j} no contact overlap at229',contact%229!=0)
   H=DD(v).ln();L=4*DD(u).ln()-DD(abs(delta)).ln();main=-H/3+5*L/6
   positive=abs(delta)**5*v*v<u**20
   C,Codd,BP,lower,cs,ns,bs=account(u,v,delta,contact)
   costed=H-DD(5)/18*L-3*lower
   # Exact sign control with the extra Codd/24 cost.
   sign_left=v**72*abs(delta)**20
   sign_right=u**80*C**144*Codd**9*BP**9
   ck(f'power {power} row {j} diagnostic sign consistency',(costed<0)==(sign_left<sign_right))
   out.append({'power':power,'index':j,'M':str(M),'S':str(S),'T':str(T),'u':str(u),'v':str(v),'Delta':str(delta),
    'H':str(H),'L_over_H':str(L/H),'relative_main_over_H':str(main/H),'relative_main_positive_exact':positive,
    'Vodd_exact':0,'cube_blind_control':force_cube,'cusp_primes':cs,'additional_odd_cusp_primes':ns,'unit_contact_primes':bs,
    'C3_product':str(C),'new_odd_cusp_weighted_product':str(Codd),'O2_product':str(BP),
    'mandatory_partial_discriminant':str(lower),'target_costed_main':str(costed),
    'costed_main_negative_exact':sign_left<sign_right,'complete_score':None,'unknown_cofactors':'omitted; no squarefreeness or primality claimed'})
  pm,pc=pc,pn;qm,qc=qc,qn
 return out
rows=run(2,[20,30,40,50,60,70])+run(4,[30,40,50,60,70,80])+run(4,[180],True)
for p in sorted(proof_primes):ck(f'used prime {p}',p>=2 and all(p%d for d in range(2,isqrt(p)+1)))
result={'checks':checks,'prime_trial_certificates':sorted(proof_primes),'rows':rows,
'scope':'All entries are actual rational parameters, with full-orbit and prior p31 moduli-type witnesses. The strengthened cost uses the previous chart set S; effective Arakelov constants and other discriminant contributions are not evaluated. A nonnegative costed expression from partial factorization is unresolved, never an admission.'}
(ROOT/'power_stream_results.json').write_text(json.dumps(result,indent=2))
print(json.dumps({'checks':len(checks),'parameters':len(rows),'positive_relative_main':sum(a['relative_main_positive_exact'] for a in rows),'negative_costed_main':sum(a['costed_main_negative_exact'] for a in rows),'rows':[{k:a[k] for k in ['power','index','H','L_over_H','relative_main_positive_exact','target_costed_main','cube_blind_control']} for a in rows]},indent=2))
