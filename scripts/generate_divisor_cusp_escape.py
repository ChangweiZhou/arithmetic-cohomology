#!/usr/bin/env python3
"""Generate rational polynomial certificates, with exact Bezout witnesses.
SymPy generates witnesses. Lean checks the resulting characteristic-zero
identities independently with ring/linear_combination; SymPy is not an axiom.
"""
from pathlib import Path
import sympy as s,json,runpy,sys,tempfile
sys.dont_write_bytecode=True
ROOT=Path(__file__).resolve().parents[1]
SRC=ROOT/'docs/Parshin/sources/divisor_completion_cusp_escape_20261014/attachment'
OUT=ROOT/'RequestProject/Parshin/DivisorCuspEscape'
q,i,w,y=s.symbols('q i w y')
def gauss(e):
 return s.expand(s.expand(e).subs(s.I,i))
def expr(e):
 e=s.expand(e)
 if not e:return '0'
 terms=[]
 for powers,c in s.Poly(e,q,i,w,y).terms():
  assert c.is_Rational,(e,c)
  coeff=str(abs(c.p)) if c.q==1 else f'({abs(c.p)}/{c.q})'
  fac=[coeff]+[str(v)+(f'^{n}' if n!=1 else '') for v,n in zip([q,i,w,y],powers) if n]
  terms.append(('-' if c<0 else '+')+'*'.join(fac))
 return ''.join(terms).lstrip('+')
HEADER='import Mathlib.Tactic\nset_option autoImplicit false\nset_option maxHeartbeats 0\nnamespace ArithCoh.Parshin.DivisorCuspEscape\nvariable {K : Type*} [Field K] [CharZero K]\n'
class Writer:
 def __init__(self,name):self.name=name;self.lines=[HEADER,f'namespace {name}\n'];self.count=0
 def add(self,x):self.lines.append(x+'\n')
 def define(self,name,e,args='q : K'):
  self.add(f'def {name} ({args}) : K := {expr(e)}')
 def identity(self,name,E,mod=None):
  # E may contain Gaussian rational coefficients; q and i are formal variables.
  E=gauss(E)
  args='(q i : K)' if E.has(i) else '(q : K)'
  if mod is None:
   assert s.expand(E)==0
  quotI,rem=s.div(E,i*i+1,i)
  if mod is None:
   quotV=s.Integer(0);assert not rem
  else:
   quotV,remainder=s.div(rem,mod,q);assert s.expand(remainder)==0,(name,remainder)
  assumptions=' (hi : i^2 = -1)' if E.has(i) or quotI else ''
  if mod is not None:assumptions+=f' (hv : {expr(mod)} = 0)'
  # A concrete zero-expression certificate: generated proof is separately applied
  # to named coefficient definitions by subsequent theorems.
  self.add(f'theorem {name} {args}{assumptions} : {expr(E)} = 0 := by\n'+
   ('  ring' if E==0 else '  linear_combination '+(' + '.join(
      ([f'({expr(quotV)} : K)*hv'] if quotV else [])+
      ([f'({expr(quotI)} : K)*hii'] if quotI else [])))))
  self.count+=1
 def relation(self,name,lhs,rhs,mod=None):
  E=gauss(lhs-rhs);quotI,rem=s.div(E,i*i+1,i)
  if mod is None:quotV=s.Integer(0);assert rem==0
  else:quotV,remainder=s.div(rem,mod,q);assert s.expand(remainder)==0,(name,remainder)
  usei=any(gauss(x).has(i) for x in [lhs,rhs]) or bool(quotI)
  args=('(q i y : K)' if lhs.has(y) or rhs.has(y) else '(q i : K)') if usei or mod is not None else ('(w : K)' if (lhs-rhs).has(w) or lhs.has(w) or rhs.has(w) else '(q : K)')
  ass=' (hi : i^2 = -1)' if usei or mod is not None else ''
  if mod is not None:ass+=f' (hv : {expr(mod)} = 0)'
  proof=' + '.join(([f'({expr(quotV)} : K)*hv'] if quotV else [])+([f'({expr(quotI)} : K)*hii'] if quotI else []))
  self.add(f'theorem {name} {args}{ass} :\n    ({expr(gauss(lhs))} : K) = {expr(gauss(rhs))} := by\n'+(('  have hii : i^2+1=0 := by linear_combination hi\n' if quotI else '')+'  linear_combination '+proof if proof else '  ring'))
  self.count+=1
 def finish(self):
  self.add(f'end {self.name}\nend ArithCoh.Parshin.DivisorCuspEscape')
  (OUT/(self.name+'.lean')).write_text('\n'.join(self.lines))
  print(self.name,self.count,flush=True)
N=4*(q-2)*(q+1)*(q*q+2*q+10)*(5*q*q-2*q+2)
D=(q*q+2)*(q*q+8*q-2)*(q**4-4*q**3+8*q*q+8*q+4)*(17*q**4+20*q**3-24*q*q-40*q+68)
p=q*q-10*q-2;r=q*q+2*q-2;h=13*q**4-8*q**3+24*q*q+16*q+52;A=5*q*q-2*q+2
Vs=[7*q*q+8*q-8,q**3+8*q*q+10*q+12,q**4+2*q*q-4*q+2];V=s.prod(Vs)
B2=13783175*w*w-79509600*w-4368681216
B3=1649*w**3+73024*w*w-5136048*w+60466176
B4=5035825*w**4-314015840*w**3+7264941568*w*w-73569669120*w+279595597824
B=B2*B3*B4
wr=Writer('ParameterCertificates')
for name,e in [('N',N),('D',D),('p',p),('r',r),('h',h),('A',A),('V',V)]:wr.define(name,e)
wr.add('theorem cusp_pullback (q : K) : (N q)^4-432*(D q)^2=16*(p q*r q*h q)^3 := by\n  unfold N D p r h\n  ring');wr.count+=1
for name,f,g in [('ND',N,D),('D_smooth',D,s.diff(D,q)),('V_squarefree',V,s.diff(V,q)),('V_disjoint',V,N*D*p*r*h),('B_squarefree',B,s.diff(B,w)),('B_cusp_disjoint',B,w*(w*w-432))]:
 var=w if f.has(w) else q
 a,b,gcd=s.gcdex(f,g,var);assert gcd==1
 lhs=a*f+b*g
 # The nonvanishing theorem below consumes the explicit Bezout witness.
 # Include recognizable named factors rather than only expanded 1=1.
 wr.add(f'theorem {name}_no_common_zero ({var} : K)\n    (hf : {expr(f)}=0) (hg : {expr(g)}=0) : False := by\n  have hh : (1:K)=0 := by\n    linear_combination ({expr(a)} : K)*hf+({expr(b)} : K)*hg\n  exact one_ne_zero hh');wr.count+=1
wr.finish()
# Norm multiplication and the exact fixed constant; these statements do not
# identify the independently reproduced Sylvester resultants in Lean.
wr=Writer('NormProduct')
for n,e in [('B2',B2),('B3',B3),('B4',B4)]:wr.define(n,e,'w : K')
js=json.loads((SRC/'global_norm_checks.json').read_text());res={n:s.sympify(e,locals={'w':w}) for n,e in js['resultants'].items()}
num=res['V2']*res['V3']*res['V4']*res['q2']**9*res['A']**6
den=res['D']*res['p']**3*res['h']**3
constant=2**104*3**54
wr.add(f'theorem exact_product (w : K) :\n    ({expr(num)})*({constant}:K)*(w^2-432)^9 =\n      -w^21*(B2 w*B3 w*B4 w)*({expr(den)}) := by\n  unfold B2 B3 B4\n  ring');wr.count+=1
wr.add(f'theorem exact_fixed_constant : (2:ℚ)^104*3^54={constant} := by norm_num');wr.count+=1
wr.add('theorem norm_ratio (w : K) (hc : w^2-432 ≠ 0) :\n    ('+expr(num)+') / ('+expr(den)+') =\n      -w^21*(B2 w*B3 w*B4 w)/((2:K)^104*3^54*(w^2-432)^9) := by\n  unfold B2 B3 B4\n  have hd : ('+expr(den)+')=('+str(int(s.cancel(den/(w*w-432)**9)))+':K)*(w^2-432)^9 := by ring\n  rw [hd]\n  field_simp [hc] <;> ring');wr.count+=1
wr.finish()
# Capture exact first jets from the original checker without changing its archive.
code=(SRC/'check_divisor_completeness.py').read_text()
code=code.replace("root=Path(__file__).resolve().parent",'root=SOURCE_ROOT')
code=code.replace('rows.append({',"CAPTURE.append({'mod':ff,'A':A,'H':H,'B':B,'g':g,'sig':sig,'R':R,'branch':branch,'cone':cone,'disc':discr_r,'resp':resp,'evalrat':evalrat,'co':co,'beta':beta,'a':a,'b':b}); rows.append({")
code=code.replace("(root/'divisor_completeness_checks.json').write_text(json.dumps({'checks':len(checks),'labels':checks,'rows':rows},indent=2))",'pass')
cap=[];exec(compile(code,'original-checker','exec'),{'SOURCE_ROOT':SRC,'CAPTURE':cap,'__file__':str(SRC/'check_divisor_completeness.py')})
# Generate all actual conic/branch jet values. Inverse certificates and the
# equation H^2=4 A H4 are kernel checked modulo V and i^2+1.
for idx,c in enumerate(cap,2):
 mod=c['mod'];wr=Writer(f'HyperellipticV{idx}')
 if idx==4:wr.add('set_option maxRecDepth 10000')
 def val(x):return s.expand(x.expr())
 av=val(c['A'].v);ad=val(c['A'].d)
 HH=[val(x.v) for x in c['H']];Hd=[val(x.d) for x in c['H']]
 BB=[val(x.v) for x in c['B']];Bd=[val(x.d) for x in c['B']]
 gd=[val(x.d) for x in c['g']]
 wr.define('factor',mod)
 for name,e in [('a',av),('da',ad)]+[(f'H{j}',x) for j,x in enumerate(HH)]+[(f'dH{j}',x) for j,x in enumerate(Hd)]+[(f'B{j}',x) for j,x in enumerate(BB)]+[(f'dB{j}',x) for j,x in enumerate(Bd)]+[(f'Gjet{j}',x) for j,x in enumerate(gd)]:wr.define(name,gauss(e),'q i : K')
 for j in range(5):
  l=sum(HH[k]*HH[t] for k in range(3) for t in range(3) if k+t==j)
  wr.relation(f'double_conic_{j}',l,4*av*BB[j],mod)
  dl=sum(Hd[k]*HH[t]+HH[k]*Hd[t] for k in range(3) for t in range(3) if k+t==j)-4*(ad*BB[j]+av*Bd[j])
  wr.relation(f'first_jet_{j}',dl,gd[j],mod)
 # HSS raw jet identification retained in independent checker. The following
 # invertibility witnesses directly prove all smoothness-polynomial units.
 tests={'X4':c['A'].v,'conic':c['cone'],'branch_disc':c['disc'],'projection':c['resp'],'sigma_jet':c['sig'].d}
 if gd[-1]!=0:tests['infinity_absent']=c['g'][-1].d
 else:tests['infinity_simple']=c['g'][-2].d;tests['projection_infinity']=c['H'][-1].v
 for name,x in tests.items():
  xx=val(x);inv=s.invert(xx,mod,q,extension=s.I)
  wr.relation(name+'_unit_certificate',gauss(xx)*gauss(inv),s.Integer(1),mod)
  # Separate meaningful nonvanishing with explicit value and inverse.
  wr.add(f'theorem {name}_nonzero (q i : K) (hi : i^2 = -1) (hv : {expr(mod)}=0) :\n    ({expr(gauss(xx))} : K) ≠ 0 := by\n  intro hz\n  have hu := {name}_unit_certificate q i hi hv\n  have hm := mul_eq_zero_of_left hz ({expr(gauss(inv))} : K)\n  have hc : (1:K)=0 := by linear_combination hm-hu\n  exact one_ne_zero hc');wr.count+=1
 # Connect the reduced conic/branch jets to the actual rational HSS inputs.
 data=list(json.loads((SRC/'inputs/parshin_bidirectional_20261012/gluing_variants.json').read_text()).values())[0]
 sys.path.insert(0,str(SRC/'inputs/parshin_global_conjugacy_cycle_20261012'))
 from gluing_formula import gluing_coefficients,reconstruction_scalar
 symbols=s.symbols('beta aa bb')
 raw=gluing_coefficients(s.Integer(-1),*symbols)
 rawsig=27*s.I*reconstruction_scalar(s.Integer(-1),*symbols)
 vals=[val(c[n].v) for n in ['beta','a','b']]
 ders=[val(c[n].d) for n in ['beta','a','b']]
 sub=dict(zip(symbols,[gauss(v) for v in vals]))
 for n,vv,dd in zip(['beta','a','b'],vals,ders):
  nr,dr=s.fraction(s.cancel(s.sympify(data[n]),extension=s.I))
  inv=s.invert(dr,mod,q,extension=s.I)
  wr.relation('input_'+n+'_denominator_unit',gauss(dr)*gauss(inv),s.Integer(1),mod)
  wr.relation('input_'+n+'_value',gauss(nr),gauss(dr)*gauss(vv),mod)
  wr.relation('input_'+n+'_derivative',gauss(s.diff(nr,q))*gauss(dr)-gauss(nr)*gauss(s.diff(dr,q)),gauss(dr)**2*gauss(dd),mod)
 actualkeys=[(4,0,0)]+[(2,j,2-j) for j in range(3)]+[(0,j,4-j) for j in range(5)]
 for key,vv,dd in zip(actualkeys,[av]+HH+BB,[ad]+Hd+Bd):
  nm=''.join(map(str,key))
  rr=raw[key]
  wr.relation('actual_HSS_'+nm+'_value',s.expand(rr.subs(sub)),vv,mod)
  derivative=sum(s.diff(rr,x).subs(sub)*gauss(der) for x,der in zip(symbols,ders))
  wr.relation('actual_HSS_'+nm+'_derivative',s.expand(derivative),dd,mod)
 wr.relation('actual_reconstruction_value',s.expand(gauss(rawsig).subs(sub)),s.Integer(0),mod)
 wr.relation('actual_reconstruction_derivative',s.expand(sum(s.diff(gauss(rawsig),x).subs(sub)*gauss(der) for x,der in zip(symbols,ders))),val(c['sig'].d),mod)
 # Discriminant and projection resultant identifications themselves are retained
 # in the reproduced exact checker; their nonzero remainder certificates above
 # are kernel checked, as are the actual input and HSS first-jet equations.
 wr.finish()
# Additional actual branch/projection Bezout identities. These avoid relying
# on a black-box discriminant/resultant identification in the Lean proof.
for idx,c in enumerate(cap,2):
 mod=c['mod']
 def red(e):return s.rem(s.expand(e),mod,q,extension=s.I)
 def plus(a,b):return red(a+b)
 def times(a,b):return red(a*b)
 def inv(a):return s.invert(a,mod,q,extension=s.I)
 def clean(v):
  v=list(v)
  while v and v[-1]==0:v.pop()
  return v
 def padd(a,b):return clean([plus(a[j] if j<len(a) else 0,b[j] if j<len(b) else 0) for j in range(max(len(a),len(b)))])
 def pneg(a):return [-x for x in a]
 def psub(a,b):return padd(a,pneg(b))
 def pmul(a,b):
  if not a or not b:return []
  z=[s.Integer(0)]*(len(a)+len(b)-1)
  for j,x in enumerate(a):
   for k,yy in enumerate(b):z[j+k]=plus(z[j+k],times(x,yy))
  return clean(z)
 def pscale(a,t):return clean([times(x,t) for x in a])
 def pdiv(a,b):
  rem=clean(a);quot=[s.Integer(0)]*max(0,len(a)-len(b)+1);ib=inv(b[-1])
  while len(rem)>=len(b):
   j=len(rem)-len(b);t=times(rem[-1],ib);quot[j]=plus(quot[j],t)
   rem=psub(rem,[s.Integer(0)]*j+pscale(b,t))
  return clean(quot),rem
 def gcdex(a,b):
  oldr,rr=clean(a),clean(b);olds,ss=[s.Integer(1)],[];oldt,tt=[],[s.Integer(1)]
  while rr:
   z,newr=pdiv(oldr,rr);oldr,rr=rr,newr;olds,ss=ss,psub(olds,pmul(z,ss));oldt,tt=tt,psub(oldt,pmul(z,tt))
  assert len(oldr)==1
  iv=inv(oldr[0]);return pscale(olds,iv),pscale(oldt,iv)
 branch=clean([s.expand(x.d.expr()) for x in c['g']]);derivative=[(j+1)*a for j,a in enumerate(branch[1:])]
 projection=clean([s.expand(x.v.expr()) for x in c['H']])
 wr=Writer(f'BranchBezoutV{idx}');wr.lines[0]='import Mathlib.FieldTheory.Separable\n'+wr.lines[0].replace('set_option autoImplicit false','noncomputable section\nset_option autoImplicit false')
 for label,other in [('derivative',derivative),('projection',projection)]:
  uu,vv=gcdex(branch,other)
  assert padd(pmul(branch,uu),pmul(other,vv))==[s.Integer(1)]
  def toexpr(xs):return sum(gauss(x)*y**j for j,x in enumerate(xs))
  f=toexpr(branch);g=toexpr(other);u=toexpr(uu);v=toexpr(vv)
  wr.define(label+'Branch',f,'q i y : K');wr.define(label+'Other',g,'q i y : K')
  wr.define(label+'U',u,'q i y : K');wr.define(label+'V',v,'q i y : K')
  wr.relation(label+'_bezout',f*u+g*v,s.Integer(1),mod)
  def pexpr(xs):
   return ' + '.join(f'Polynomial.C ({expr(gauss(x))} : K)*Polynomial.X^{j}' for j,x in enumerate(xs)) or '0'
  for nm,xs in [('Branch',branch),('Other',other),('U',uu),('V',vv)]:
   wr.add(f'def {label}{nm}Polynomial (q i : K) : Polynomial K := {pexpr(xs)}')
  unfold_names=' '.join(label+nm+'Polynomial' for nm in ['Branch','Other','U','V'])
  wr.add(f'theorem {label}_polynomial_bezout (q i : K) (hi : i^2 = -1) (hv : {expr(mod)}=0) :\n    {label}UPolynomial q i*{label}BranchPolynomial q i+\n      {label}VPolynomial q i*{label}OtherPolynomial q i=1 := by\n  apply Polynomial.funext\n  intro y\n  have hh := {label}_bezout q i y hi hv\n  simp [{unfold_names.replace(" ",",")}]\n  linear_combination hh');wr.count+=1
  wr.add(f'theorem {label}_coprime (q i : K) (hi : i^2 = -1) (hv : {expr(mod)}=0) :\n    IsCoprime ({label}BranchPolynomial q i) ({label}OtherPolynomial q i) :=\n  ⟨{label}UPolynomial q i,{label}VPolynomial q i,{label}_polynomial_bezout q i hi hv⟩');wr.count+=1
  if label=='derivative':
   wr.add('theorem actual_derivative (q i : K) :\n    (derivativeBranchPolynomial q i).derivative=derivativeOtherPolynomial q i := by\n  apply Polynomial.funext\n  intro y\n  simp [derivativeBranchPolynomial,derivativeOtherPolynomial,Polynomial.derivative_pow]\n  ring');wr.count+=1
   wr.add(f'theorem branch_separable (q i : K) (hi : i^2 = -1) (hv : {expr(mod)}=0) :\n    (derivativeBranchPolynomial q i).Separable := by\n  rw [Polynomial.separable_def,actual_derivative]\n  exact derivative_coprime q i hi hv');wr.count+=1
  wr.add(f'theorem {label}_no_common_root (q i y : K) (hi : i^2 = -1) (hv : {expr(mod)}=0)\n    (hf : {label}Branch q i y=0) (hg : {label}Other q i y=0) : False := by\n  have hh := {label}_bezout q i y hi hv\n  have hz : {label}Branch q i y*{label}U q i y+{label}Other q i y*{label}V q i y=0 := by rw [hf,hg]; ring\n  unfold {label}Branch {label}Other {label}U {label}V at hz\n  have hc : (1:K)=0 := by linear_combination hz-hh\n  exact one_ne_zero hc');wr.count+=1
 wr.finish()

# Primitive rational rows are checked by Lean using exact integer arithmetic;
# the real logarithms remain explicitly diagnostic.
rowdata=json.loads((SRC/'escape_checks.json').read_text())
rootbase=10**260;rootlo=int(s.integer_nthroot(432*rootbase**4,4)[0])
wr=Writer('ApproximationRows')
wr.add(f'def rootBase : ℕ := {rootbase}\ndef rootLower : ℕ := {rootlo}')
wr.add('theorem cusp_root_interval : rootLower^4 < 432*rootBase^4 ∧\n    432*rootBase^4 < (rootLower+1)^4 := by\n  decide +kernel');wr.count+=1
for row in rowdata['rows']:
 n=row['index'];v=int(row['v']);u=int(row['u']);delta=int(row['Delta']);a=row['coefficient_a'];b=row['coefficient_b'];g=row['cancelled_gcd']
 wr.add(f'theorem primitive_row_{n} :\n    Nat.Coprime {v} {u} ∧ {u}%5 ≠ 0 ∧ {u}%19 ≠ 0 ∧\n    {v}%5=(2*{u})%5 ∧ {v}%19={u}%19 ∧\n    ({v}:ℤ)^4-432*{u}^4={delta} ∧ ({delta}:ℤ) ≠ 0 ∧\n    {a} ≤ (95:ℕ) ∧ {b} ≤ (95:ℕ) ∧ {g} ≤ (95:ℕ) := by\n  decide +kernel');wr.count+=1
 # Equivalent to each enclosure endpoint being within 4M²/u².
 wr.add(f'theorem approximation_interval_row_{n} :\n    |({v}:ℤ)*rootBase-rootLower*{u}| *{u} ≤ 4*95^2*rootBase ∧\n    |({v}:ℤ)*rootBase-(rootLower+1)*{u}| *{u} ≤ 4*95^2*rootBase := by\n  decide +kernel');wr.count+=1
 if row['main_expression_positive_exact']:
  wr.add(f'theorem positive_main_expression_row_{n} :\n    |({delta}:ℤ)|^5*{v}^2 < ({u}:ℤ)^20 := by decide +kernel');wr.count+=1
wr.finish()
wr=Writer('ContactRow')
u=451080529;v=9184114578
contact=json.loads((SRC/'current_row_contact_polynomial.json').read_text())
for row,poly in zip(contact['rows'],[B2,B3,B4]):
 deg=row['degree'];hom=s.expand(poly.subs(w,s.Rational(v*v,u*u))*u**(2*deg));value=int(row['value']);assert hom==value
 wr.add(f'theorem contact_value_{deg} :\n    ({expr(poly.subs(w,s.Rational(v*v,u*u)))}:ℚ)*{u}^{2*deg}={value} := by norm_num');wr.count+=1
 product='*'.join(f'{p}^{e}' for p,e in row['factors'].items())
 wr.add(f'theorem contact_factorization_{deg} : ({value}:ℕ)={product} := by decide +kernel');wr.count+=1
for prime in [2,3,17]:
 total=int(contact['total'][str(prime)]);val=s.prod(int(rw['value']) for rw in contact['rows']);cofactor=int(val)//prime**total
 wr.add(f'theorem exact_order_{prime} :\n    ({int(val)}:ℕ)={prime}^{total}*{cofactor} ∧ {cofactor}%{prime} ≠ 0 := by decide +kernel');wr.count+=1
wr.finish()
