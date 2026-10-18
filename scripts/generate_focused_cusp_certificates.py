#!/usr/bin/env python3
from pathlib import Path
import sys,sympy as s,json,math
sys.dont_write_bytecode=True
ROOT=Path(__file__).resolve().parents[1]
SRC=ROOT/'docs/Parshin/sources/focused_sections_denominator_20261013/attachment'
sys.path.insert(0,str(SRC))
from gluing_jets import cs,jet,X,Y,Z
m,x,y,i,t,w=s.symbols('m x y i t w')
def lean(e):
 e=s.expand(e)
 if e==0:return '0'
 out=[]
 for term in s.Add.make_args(e):
  coeff,mon=term.as_coeff_Mul();n,d=int(coeff.p),int(coeff.q)
  factors=[]
  for var,power in mon.as_powers_dict().items():factors.append(str(var) if power==1 else f'{var}^{power}')
  fac='*'.join(factors); c=str(abs(n)) if d==1 else f'({abs(n)}/{d})'
  body=fac if abs(n)==d and fac else c+('*'+fac if fac else '')
  out.append(('-' if n<0 else '+' if out else '')+body)
 return ' '.join(out)
def reduce(e):return s.rem(s.Poly(s.expand(e),i),s.Poly(i*i+1,i)).as_expr()
text='''import Mathlib.Tactic
/-! Explicit jets of the supplied HSS coefficients. Identification with the
rational HSS formula is rerun independently by the archived exact checker.
These are equation certificates, not construction of a proper stable model. -/
set_option autoImplicit false
set_option maxHeartbeats 0
namespace ArithCoh.Parshin.FocusedSectionsDenominator.Cusps
variable {K : Type*} [Field K] [CharZero K]
'''
meta=[]
for sign,label in [(1,'plus'),(-1,'minus')]:
 q0=(1+sign*3*s.I)/5;y0=s.S(1) if sign==1 else s.Rational(1,2);shift=0 if sign==1 else -s.Rational(1,2)-2*i/3
 F=sum(sum(v*m**n for n,v in jet(c,q0,6).items())*X**a*Y**b*Z**d for (a,b,d),c in cs.items())
 Fi=s.expand(F).subs(s.I,i)
 special=s.expand(Fi.subs(m,0)).subs({X:x,Y:y,Z:1})
 text+=f'\ndef {label}Special (i x y : K) : K := {lean(special)}\n'
 transformed=s.expand(Fi.subs({X:m**3*x,Y:y0+shift*m+m*m*y,Z:1}))
 for j in range(7):
  raw=s.expand(transformed).coeff(m,j);target=reduce(raw)
  if j<6:
   assert target==0
   continue
  cert=s.cancel((raw-target)/(i*i+1));assert not s.denom(cert).free_symbols
  text+=f'\ndef {label}Coefficient{j} (i x y : K) : K := {lean(raw)}\n'
  if j==6:text+=f'def {label}Tail (i x y : K) : K := {lean(target)}\n'
  text+=f'theorem {label}_weighted_coefficient_{j} (i x y : K) (hi : i^2 = -1) : {label}Coefficient{j} i x y = '+(f'{label}Tail i x y' if j==6 else '0')+' := by\n'
  text+='  unfold '+f'{label}Coefficient{j}'+(f' {label}Tail' if j==6 else '')+'\n'
  if cert==0:text+='  ring\n'
  else:text+=f'  linear_combination ({lean(cert)} : K)*(hi)\n'
 # Full substitution certificate: derive vanishing from the actual truncated jet,
 # rather than listing pre-simplified zero coefficient definitions.
 reduced=reduce(transformed)
 tail=s.expand(reduced).coeff(m,6)
 remainder=s.cancel((reduced-m**6*tail)/m**7)
 assert not s.denom(remainder).free_symbols
 correction=s.cancel((transformed-reduced)/(i*i+1))
 assert not s.denom(correction).free_symbols
 text+=f'\ndef {label}SourceJet (i m x y : K) : K := {lean(Fi.subs({X:x,Y:y,Z:1}))}\n'
 text+=f'def {label}Remainder (i m x y : K) : K := {lean(remainder)}\n'
 text+=f'theorem {label}_full_weighted_substitution (i m x y : K) (hi : i^2 = -1) :\n  {label}SourceJet i m (m^3*x) ({lean(y0+shift*m+m*m*y)}) =\n    m^6*{label}Tail i x y+m^7*{label}Remainder i m x y := by\n'
 text+=f'  unfold {label}SourceJet {label}Tail {label}Remainder\n'
 text+=f'  linear_combination ({lean(correction)} : K)*hi\n'
 # Rational normalization quadratic, from the special quartic.
 Q=s.cancel(special.subs({x:t*w,y:y0+w})/w**2);assert not s.denom(Q).free_symbols
 A,B,C=[s.expand(Q).coeff(w,j) for j in (2,1,0)]
 text+=f'\ndef {label}QuadA (t : K) : K := {lean(A)}\ndef {label}QuadB (t : K) : K := {lean(B)}\ndef {label}QuadC (t : K) : K := {lean(C)}\n'
 text+=f'theorem {label}_normalization_substitution (i t w : K) :\n  {label}Special i (t*w) ({lean(y0)}+w) = w^2*({label}QuadA t*w^2+{label}QuadB t*w+{label}QuadC t) := by\n  unfold {label}Special {label}QuadA {label}QuadB {label}QuadC\n  ring\n'
 disc=s.expand(B*B-4*A*C)
 text+=f'theorem {label}_normalization_discriminant (t : K) :\n  ({label}QuadB t)^2-4*{label}QuadA t*{label}QuadC t = {lean(s.factor(disc))} := by\n  unfold {label}QuadA {label}QuadB {label}QuadC\n  ring\n'
 meta.append({'label':label,'coefficient_count':7,'center':str(y0+shift*m),'normalization':str(s.factor(disc))})
text+='''
theorem weighted_overlap (m x y : K) (hm : m ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) :
  (m^3*x/(m^2*y))*(y/x)=m := by field_simp
end ArithCoh.Parshin.FocusedSectionsDenominator.Cusps
'''
(ROOT/'RequestProject/Parshin/FocusedSectionsDenominator/CuspCertificates.lean').write_text(text)
(ROOT/'docs/Parshin/sources/focused_sections_denominator_20261013/cusp_generation.json').write_text(json.dumps(meta,indent=2)+'\n')
print(len(text))
