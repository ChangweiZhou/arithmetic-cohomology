#!/usr/bin/env python3
from pathlib import Path
import json,sympy as s
ROOT=Path(__file__).resolve().parents[1];OUT=ROOT/'RequestProject/Parshin/SourceChannelSeventeen'
rows=json.loads((ROOT/'docs/Parshin/sources/source_channel_seventeen_20261013/attachment/check17_results.json').read_text())['rows']
x,t=s.symbols('x t');p=17
zero=(0,0);one=(1,0)
def add(a,b):return ((a[0]+b[0])%p,(a[1]+b[1])%p)
def neg(a):return(-a[0]%p,-a[1]%p)
def mul(a,b):return((a[0]*b[0]+3*a[1]*b[1])%p,(a[0]*b[1]+a[1]*b[0])%p)
def inv(a):
 d=pow((a[0]*a[0]-3*a[1]*a[1])%p,-1,p);return(a[0]*d%p,-a[1]*d%p)
def trim(a):
 while a and a[-1]==zero:a.pop()
 return a
def pa(a,b):
 c=[zero]*max(len(a),len(b))
 for j in range(len(c)):c[j]=add(a[j] if j<len(a) else zero,b[j] if j<len(b) else zero)
 return trim(c)
def pn(a):return[neg(c) for c in a]
def pm(a,b):
 c=[zero]*(len(a)+len(b)-1)
 for j,v in enumerate(a):
  for k,w in enumerate(b):c[j+k]=add(c[j+k],mul(v,w))
 return trim(c)
def div(a,b):
 a=a[:];q=[zero]*max(0,len(a)-len(b)+1)
 while a and len(a)>=len(b):
  j=len(a)-len(b);c=mul(a[-1],inv(b[-1]));q[j]=c
  a=pa(a,pn([zero]*j+pm([c],b)))
 return trim(q),a
def bez(a,b):
 u,v,uu,vv=[one],[],[],[one]
 while b:
  q,r=div(a,b);a,b=b,r;u,uu=uu,pa(u,pn(pm(q,uu)));v,vv=vv,pa(v,pn(pm(q,vv)))
 assert len(a)==1
 c=inv(a[0]);return pm([c],u),pm([c],v)
def expr(a):return s.expand(sum((c[0]+c[1]*t)*x**j for j,c in enumerate(a)))
def lean(e):
 out=[]
 for mon,cc in s.Poly(s.expand(e),x,t).terms():
  c=int(cc);f=[]
  for var,n in zip(('X','T'),mon):
   if n:f.append(var if n==1 else f'{var}^{n}')
  m='*'.join(f);body=m if abs(c)==1 and m else str(abs(c))+('*'+m if m else '')
  out.append(('-' if c<0 else '+' if out else '')+body)
 return ' '.join(out) or '0'
src='''import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace ArithCoh.Parshin.SourceChannelSeventeen.Residue
open Polynomial
instance prime17 : Fact (Nat.Prime 17) := ⟨by decide +kernel⟩
theorem three_nonsquare : ∀ r : ZMod 17, r^2 ≠ 3 := by decide +kernel
instance nonsplit : Fact (∀ r : ZMod 17, r^2 ≠ 3+0*r) := ⟨by simpa using three_nonsquare⟩
abbrev F := QuadraticAlgebra (ZMod 17) 3 0
def root : F := ⟨0,1⟩
def T : F[X] := C root
theorem root_square : root^2=3 := by
  ext <;> norm_num [root,pow_two,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat]
theorem T_square : T^2=3 := by
  unfold T
  rw [← C_pow,root_square,C_ofNat]
theorem seventeen_zero : (17 : F[X])=0 := by
  rw [← C_ofNat,← C_0]
  congr 1
'''
for j,row in enumerate(rows):
 name=f'row{j}';f=[tuple(c) for c in row['G_over_17_mod17']];der=[mul((j,0),f[j]) for j in range(1,5)];h=[(c,0) for c in row['conic_YZ_ascending']]
 src+=f'\ndef {name}Branch : F[X] := {lean(expr(f))}\ndef {name}Projection : F[X] := {lean(expr(h))}\n'
 src+=f'theorem {name}_degree : {name}Branch.natDegree=4 := by\n  unfold {name}Branch T\n  compute_degree!\n'
 for label,b in [('derivative',der),('projection',h)]:
  a1,b1=bez(f,b);aa,bb=expr(a1),expr(b1);bf=expr(b)
  if label=='derivative':
   src+=f'def {name}Derivative : F[X] := {lean(bf)}\n'
   # Use unreduced derivative coefficients in the witness to simplify .derivative proof.
   bf=s.diff(expr(f),x)
   src+=f'theorem {name}_derivative : {name}Branch.derivative = {lean(bf)} := by\n  simp [{name}Branch,T,derivative_mul,derivative_add,derivative_pow,derivative_X,C_ofNat]\n  ring\n'
  residual=s.expand(aa*expr(f)+bb*bf-1)
  quot,rem=s.div(residual,t*t-3,t);assert all(int(c)%17==0 for c in s.Poly(rem,x,t).coeffs())
  rest=s.expand(rem/17)
  src+=f'def {name}{label}A : F[X] := {lean(aa)}\ndef {name}{label}B : F[X] := {lean(bb)}\n'
  target=f'{name}Branch.derivative' if label=='derivative' else f'{name}Projection'
  src+=f'theorem {name}_{label}_bezout : {name}{label}A*{name}Branch+{name}{label}B*{target}=1 := by\n'
  if label=='derivative':src+=f'  rw [{name}_derivative]\n'
  src+=f'  unfold {name}{label}A {name}{label}B {name}Branch'+(f' {name}Projection' if label=='projection' else '')+'\n'
  src+=f'  linear_combination ({lean(quot)})*T_square+({lean(rest)})*seventeen_zero\n'
  src+=f'theorem {name}_'+('separable' if label=='derivative' else 'projection_disjoint')+f' : '+(f'{name}Branch.Separable' if label=='derivative' else f'IsCoprime {name}Branch {name}Projection')+f' := by\n'
  if label=='derivative':src+='  rw [separable_def]\n'
  src+=f'  exact ⟨{name}{label}A,{name}{label}B,{name}_{label}_bezout⟩\n'
 a,b,c=row['conic_X2'],row['conic_YZ_ascending'][2],row['conic_YZ_ascending'][0]
 src+=f'theorem {name}_conic_nonsingular_coefficients : ({a}:ZMod 17)≠0 ∧ ({b}:ZMod 17)≠0 ∧ ({c}:ZMod 17)≠0 := by decide +kernel\n'
 src+=f'theorem {name}_scalar_unit : (({row["normalized_sigma_over_17"][0]}:ZMod 17)^2-3*{row["normalized_sigma_over_17"][1]}^2) ≠ 0 := by decide +kernel\n'
src+='\nend ArithCoh.Parshin.SourceChannelSeventeen.Residue\n'
(OUT/'SeventeenResidue.lean').write_text(src)
