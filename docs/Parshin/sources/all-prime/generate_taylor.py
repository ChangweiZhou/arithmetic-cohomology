import sympy as s,json
from pathlib import Path
root=Path(__file__).resolve().parents[4];d=json.loads((root/'docs/Parshin/sources/k4-pencil/coefficients.json').read_text())['D'];r,h=s.symbols('r h');D=sum(v*r**i for i,v in enumerate(d));dp=s.diff(D,r);tail=s.cancel((D.subs(r,r+h)-D-h*dp)/(h*h));assert s.denom(tail)==1
expr=lambda p: '+'.join(f'({int(v)})'+(f'*r^{i[0]}' if i[0] else '')+(f'*h^{i[1]}' if i[1] else '') for i,v in s.Poly(p,r,h).terms())
o='''module
public import RequestProject.Parshin.K4Pencil.AlgebraicTests
public import RequestProject.Parshin.K4Pencil.Congruence
public import Mathlib.Algebra.Polynomial.Div
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.AllPrime
open ArithCoh.Parshin.K4Pencil
open Polynomial
'''
o+=f'def taylorRemainder (r h : ℤ) : ℤ := {expr(tail)}\n'
o+='''theorem D_taylor (r h : ℤ) :
    D (r+h) = D r+h*parameterDerivative r+h^2*taylorRemainder r h := by
  unfold D parameterDerivative taylorRemainder
  ring

theorem D_congruent {m r s : ℤ} (hrs : m ∣ s-r) : m ∣ D s-D r := by
  have h := Polynomial.sub_dvd_eval_sub s r parameterPoly
  rw [eval_parameterPoly,eval_parameterPoly] at h
  exact hrs.trans h

theorem derivative_mod_five {r : ℤ} (hr : (5:ℤ) ∣ r-4) :
    (5:ℤ) ∣ parameterDerivative r-2 := by
  let P : ℤ[X] := parameterDerivative Polynomial.X
  have h := Polynomial.sub_dvd_eval_sub r 4 P
  have h1 : P.eval r = parameterDerivative r := by simp [P,parameterDerivative]
  have h2 : P.eval 4 = parameterDerivative (4:ℤ) := by simp [P,parameterDerivative]
  rw [h1,h2] at h
  have h3 : (5:ℤ) ∣ parameterDerivative (4:ℤ)-2 := by norm_num [parameterDerivative]
  have h4 := dvd_add (hr.trans h) h3
  convert h4 using 1 <;> ring

theorem derivative_not_dvd_five {r : ℤ} (hr : (5:ℤ) ∣ r-4) :
    ¬ (5:ℤ) ∣ parameterDerivative r := by
  intro h
  have hc := dvd_sub h (derivative_mod_five hr)
  have he : parameterDerivative r-(parameterDerivative r-2) = 2 := by ring
  rw [he] at hc
  norm_num at hc
end ArithCoh.Parshin.AllPrime
'''
(root/'RequestProject/Parshin/AllPrime/Taylor.lean').write_text(o)
