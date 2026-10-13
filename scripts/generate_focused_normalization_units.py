#!/usr/bin/env python3
from pathlib import Path
import sympy as s, json
ROOT=Path(__file__).resolve().parents[1]
base=ROOT/'docs/Parshin/sources/focused_sections_denominator_20261013/attachment'
i=s.symbols('i'); y=s.symbols('y');x=s.symbols('x')
def lean(e):
 p=s.Poly(s.expand(e),i);terms=[]
 for (n,),c in p.terms():
  nn,dd=int(c.p),int(c.q);a=str(abs(nn)) if dd==1 else f'({abs(nn)}/{dd})'
  mon='' if n==0 else 'i' if n==1 else f'i^{n}'
  term=mon if abs(nn)==dd and mon else a+('*'+mon if mon else '')
  terms.append(('-' if nn<0 else '+' if terms else '')+term)
 return ' '.join(terms) or '0'
src='''import RequestProject.Parshin.FocusedSectionsDenominator.CuspCertificates
import Mathlib.Tactic
set_option autoImplicit false
set_option maxHeartbeats 0
namespace ArithCoh.Parshin.FocusedSectionsDenominator.Units
variable {K : Type*} [Field K] [CharZero K]
def cubicDiscriminant (a b c d : K) : K := b^2*c^2-4*a*c^3-4*b^3*d-27*a^2*d^2+18*a*b*c*d
'''
rows=json.loads((base/'remaining_branches_results.json').read_text())['new_cusp_limits']
for row,label in zip(rows,['plus','minus']):
 disc=s.sympify(row['tail_discriminant']).subs(s.I,i)
 norm=s.sympify(row['norm_tail_discriminant']);n,d=map(int,s.fraction(norm))
 cert=s.cancel((disc*disc.subs(i,-i)-norm)/(i*i+1));assert not s.denom(cert).free_symbols
 src+=f'\ndef {label}TailDiscriminant (i : K) : K := {lean(disc)}\n'
 tail=s.sympify(row['tail']).subs({s.I:i,x:0})
 coefs=[s.Poly(tail,y).nth(n) for n in(3,2,1,0)]
 for letter,c in zip('ABCD',coefs):src+=f'def {label}Tail{letter} (i : K) : K := {lean(c)}\n'
 src+=f'theorem {label}_tail_coefficients (i y : K) : Cusps.{label}Tail i 0 y = {label}TailA i*y^3+{label}TailB i*y^2+{label}TailC i*y+{label}TailD i := by\n  unfold Cusps.{label}Tail {label}TailA {label}TailB {label}TailC {label}TailD\n  ring\n'
 a,b,c,d0=coefs
 raw=b*b*c*c-4*a*c**3-4*b**3*d0-27*a*a*d0*d0+18*a*b*c*d0
 dc=s.cancel((raw-disc)/(i*i+1));assert not s.denom(dc).free_symbols
 src+=f'theorem {label}_tail_discriminant_formula (i : K) (hi : i^2 = -1) : cubicDiscriminant ({label}TailA i) ({label}TailB i) ({label}TailC i) ({label}TailD i) = {label}TailDiscriminant i := by\n  unfold cubicDiscriminant {label}TailA {label}TailB {label}TailC {label}TailD {label}TailDiscriminant\n  linear_combination ({lean(dc)} : K)*hi\n'
 src+=f'theorem {label}_tail_norm (i : K) (hi : i^2 = -1) :\n  {label}TailDiscriminant i*{label}TailDiscriminant (-i) = {n}/{d} := by\n  unfold {label}TailDiscriminant\n  linear_combination ({lean(cert)} : K)*hi\n'
 src+=f'theorem {label}_tail_nonsingular_certificate (i : K) (hi : i^2 = -1) : {label}TailDiscriminant i ≠ 0 := by\n  intro h\n  have hn := {label}_tail_norm i hi\n  rw [h,zero_mul] at hn\n  norm_num at hn\n'
 for p in(17,90040339):
  src+=f'theorem {label}_tail_norm_unit_{p} : Nat.Coprime {n} {p} ∧ Nat.Coprime {d} {p} := by decide +kernel\n'
src+='\nend ArithCoh.Parshin.FocusedSectionsDenominator.Units\n'
(ROOT/'RequestProject/Parshin/FocusedSectionsDenominator/NormalizationUnits.lean').write_text(src)
