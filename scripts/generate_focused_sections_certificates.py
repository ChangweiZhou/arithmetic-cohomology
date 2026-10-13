#!/usr/bin/env python3
"""Produce explicit polynomial witnesses, all independently checked by Lean."""
from pathlib import Path
import sympy as s, json, sys, math
ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/'RequestProject/Parshin/FocusedSectionsDenominator'
z=s.symbols('z');X=s.symbols('X')
def lean(e,var='X'):
    p=s.Poly(s.expand(e),z);terms=[]
    for (power,),coef in p.terms():
        n,d=int(coef.p),int(coef.q)
        c=str(abs(n)) if d==1 else f'({abs(n)}/{d})'
        mon='' if power==0 else var if power==1 else f'{var}^{power}'
        term=c if not mon else mon if abs(n)==d else c+'*'+mon
        terms.append(('-' if n<0 else '+' if terms else '')+term)
    return ' '.join(terms) or '0'

src='''import Mathlib.Tactic
import Mathlib.FieldTheory.Separable
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace ArithCoh.Parshin.FocusedSectionsDenominator.Polynomials
open Polynomial
'''
polys={'character':-3*z*(z*z-48)*(z*z+144)*(z*z+16),
 'sourceCover':-z*(z*z+144)*(z*z+16),'etaCover':3*(z*z-48),
 'normalPlus':(z*z-1)*(z*z+2)*(2*z*z+1),
 'normalMinus':(z*z-1)*(4*z*z-1)*(2*z*z+1)}
for name,pol in polys.items():
    a,b,g=s.gcdex(pol,s.diff(pol,z),z);assert g==1
    denom=s.ilcm(*(s.denom(c) for f in (a,b) for c in s.Poly(f,z).all_coeffs()))
    src+=f'\ndef {name} : ℚ[X] := {lean(pol)}\ndef {name}A : ℚ[X] := {lean(a*denom)}\ndef {name}B : ℚ[X] := {lean(b*denom)}\ndef {name}Derivative : ℚ[X] := {lean(s.diff(pol,z))}\n'
    src+=f'''\ntheorem {name}_derivative : {name}.derivative={name}Derivative := by
  simp [{name}, {name}Derivative, derivative_add, derivative_sub, derivative_mul,
    derivative_pow, derivative_X, derivative_ofNat, C_ofNat, C_1]
  ring

theorem {name}_bezout : {name}A*{name}+{name}B*{name}Derivative={denom} := by
  unfold {name}A {name}B {name} {name}Derivative
  ring

theorem {name}_separable : {name}.Separable := by
  rw [separable_def, {name}_derivative]
  refine ⟨C (1/{denom})*{name}A, C (1/{denom})*{name}B, ?_⟩
  rw [show (C (1/{denom})*{name}A)*{name}+(C (1/{denom})*{name}B)*{name}Derivative =
      C (1/{denom})*({name}A*{name}+{name}B*{name}Derivative) by ring, {name}_bezout]
  rw [← C_ofNat, ← C_mul]
  norm_num

theorem {name}_degree : {name}.natDegree={s.degree(pol,z)} := by
  unfold {name}
  compute_degree!
'''
    if name.startswith('normal'):
        for p in (17,90040339):
            src+=f'\ntheorem {name}_bezout_constant_unit_{p} : Nat.Coprime {denom} {p} := by decide +kernel\n'
a,b,g=s.gcdex(polys['sourceCover'],polys['etaCover'],z);assert g==1
denom=s.ilcm(*(s.denom(c) for f in(a,b) for c in s.Poly(f,z).all_coeffs()))
src+=f'''\ndef branchBezoutA : ℚ[X] := {lean(a*denom)}
def branchBezoutB : ℚ[X] := {lean(b*denom)}
theorem source_eta_disjoint_certificate : branchBezoutA*sourceCover+branchBezoutB*etaCover={denom} := by
  unfold branchBezoutA branchBezoutB sourceCover etaCover
  ring
'''
(OUT/'CurvePolynomials.lean').write_text(src)
# Derivative numerators of the actual rational quotient maps.
ns=[-48*z,-3072*z**3,-z*(z*z+144)]
ds=[z*z-48,(z*z-48)*(z*z+48)**2,3*(z*z+16)]
src='''import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.FocusedSectionsDenominator.Derivatives
open Polynomial
'''
for j,(n,d) in enumerate(zip(ns,ds),1):
    deriv=s.expand(s.diff(n,z)*d-n*s.diff(d,z))
    src+=f'\ndef n{j} : ℚ[X] := {lean(n)}\ndef d{j} : ℚ[X] := {lean(d)}\ndef derivativeNumerator{j} : ℚ[X] := {lean(deriv)}\n'
    src+=f'''\ntheorem quotient_derivative_numerator{j} : n{j}.derivative*d{j}-n{j}*d{j}.derivative=derivativeNumerator{j} := by
  simp [n{j},d{j},derivativeNumerator{j},derivative_add,derivative_sub,
    derivative_mul,derivative_pow,derivative_X,derivative_ofNat,C_ofNat,C_1]
  ring
'''
src+='\nend ArithCoh.Parshin.FocusedSectionsDenominator.Derivatives\n'
(OUT/'DifferentialNumerators.lean').write_text(src)
# Finish polynomial namespace separately to keep generator output explicit.
p=OUT/'CurvePolynomials.lean';p.write_text(p.read_text()+'\nend ArithCoh.Parshin.FocusedSectionsDenominator.Polynomials\n')
# Coprimality and degree certificates for the ordinary height maps.
h=-3*z*(z*z-48)*(z*z+144)*(z*z+16)
r1=-48*z/(z*z-48);r2=-3072*z**3/((z*z-48)*(z*z+48)**2)
g1=12/(z*z-48)**2;g2=-96*z*(z**4-32*z*z+2304)/((z*z-48)**2*(z*z+48)**3)
maps={'first':r1,'second':r2,'source':-z*(z*z+144)/(z*z+16),
 'sum':h*((g2-g1)/(r2-r1))**2-r1-r2,
 'difference':h*((-g2-g1)/(r2-r1))**2-r1-r2}
src='''import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace ArithCoh.Parshin.FocusedSectionsDenominator.HeightMaps
open Polynomial
'''
for name,f in maps.items():
 n,d=s.fraction(s.cancel(f));a,b,g=s.gcdex(n,d,z);assert g==1
 denom=s.ilcm(*(s.denom(c) for pol in(a,b) for c in s.Poly(pol,z).all_coeffs()))
 src+=f'\ndef {name}N : ℚ[X] := {lean(n)}\ndef {name}D : ℚ[X] := {lean(d)}\ndef {name}A : ℚ[X] := {lean(a*denom)}\ndef {name}B : ℚ[X] := {lean(b*denom)}\n'
 src+=f'''theorem {name}_bezout : {name}A*{name}N+{name}B*{name}D={denom} := by
  unfold {name}A {name}N {name}B {name}D
  ring
theorem {name}_coprime : IsCoprime {name}N {name}D := by
  refine ⟨C (1/{denom})*{name}A,C (1/{denom})*{name}B,?_⟩
  rw [show (C (1/{denom})*{name}A)*{name}N+(C (1/{denom})*{name}B)*{name}D =
    C (1/{denom})*({name}A*{name}N+{name}B*{name}D) by ring,{name}_bezout]
  rw [← C_ofNat,← C_mul]
  norm_num
theorem {name}_numerator_degree : {name}N.natDegree={s.degree(n,z)} := by
  unfold {name}N
  compute_degree!
theorem {name}_denominator_degree : {name}D.natDegree={s.degree(d,z)} := by
  unfold {name}D
  compute_degree!
theorem {name}_map_degree : max {name}N.natDegree {name}D.natDegree={max(s.degree(n,z),s.degree(d,z))} := by
  rw [{name}_numerator_degree,{name}_denominator_degree]
  norm_num
'''
src+='\nend ArithCoh.Parshin.FocusedSectionsDenominator.HeightMaps\n'
(OUT/'HeightMaps.lean').write_text(src)
