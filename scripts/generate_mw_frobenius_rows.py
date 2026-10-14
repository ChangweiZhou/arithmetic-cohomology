#!/usr/bin/env python3
"""Generate concrete prime-field group and source-divisor certificates."""
from pathlib import Path
import json
import sympy as sp
ROOT=Path(__file__).resolve().parents[1]
rows=json.loads((ROOT/'docs/Parshin/sources/mw_division_frobenius_20261014/attachment/frobenius_results.json').read_text())['rows']
OUT=ROOT/'RequestProject/Parshin/MWDivisionFrobenius/Primes';OUT.mkdir(parents=True,exist_ok=True)
for p in sorted({r['p'] for r in rows}):
 group=[r for r in rows if r['p']==p];images={};sources={};unique=set()
 for r in group:
  k=r['k']; pairs=[(x,y) for x in range(p) for y in range(p) if ((k*x-y*y)**2-(x*x+2)*(x*x-8*x-2))%p==0]
  pts=[]
  for x,y in pairs:
   e=(k*x-y*y)%p;xx=(e+x*x-4*x)*pow(2,-1,p)%p;yy=((e+x*x-4*x-8)*(1-x*pow(2,-1,p))+10)%p
   pts.append((xx,yy))
  pts.extend([(4,(-10)%p)]*2);assert len(pts)==r['N_C']
  images[r['z']]=pts;sources[r['z']]=pairs;unique.update(pts);unique.add(tuple(r['P']))
 def pname(pt):return f'point_{pt[0]}_{pt[1]}'
 def opt(pt):return 'none' if pt is None else f'some ({pt[0]},{pt[1]})'
 text=f'''import RequestProject.Parshin.MWDivisionFrobenius.FiniteBridge
import RequestProject.Parshin.MWDivisionFrobenius.CoefficientDiagnostic
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace ArithCoh.Parshin.MWDivisionFrobenius.Primes.P{p}
open Finite
local instance : Fact (Nat.Prime {p}) := ⟨by decide +kernel⟩
abbrev F := ZMod {p}
abbrev Point := (E (F:=F)).toAffine.Point

theorem smooth : (E (F:=F)).Δ ≠ 0 := by
  norm_num [E,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]
  decide +kernel
'''
 for pt in sorted(unique):
  text+=f'def {pname(pt)} : Point := lift (some ({pt[0]},{pt[1]})) smooth (by decide +kernel)\n'
 text+=f'def T : Point := {pname((4,(-10)%p))}\ntheorem coords_T : coords T=some (4,{-10%p}) := by decide +kernel\n'
 for r in group:
  z,k,kap,n,d,o,chi,eps=r['z'],r['k'],r['kappa'],r['N_C'],r['d'],r['order_P'],r['ordered_prym_character'],r['sign']
  pts=images[z];pairs=sources[z];ns=f'Row{z}'
  t=sp.Symbol('t'); aa=[8*(z+4),z*z+16,4*(z-4)];rr=[64-4*z,16*(z+4),-48,8*(z-4),z+16]
  coefficients=[sum(aa[i]*rr[j]*k for i in range(3) for j in range(5) if i+j==degree)%p for degree in range(7)]
  pp=sp.Poly.from_list(coefficients[::-1],t,modulus=p)**((p-1)//2)
  cart=[[int(pp.nth((r+1)*p-1-j))%p for r in range(2)] for j in range(2)]
  text+=f'''namespace {ns}
def sourcePairs : List (ℕ × ℕ) := [{','.join(f'({x},{y})' for x,y in pairs)}]
def sourceImages : List Point := [{','.join(pname(pt) for pt in pts)}]
def S : Point := sourceImages.foldl (·+·) 0
def P : Point := {pname(tuple(r['P']))}

theorem listed_source_points : sourcePairs.all (fun xy => decide ((({k}:F)*xy.1-(xy.2:F)^2)^2=((xy.1:F)^2+2)*((xy.1:F)^2-8*xy.1-2)))=true := by decide +kernel

theorem source_count : sourcePairs.length+2={n} ∧ {n}={p}+1 := by decide +kernel

theorem quotient_images : (sourceImages.map coords)=
    (sourcePairs.map (fun xy => let x : F := xy.1; let e : F := {k}*x-(xy.2:F)^2;
      some ((e+x^2-4*x)/2,(e+x^2-4*x-8)*(1-x/2)+10)))++[some (4,{-10%p}),some (4,{-10%p})] := by decide +kernel

theorem coords_S : coords S={opt(r['sum'])} := by
  rw [S,coords_fold]
  decide +kernel

theorem coords_P : coords P={opt(r['P'])} := by decide +kernel

theorem actual_section_coordinates : coords P=some (-144*({z}:F)/(3*({z}^2-48)),
    108*{k}*({z}^2+16)/(3*({z}^2-48)*{kap})) := by decide +kernel

theorem source_and_rm : ({k}:F)^2= -{z}*({z}^2+144)/({z}^2+16) ∧ ({kap}:F)^2=3*({z}^2-48) := by decide +kernel

theorem ordered_character : (16*(({z}:F)-4)^2/({z}^2+16))^(({p}-1)/2)=({chi}:F) := by decide +kernel

theorem frobenius_scalar : (8*{p}-4*({r['b_B']}):ℤ)=2*{d}^2 ∧ ({r['b_B']}:F) ≠ 0 := by decide +kernel

/-- The reported Cartier matrix; coefficient extraction is reproduced by
the source Python checker. These are arithmetic comparisons, not an
identification of an actual positive-characteristic endomorphism. -/
def cartier : Matrix (Fin 2) (Fin 2) F := !![{cart[0][0]},{cart[0][1]};{cart[1][0]},{cart[1][1]}]
def rmMatrix : Matrix (Fin 2) (Fin 2) F := (-({kap}:F)⁻¹) • !![-2*{z},{z}-12;2*{z}+24,2*{z}]
theorem rm_square : rmMatrix*rmMatrix=(2:F) • (1 : Matrix (Fin 2) (Fin 2) F) := by decide +kernel
theorem cartier_signed_comparison : (2:F) • cartier=({eps*d}:F) • rmMatrix := by decide +kernel
theorem sign_distinguished : ({eps*d}:F) • rmMatrix ≠ -(({eps*d}:F) • rmMatrix) := by decide +kernel

theorem actual_signed_shadow : ({chi*eps}:ℤ) • (({2*n}:ℕ) • T-(4:ℕ) • S)=({2*d}:ℕ) • P := by
  apply coords_injective
  norm_num only [one_smul,neg_one_zsmul]
  simp only [coords_neg,coords_sub,coords_nsmul,coords_T,coords_S,coords_P]
  decide +kernel

theorem actual_order : addOrderOf P={o} := by
  apply exact_order P {o} (by decide +kernel)
  · rw [coords_P]
    decide +kernel
  · intro ell hp hd
    have hb : ell ≤ {o} := Nat.le_of_dvd (by decide +kernel) hd
    have hfinite : ∀ ell : Fin ({o}+1), ell.val.Prime → ell.val ∣ {o} →
        multiple ({o}/ell.val) ({opt(r['P'])}:Coordinates F) ≠ none := by decide +kernel
    rw [coords_P]
    exact hfinite ⟨ell,by omega⟩ hp hd

theorem actual_scaled_order : addOrderOf (({d}:ℕ) • P)={o//__import__('math').gcd(o,d)} := by
  rw [addOrderOf_nsmul' P (by decide +kernel),actual_order]
  all_goals decide +kernel

theorem coefficient_modulus : {r['odd_coefficient_modulus']} ∣ addOrderOf (({d}:ℕ) • P) := by
  rw [actual_scaled_order]
  all_goals decide +kernel
'''
  text+=f'''theorem coefficient_diagnostic (Q : Point) (a : ℤ) (r : ℕ)
    (hgeom : ({d}:ℤ) • Q=({chi*eps}:ℤ) • (({2*n}:ℕ) • T-(4:ℕ) • S))
    (hcleared : (2^r:ℤ) • Q=a • P) : ({r['odd_coefficient_modulus']}:ℤ) ∣ a-2^(r+1) := by
  have hshadow : ({d}:ℤ) • Q=(2*({d}:ℤ)) • P := by
    have h := hgeom.trans actual_signed_shadow
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : {r['odd_coefficient_modulus']} ∣ addOrderOf (({d}:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.dyadic_coefficient_congruence P Q {d} {r['odd_coefficient_modulus']} r a hshadow hcleared hmod
'''
  if (p,z) in [(19,1),(43,2),(67,1),(107,9)]:
   text+=f'''def directSourcePairs : List (ℕ × ℕ) := (List.range {p}).flatMap fun (x : ℕ) =>
  ((List.range {p}).filter (fun (y : ℕ) => (({k}:F)*x-(y:F)^2)^2=((x:F)^2+2)*((x:F)^2-8*x-2))).map (fun y => (x,y))
theorem independent_plane_census : directSourcePairs=sourcePairs := by decide +kernel
'''
  text+=f'end {ns}\n'
 text+=f'end ArithCoh.Parshin.MWDivisionFrobenius.Primes.P{p}\n'
 (OUT/f'P{p}.lean').write_text(text)
print('Generated 38 actual group/divisor rows over 13 primes')
