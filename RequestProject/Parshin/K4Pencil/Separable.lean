module
public import RequestProject.Parshin.K4Pencil.AlgebraicTests
public import Mathlib.FieldTheory.Separable
set_option autoImplicit false
set_option maxRecDepth 10000
@[expose] public section
noncomputable section
open Polynomial
namespace ArithCoh.Parshin.K4Pencil
variable {K : Type*} [Field K]
theorem criticalDerivative_polynomial :
    (q (X:K[X])).derivative = criticalDerivative (X:K[X]) := by
  norm_num [q,criticalDerivative,Polynomial.C_ofNat]
  <;> ring

theorem q_separable (hB : (B:K) ≠ 0) : (q (X:K[X])).Separable := by
  let c : K := -885268122536756390565694164001811347531751249717903633152635558230706900551691411652608
  have hc : c ≠ 0 := criticalDerivative_constant_nonzero hB
  have h := criticalDerivative_certificate (X:K[X])
  have hC : (-885268122536756390565694164001811347531751249717903633152635558230706900551691411652608:K[X]) = C c := by simp [c,Polynomial.C_ofNat]
  rw [hC] at h
  rw [separable_def', criticalDerivative_polynomial]
  refine ⟨C c⁻¹*criticalDerivativeLeft X,C c⁻¹*criticalDerivativeRight X,?_⟩
  calc
    (C c⁻¹*criticalDerivativeLeft X)*q X+(C c⁻¹*criticalDerivativeRight X)*criticalDerivative X =
      C c⁻¹*(criticalDerivativeLeft X*q X+criticalDerivativeRight X*criticalDerivative X) := by ring
    _ = 1 := by rw [h,← C_mul,inv_mul_cancel₀ hc,C_1]

theorem q_squarefree (hB : (B:K) ≠ 0) : Squarefree (q (X:K[X])) :=
  (q_separable hB).squarefree
theorem parameterDerivative_polynomial :
    (D (X:K[X])).derivative = parameterDerivative (X:K[X]) := by
  norm_num [D,parameterDerivative,Polynomial.C_ofNat]
  <;> ring

theorem D_separable (hB : (B:K) ≠ 0) : (D (X:K[X])).Separable := by
  let c : K := -5831355801540764602703946374147176120122050503786914139826288970418647821268237446286405212253207578153752757411098499436831606873921520779678447029818436083871601531583037902541542386822072766102208656745365672177630945152663296555130145242060079722754084257259944060411882384909099894059848458151393037513976128701492197209634925386285585274626152494807378327127929445755572444670265843953340771712593319674502538525184362945553070840954022063274846768206970880
  have hc : c ≠ 0 := parameterDerivative_constant_nonzero hB
  have h := parameterDerivative_certificate (X:K[X])
  have hC : (-5831355801540764602703946374147176120122050503786914139826288970418647821268237446286405212253207578153752757411098499436831606873921520779678447029818436083871601531583037902541542386822072766102208656745365672177630945152663296555130145242060079722754084257259944060411882384909099894059848458151393037513976128701492197209634925386285585274626152494807378327127929445755572444670265843953340771712593319674502538525184362945553070840954022063274846768206970880:K[X]) = C c := by simp [c,Polynomial.C_ofNat]
  rw [hC] at h
  rw [separable_def', parameterDerivative_polynomial]
  refine ⟨C c⁻¹*parameterDerivativeLeft X,C c⁻¹*parameterDerivativeRight X,?_⟩
  calc
    (C c⁻¹*parameterDerivativeLeft X)*D X+(C c⁻¹*parameterDerivativeRight X)*parameterDerivative X =
      C c⁻¹*(parameterDerivativeLeft X*D X+parameterDerivativeRight X*parameterDerivative X) := by ring
    _ = 1 := by rw [h,← C_mul,inv_mul_cancel₀ hc,C_1]

theorem D_squarefree (hB : (B:K) ≠ 0) : Squarefree (D (X:K[X])) :=
  (D_separable hB).squarefree
end ArithCoh.Parshin.K4Pencil
