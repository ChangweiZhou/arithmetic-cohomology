module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! A Bochner-integrable strongly acting operator family gives a genuine
bounded operator from an integrable norm profile. Operator-valued strong
measurability is not assumed. -/

@[expose] public noncomputable section

open MeasureTheory Filter

namespace ArithCoh.Archimedean

variable {S X Y : Type*} [MeasurableSpace S]
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

local instance strongIntegralRealSpace : NormedSpace ℝ Y :=
  NormedSpace.restrictScalars ℝ ℂ Y

variable (μ : Measure S) (Q : S → X →L[ℂ] Y)
  (hQ : ∀ u : X, Integrable (fun s => Q s u) μ)
  (b : S → ℝ) (hb : Integrable b μ) (hb0 : ∀ s, 0 ≤ b s)
  (hbound : ∀ u : X, ∀ᵐ s ∂μ, ‖Q s u‖ ≤ b s * ‖u‖)

include hb hbound in
theorem norm_strongOperatorIntegral_le (u : X) :
    ‖∫ s, Q s u ∂μ‖ ≤ (∫ s, b s ∂μ) * ‖u‖ := by
  calc
    _ ≤ ∫ s, b s * ‖u‖ ∂μ := norm_integral_le_of_norm_le (hb.mul_const ‖u‖) (hbound u)
    _ = _ := integral_mul_const _ _

def strongIntegralOperator : X →L[ℂ] Y :=
  ({ toFun := fun u => ∫ s, Q s u ∂μ
     map_add' := by
       intro u v
       simp_rw [map_add]
       exact integral_add (hQ u) (hQ v)
     map_smul' := by
       intro c u
       simp_rw [map_smul]
       exact integral_smul c (fun s => Q s u) } : X →ₗ[ℂ] Y).mkContinuous
    (∫ s, b s ∂μ) (norm_strongOperatorIntegral_le μ Q b hb hbound)

theorem strongIntegralOperator_apply (u : X) :
    strongIntegralOperator μ Q hQ b hb hbound u = ∫ s, Q s u ∂μ := rfl

include hb0 in
theorem strongIntegralOperator_norm_le :
    ‖strongIntegralOperator μ Q hQ b hb hbound‖ ≤ ∫ s, b s ∂μ :=
  ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg hb0)
    (norm_strongOperatorIntegral_le μ Q b hb hbound)

end ArithCoh.Archimedean
